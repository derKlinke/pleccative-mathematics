module
public import Tripod.Algebra.SpectralReduction
public import Tripod.Analysis.Chambers
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional

/-! Exact real Jacobians on regions with fixed nonzero input and output
signs. Inversion here is inversion of a real matrix on its own region. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point Set Topology Filter

abbrev RPair := Fin 2 → ℝ
abbrev Labels := Fin 2 → Sign

def planeChart (σ : Labels) (r : RPair) : V₂ :=
  col (branch (σ 0) (r 0)) (branch (σ 1) (r 1))

def planeR (v : V₂) : RPair := ![radius (v false), radius (v true)]

def jacBlock (A : M₂) (σ τ : Labels) : Real₂ :=
  !![fold (τ 0 - σ 0) (A false false), fold (τ 0 - σ 1) (A false true);
     fold (τ 1 - σ 0) (A true false), fold (τ 1 - σ 1) (A true true)]

def asLinear (M : Real₂) : RPair →L[ℝ] RPair := M.toLin'.toContinuousLinearMap

theorem asLinear_mul (M : Real₂) (r : RPair) (i : Fin 2) :
    asLinear M r i = M i 0 * r 0 + M i 1 * r 1 := by
  change M.mulVec r i = _
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem asLinear_det (M : Real₂) : (asLinear M).det = M.det := by
  rw [asLinear, LinearMap.det_toContinuousLinearMap,Matrix.toLin'_apply', Matrix.det_mulVecLin]

def strictPair (r : RPair) : Prop := ∀ i, 0 < r i

theorem strict_open : IsOpen {r | strictPair r} := by
  rw [isOpen_iff_mem_nhds]
  intro r hr
  change ∀ᶠ r' in 𝓝 r, ∀ i, 0 < r' i
  exact eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hr i))

theorem planeR_chart (σ : Labels) {r : RPair} (hr : strictPair r) :
    planeR (planeChart σ r) = r := by
  funext i; fin_cases i <;> simp [planeR,planeChart,col,branch_pos _ (hr _),radius]

theorem chart_action_iff (A : M₂) (σ τ : Labels) {r s : RPair}
    (hr : strictPair r) (hs : strictPair s) :
    mult₂ A (planeChart σ r) = planeChart τ s ↔ asLinear (jacBlock A σ τ) r = s := by
  have h : ∀ i, 0 < r i := hr
  have g : ∀ i, 0 < s i := hs
  rw [funext_iff, funext_iff, Bool.forall_bool, Fin.forall_fin_two]
  simp [mult₂_apply,planeChart,col,branch_pos _ (h _),branch_pos _ (g _),
    row_ray_iff,asLinear_mul,jacBlock]

def cell (M : Real₂) := {r : RPair | strictPair r ∧ strictPair (asLinear M r)}

theorem cell_open (M : Real₂) : IsOpen (cell M) :=
  strict_open.inter (strict_open.preimage (asLinear M).continuous)

def actionR (A : M₂) (σ : Labels) (r : RPair) :=
  planeR (mult₂ A (planeChart σ r))

theorem cell_action (A : M₂) (σ τ : Labels) {r : RPair} (h : r ∈ cell (jacBlock A σ τ)) :
    mult₂ A (planeChart σ r) = planeChart τ (asLinear (jacBlock A σ τ) r) :=
  (chart_action_iff A σ τ h.1 h.2).mpr rfl

theorem cell_radii (A : M₂) (σ τ : Labels) {r : RPair} (h : r ∈ cell (jacBlock A σ τ)) :
    actionR A σ r = asLinear (jacBlock A σ τ) r := by
  rw [actionR,cell_action A σ τ h,planeR_chart τ h.2]

theorem cell_derivative (A : M₂) (σ τ : Labels) {r : RPair}
    (h : r ∈ cell (jacBlock A σ τ)) :
    HasFDerivAt (actionR A σ) (asLinear (jacBlock A σ τ)) r := by
  apply (asLinear _).hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [(cell_open _).mem_nhds h] with y hy using cell_radii A σ τ hy

theorem cell_jacobian (A : M₂) (σ τ : Labels) {r : RPair}
    (h : r ∈ cell (jacBlock A σ τ)) :
    (fderiv ℝ (actionR A σ) r).det = (jacBlock A σ τ).det := by
  rw [(cell_derivative A σ τ h).fderiv, asLinear_det]

theorem eigen_jacobian (A : M₂) (σ : Labels) (k : Sign) :
    jacBlock A σ (fun i => k + σ i) = signedBlock A k (σ 1 - σ 0) := by
  have e : k + σ 0 - σ 1 = k - (σ 1 - σ 0) := by abel
  have f : k + σ 1 - σ 0 = k + (σ 1 - σ 0) := by abel
  simp [jacBlock,signedBlock,e,f]

theorem inverse_left {M : Real₂} (h : M.det ≠ 0) (r : RPair) :
    asLinear M⁻¹ (asLinear M r) = r := by
  change M⁻¹.mulVec (M.mulVec r) = r
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec]

theorem inverse_right {M : Real₂} (h : M.det ≠ 0) (s : RPair) :
    asLinear M (asLinear M⁻¹ s) = s := by
  change M.mulVec (M⁻¹.mulVec s) = s
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec]

theorem cell_bijection (A : M₂) (σ τ : Labels) (hn : (jacBlock A σ τ).det ≠ 0) :
    BijOn (actionR A σ) (cell (jacBlock A σ τ)) (cell (jacBlock A σ τ)⁻¹) := by
  refine ⟨?_,?_,?_⟩
  · intro r hr
    rw [cell_radii A σ τ hr]
    exact ⟨hr.2,by rw [inverse_left hn]; exact hr.1⟩
  · intro r hr u hu e
    rw [cell_radii A σ τ hr, cell_radii A σ τ hu] at e
    exact (inverse_left hn r).symm.trans
      ((congrArg (asLinear (jacBlock A σ τ)⁻¹) e).trans (inverse_left hn u))
  · intro s hs
    have h : asLinear (jacBlock A σ τ)⁻¹ s ∈ cell (jacBlock A σ τ) :=
      ⟨hs.2,by rw [inverse_right hn]; exact hs.1⟩
    exact ⟨_,h,(cell_radii A σ τ h).trans (inverse_right hn s)⟩

theorem paradox_block :
    jacBlock paradoxA ![0,0] ![0,0] = !![(1:ℝ),1;-1,1] := by
  simp [jacBlock,paradoxA,mat2,fold,unit,U]

theorem paradox_jacobian {r : RPair} (hr : 0 < r 0) (hs : r 0 < r 1) :
    (fderiv ℝ (actionR paradoxA ![0,0]) r).det = 2 := by
  have h : r ∈ cell (jacBlock paradoxA ![0,0] ![0,0]) := by
    rw [paradox_block]
    constructor
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i; fin_cases i <;> simp [asLinear_mul] <;> linarith
  rw [cell_jacobian _ _ _ h,paradox_block,Matrix.det_fin_two]
  norm_num

theorem shear_abs {t : ℝ} (ht : -1 < t) :
    actionR shear ![0,1] ![1+t,1] 0 = |t| := by
  have h : 0 < 1+t := by linarith
  simp [actionR,planeR,planeChart,mult₂_apply,shear,mat2,col,branch_pos _ h,plus]
  split_ifs <;> simp [radius,abs_eq_max_neg,max_def] <;> grind

theorem shear_cusp :
    ¬ DifferentiableAt ℝ (actionR shear ![0,1]) ![1,1] := by
  intro h
  let p := fun t : ℝ => ![1+t,1]
  have hp : DifferentiableAt ℝ p 0 := by
    rw [differentiableAt_pi]
    intro i; fin_cases i <;> simp [p]; fun_prop
  have hx : DifferentiableAt ℝ (actionR shear ![0,1]) (p 0) := by simpa [p] using h
  have he : DifferentiableAt ℝ (fun t => actionR shear ![0,1] (p t) 0) 0 :=
    (differentiableAt_apply (𝕜 := ℝ) 0 _).comp 0 (hx.comp 0 hp)
  apply not_differentiableAt_abs_zero
  apply he.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with t ht using (shear_abs ht).symm

end Tripod
