module
public import Tripod.Analysis.Chambers

/-! Gradient, Hessian, Taylor formula and metric projection on a closed
orthant. The Euclidean pairing is explicit, independent of the choice of
norm on a finite product of reals. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point Set
variable {I : Type} [Fintype I]

def pairing (v : I → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  ∑ i, v i • (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ)

theorem pairing_apply (v w : I → ℝ) : pairing v w = ∑ i, v i * w i := by
  simp [pairing,smul_eq_mul]

theorem pairing_basis [DecidableEq I] (v : I → ℝ) (i : I) :
    pairing v (Pi.single i 1) = v i := by
  rw [pairing_apply]
  simp [Pi.single_apply]

def foldedCenter (x : Vec I) (σ : I → Sign) (i : I) := fold (σ i) (x i)

def squareGradient (x : Vec I) (σ : I → Sign) (r : I → ℝ) :=
  (2 : ℝ) • (r - foldedCenter x σ)

omit [Fintype I] in
theorem squareGradient_apply (x : Vec I) (σ : I → Sign) (r : I → ℝ) (i : I) :
    squareGradient x σ r i = 2 * (r i - fold (σ i) (x i)) := rfl

theorem square_differential (x : Vec I) (σ : I → Sign) {r : I → ℝ} (hr : 0 ≤ r) :
    HasChartDeriv (fun y => D x y ^ 2) σ (pairing (squareGradient x σ r)) r := by
  have h : HasFDerivAt (fun t : I → ℝ => ∑ i, (t i - fold (σ i) (x i)) ^ 2)
      (pairing (squareGradient x σ r)) r := by
    unfold pairing
    apply HasFDerivAt.fun_sum
    intro i _
    simpa [squareGradient_apply,two_smul,two_mul] using
      (((hasFDerivAt_apply (𝕜 := ℝ) i r).sub_const (fold (σ i) (x i))).pow 2)
  exact ⟨hr,h.hasFDerivWithinAt.congr (fun _ h' => chart_distance_to σ h' x)
    (chart_distance_to σ hr x)⟩

omit [Fintype I] in
theorem square_hessian (x : Vec I) (σ : I → Sign) (r : I → ℝ) :
    HasFDerivAt (squareGradient x σ) ((2:ℝ) • ContinuousLinearMap.id ℝ (I → ℝ)) r := by
  exact ((hasFDerivAt_id (𝕜 := ℝ) r).sub_const (foldedCenter x σ)).const_smul (2:ℝ)

theorem hessian_form (v w : I → ℝ) :
    pairing (((2:ℝ) • ContinuousLinearMap.id ℝ (I → ℝ)) v) w = 2 * ∑ i, v i * w i := by
  simp [pairing_apply,Finset.mul_sum,mul_assoc]

theorem hessian_pos {v : I → ℝ} (h : v ≠ 0) :
    0 < pairing (((2:ℝ) • ContinuousLinearMap.id ℝ (I → ℝ)) v) v := by
  rw [hessian_form]
  apply mul_pos (by norm_num : (0 : ℝ) < 2)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

theorem square_taylor (x : Vec I) (σ : I → Sign) {r v : I → ℝ} (hr : 0 ≤ r)
    (hv : 0 ≤ r + v) :
    D x (chart σ (r+v)) ^ 2 = D x (chart σ r) ^ 2 +
      pairing (squareGradient x σ r) v + ∑ i, v i ^ 2 := by
  rw [chart_distance_to σ hv,chart_distance_to σ hr,pairing_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply,squareGradient_apply]; ring

def projectR (σ : I → Sign) (x : Vec I) := fun i => max (fold (σ i) (x i)) 0
def project (σ : I → Sign) (x : Vec I) := chart σ (projectR σ x)

omit [Fintype I] in
theorem projectR_nonneg (σ : I → Sign) (x : Vec I) : 0 ≤ projectR σ x :=
  fun _ => le_max_right _ _

omit [Fintype I] in
theorem project_fixed (σ : I → Sign) {r : I → ℝ} (hr : 0 ≤ r) :
    project σ (chart σ r) = chart σ r := by
  unfold project
  congr 1
  funext i
  rcases (show 0 ≤ r i from hr i).eq_or_lt with h|h
  · simp [projectR,chart,← h,fold]
  · simp [projectR,chart,branch_pos _ h,fold,h.le]

theorem projection_bound (σ : I → Sign) (x : Vec I) {r : I → ℝ} (hr : 0 ≤ r) :
    D x (project σ x) ^ 2 + D (project σ x) (chart σ r) ^ 2 ≤ D x (chart σ r) ^ 2 := by
  unfold project
  rw [chart_distance_to σ (projectR_nonneg _ _),chart_distance_sq σ (projectR_nonneg _ _) hr,
    chart_distance_to σ hr,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold projectR
  rcases le_total 0 (fold (σ i) (x i)) with h|h
  · rw [max_eq_left h]; apply le_of_eq; ring
  · rw [max_eq_right h]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r i from hr i) h]

theorem projection_optimal (σ : I → Sign) (x : Vec I) {r : I → ℝ} (hr : 0 ≤ r) :
    D x (chart σ r) ≤ D x (project σ x) ↔ chart σ r = project σ x := by
  constructor
  · intro h
    have hn := projection_bound σ x hr
    have he : D (project σ x) (chart σ r) = 0 := by
      nlinarith [D_nonneg x (chart σ r),D_nonneg (project σ x) (chart σ r)]
    exact ((D_zero _ _).mp he).symm
  · intro h; rw [h]

theorem project_short (σ : I → Sign) (x y : Vec I) :
    D (project σ x) (project σ y) ≤ D x y := by
  have h : D (project σ x) (project σ y) ^ 2 ≤ D x y ^ 2 := by
    unfold project
    rw [chart_distance_sq σ (projectR_nonneg _ _) (projectR_nonneg _ _), D_sq]
    apply Finset.sum_le_sum
    intro i _
    have a := fold_short (σ i) (x i) (y i)
    have b : |projectR σ x i - projectR σ y i| ≤ d (x i) (y i) := by
      unfold projectR
      rw [abs_le] at a ⊢
      simp only [max_def]
      split_ifs <;> constructor <;> linarith [d_nonneg (x i) (y i)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) b 2
  exact le_of_sq_le_sq h (D_nonneg x y)

end Tripod
