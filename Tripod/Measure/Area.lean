module
public import Tripod.Measure.Integral
public import Tripod.Geometry.Routes
public import Tripod.Analysis.Jacobians
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Product length, Fubini, and the area of Euclidean discs in a product
of two tripods. No ambient embedding of the unit graph is used. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point MeasureTheory Set Metric Real
open scoped ENNReal

def areaMeasure : Measure Plane := lengthMeasure.prod lengthMeasure

theorem box_area {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    areaMeasure (ball O a ×ˢ ball O b) = ENNReal.ofReal (9*a*b) := by
  rw [areaMeasure,Measure.prod_prod,length_ball_root ha,length_ball_root hb,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

theorem tripod_fubini {f : Plane → ℝ} (hf : Integrable f areaMeasure) :
    (∫ z, f z ∂areaMeasure) =
      ∫ y, ∫ x, f (x,y) ∂lengthMeasure ∂lengthMeasure :=
  integral_prod_symm f hf

theorem quadrant_fubini {f : Plane → ℝ} (hf : Integrable f areaMeasure) :
    (∫ z, f z ∂areaMeasure) = ∑ i : Sign, ∫ t in Ioi (0 : ℝ),
      ∑ j : Sign, ∫ s in Ioi (0 : ℝ), f (branch i t,branch j s) := by
  unfold areaMeasure at hf ⊢
  have h : (fun x => ∫ y, f (x,y) ∂lengthMeasure) =ᵐ[lengthMeasure]
      (fun x => ∑ j : Sign, ∫ s in Ioi (0:ℝ), f (x,branch j s)) := by
    filter_upwards [hf.prod_right_ae] with x hx using length_integral hx
  rw [integral_prod f hf, integral_congr_ae h]
  exact length_integral (hf.integral_prod_left.congr h)

def disc (R : ℝ) : Set Plane :=
  {z | √(radius z.1 ^ 2 + radius z.2 ^ 2) < R}

theorem disc_measurable (R : ℝ) : MeasurableSet (disc R) :=
  (isOpen_lt (((radius_cont.comp continuous_fst).pow 2).add
    ((radius_cont.comp continuous_snd).pow 2)).sqrt continuous_const).measurableSet

theorem disc_iff {R : ℝ} (hR : 0 ≤ R) (z : Plane) :
    z ∈ disc R ↔ radius z.1 ^ 2 + radius z.2 ^ 2 < R^2 :=
  Real.sqrt_lt (by positivity) hR

theorem disc_slice {R : ℝ} (hR : 0 ≤ R) (x : Point) :
    Prod.mk x ⁻¹' disc R = ball O (√(R^2 - radius x ^ 2)) := by
  ext y
  rw [mem_preimage, disc_iff hR, mem_ball, ← radius_dist, Real.lt_sqrt (radius_nonneg y)]
  dsimp; constructor <;> intro h <;> linarith

theorem disc_finite {R : ℝ} (hR : 0 ≤ R) : areaMeasure (disc R) < ⊤ := by
  have h : disc R ⊆ ball O R ×ˢ ball O R := by
    intro z hz
    rw [disc_iff hR] at hz
    rw [mem_prod,mem_ball,mem_ball,← radius_dist,← radius_dist]
    constructor <;> nlinarith [sq_nonneg (radius z.1),sq_nonneg (radius z.2)]
  apply measure_lt_top_mono h
  rw [box_area hR hR]; finiteness

theorem slice_integral {R : ℝ} (hR : 0 ≤ R) (x : Point) :
    (∫ y, (disc R).indicator (1 : Plane → ℝ) (x,y) ∂lengthMeasure) =
      3 * √(R^2 - radius x ^ 2) := by
  have h : (fun y => (disc R).indicator (1 : Plane → ℝ) (x,y)) =
      (Prod.mk x ⁻¹' disc R).indicator (1 : Point → ℝ) := by
    funext y; exact (Set.indicator_comp_right (s := disc R) (g := (1 : Plane → ℝ)) (Prod.mk x)).symm
  rw [h,disc_slice hR,integral_indicator_one measurableSet_ball,measureReal_def,
    length_ball_root (Real.sqrt_nonneg _), ENNReal.toReal_ofReal (by positivity)]

theorem quarter_unit : (∫ t in (0:ℝ)..1, √(1 - t^2)) = π/4 := by
  let g : ℝ → ℝ := fun t => √(1 - t^2)
  have hc : Continuous g := by unfold g; fun_prop
  have h : (∫ t in (0:ℝ)..1, g t) = ∫ t in (-1:ℝ)..0, g t := by
    simpa [g] using intervalIntegral.integral_comp_neg (a := 0) (b := 1) g
  have e := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) 0 (μ := volume)) (hc.intervalIntegrable 0 1)
  have q : (∫ t in (-1:ℝ)..1, g t) = π/2 := integral_sqrt_one_sub_sq
  rw [q,← h] at e
  change (∫ t in (0:ℝ)..1, g t) = _
  linarith

theorem quarter_area {R : ℝ} (hR : 0 ≤ R) :
    (∫ t in (0:ℝ)..R, √(R^2 - t^2)) = π * R^2 / 4 := by
  rcases hR.eq_or_lt with h|h
  · subst R; simp
  have e := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun t : ℝ => √(R^2 - t^2)) h.ne'
  have eq (t : ℝ) : √(R^2 - (R*t)^2) = R * √(1-t^2) := by
    rw [show R^2 - (R*t)^2 = R^2 * (1-t^2) by ring, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h.le]
  simp only [eq,mul_zero,mul_one,intervalIntegral.integral_const_mul,quarter_unit,
    smul_eq_mul] at e
  field_simp at e
  linarith

theorem disc_area_real {R : ℝ} (hR : 0 ≤ R) :
    areaMeasure.real (disc R) = 9 * π * R^2 / 4 := by
  have hi : Integrable ((disc R).indicator (1 : Plane → ℝ)) areaMeasure :=
    (integrable_indicator_iff (disc_measurable _)).mpr (integrableOn_const (disc_finite hR).ne)
  rw [← integral_indicator_one (disc_measurable R),areaMeasure,integral_prod _ hi]
  simp_rw [slice_integral hR]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball O R)]
  · rw [radial_integral (g := fun t => 3 * √(R^2 - t^2)) (by fun_prop) hR,
      intervalIntegral.integral_const_mul, quarter_area hR]
    ring
  · intro x hx
    rw [mem_ball,← radius_dist, not_lt] at hx
    rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith : R^2 - radius x ^ 2 ≤ 0),mul_zero]

theorem disc_area {R : ℝ} (hR : 0 ≤ R) :
    areaMeasure (disc R) = ENNReal.ofReal (9 * π * R^2 / 4) := by
  rw [← disc_area_real hR,measureReal_def,ENNReal.ofReal_toReal (disc_finite hR).ne]

theorem disc_derivative {R : ℝ} (hR : 0 < R) :
    HasDerivAt (fun r => areaMeasure.real (disc r)) (9 * π * R / 2) R := by
  have h : HasDerivAt (fun r => 9 * π * r^2 / 4) (9 * π * R / 2) R := by
    convert (((hasDerivAt_pow 2 R).const_mul (9 * π)).div_const 4) using 1
    norm_num; ring
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hR] with r hr using disc_area_real hr.le

theorem area_derivative_unit :
    deriv (fun r => areaMeasure.real (disc r)) 1 = 9 * ∫ t in (0:ℝ)..Q, speed t := by
  rw [(disc_derivative one_pos).deriv, graph_length, mul_one]

theorem radius_level_null (a : ℝ) :
    lengthMeasure {x | radius x = a} = 0 := by
  have h : {x | radius x = a} ⊆ Set.range (fun i : Sign => branch i a) := by
    intro x hx
    change radius x = a at hx
    exact ⟨label x, by rw [← hx]; exact point_rep x⟩
  exact measure_mono_null h ((Set.finite_range _).measure_zero lengthMeasure)

theorem circle_area_zero :
    areaMeasure {p : Plane | Tripod.sphere p} = 0 := by
  have hm : MeasurableSet {p : Plane | Tripod.sphere p} :=
    (isClosed_eq (((radius_cont.comp continuous_fst).pow 2).add
      ((radius_cont.comp continuous_snd).pow 2)) continuous_const).measurableSet
  rw [areaMeasure,Measure.prod_apply hm]
  have h (x : Point) : lengthMeasure (Prod.mk x ⁻¹' {p : Plane | Tripod.sphere p}) = 0 := by
    apply measure_mono_null _ (radius_level_null (√(1-radius x ^ 2)))
    intro y hy
    change radius x ^ 2 + radius y ^ 2 = 1 at hy
    change radius y = _
    rw [show 1 - radius x ^ 2 = radius y ^ 2 by linarith, Real.sqrt_sq (radius_nonneg y)]
  simp only [h,lintegral_zero]

theorem cell_image_volume (A : M₂) (σ τ : Labels) {s : Set RPair}
    (hs : s ⊆ cell (jacBlock A σ τ)) :
    volume (actionR A σ '' s) =
      ENNReal.ofReal |(jacBlock A σ τ).det| * volume s := by
  have e : actionR A σ '' s = asLinear (jacBlock A σ τ) '' s :=
    Set.EqOn.image_eq (fun _ hr => cell_radii A σ τ (hs hr))
  rw [e,Measure.addHaar_image_continuousLinearMap]
  change ENNReal.ofReal |(asLinear (jacBlock A σ τ)).det| * volume s = _
  rw [asLinear_det]

theorem cell_change_variables (A : M₂) (σ τ : Labels) {s : Set RPair}
    (hs : s ⊆ cell (jacBlock A σ τ)) (hmeas : MeasurableSet s)
    (hn : (jacBlock A σ τ).det ≠ 0) (g : RPair → ℝ) :
    (∫ y in actionR A σ '' s, g y) = |(jacBlock A σ τ).det| *
      ∫ x in s, g (actionR A σ x) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul
      (f' := fun _ => asLinear (jacBlock A σ τ)) volume hmeas
      (fun _ hx => (cell_derivative A σ τ (hs hx)).hasFDerivWithinAt)
      ((cell_bijection A σ τ hn).injOn.mono hs) g]
  simp only [asLinear_det,smul_eq_mul,integral_const_mul]

end Tripod
