module
public import Tripod.Probability.Folds

/-! Expectations and squared loss for arbitrary random variables on a
probability space. All hypotheses concern ordinary real moments. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point MeasureTheory Set Filter

variable {Ω : Type} [MeasurableSpace Ω]

def finiteFirst (μ : Measure Ω) (X : Ω → Point) : Prop :=
  AEMeasurable X μ ∧ Integrable (fun ω => radius (X ω)) μ

def finiteSecond (μ : Measure Ω) (X : Ω → Point) : Prop :=
  AEMeasurable X μ ∧ Integrable (fun ω => radius (X ω) ^ 2) μ

def moments (μ : Measure Ω) (X : Ω → Point) (i : Sign) :=
  ∫ ω, fold i (X ω) ∂μ

def meanP (μ : Measure Ω) (X : Ω → Point) := baryPoint (moments μ X)

def risk (μ : Measure Ω) (X : Ω → Point) (y : Point) :=
  ∫ ω, d (X ω) y ^ 2 ∂μ

/-- Subtract the loss at the vertex inside the integrand, where no second
moment is needed. -/
def centeredRisk (μ : Measure Ω) (X : Ω → Point) (y : Point) :=
  ∫ ω, d (X ω) y ^ 2 - radius (X ω) ^ 2 ∂μ

def varianceP (μ : Measure Ω) (X : Ω → Point) := risk μ X (meanP μ X)

variable {μ : Measure Ω} {X Y : Ω → Point}

theorem finiteFirst.fold (h : finiteFirst μ X) (i : Sign) :
    Integrable (fun ω => Tripod.fold i (X ω)) μ := by
  apply h.2.mono' (((fold_cont i).measurable.comp_aemeasurable h.1).aestronglyMeasurable)
  exact ae_of_all _ fun ω => by rw [Real.norm_eq_abs,Function.comp_apply,fold_abs]

theorem moments_feasible (h : finiteFirst μ X) : feasible (moments μ X) := by
  intro i j hij
  rw [moments,moments,← integral_add (h.fold i) (h.fold j)]
  exact integral_nonpos (fun _ => fold_pair _ hij)

theorem mean_origin (μ : Measure Ω) (X : Ω → Point) :
    meanP μ X = O ↔ ∀ i, moments μ X i ≤ 0 := bary_origin

theorem mean_active (h : finiteFirst μ X) {i : Sign} (hi : 0 < moments μ X i) :
    meanP μ X = ray i (moments μ X i) hi := bary_active (moments_feasible h) hi

theorem mean_radius_bound (h : finiteFirst μ X) :
    radius (meanP μ X) ≤ ∫ ω, radius (X ω) ∂μ := by
  apply bary_radius_le (moments_feasible h) (integral_nonneg fun _ => radius_nonneg _)
  intro i
  exact integral_mono (h.fold i) h.2 (fun ω => (le_abs_self _).trans (fold_abs _ _).le)

theorem distance_integrable (hx : finiteFirst μ X) (hy : finiteFirst μ Y) :
    Integrable (fun ω => d (X ω) (Y ω)) μ := by
  apply (hx.2.add hy.2).mono' (hx.1.dist hy.1).aestronglyMeasurable
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg,Pi.add_apply,radius_dist,radius_dist,
    dist_comm (Y ω) O]
  exact dist_triangle _ _ _

theorem moments_coupling (hx : finiteFirst μ X) (hy : finiteFirst μ Y) (i : Sign) :
    |moments μ X i - moments μ Y i| ≤ ∫ ω, d (X ω) (Y ω) ∂μ := by
  rw [moments,moments,← integral_sub (hx.fold i) (hy.fold i)]
  exact abs_integral_le_integral_abs.trans
    (integral_mono ((hx.fold i).sub (hy.fold i)).abs (distance_integrable hx hy)
      (fun _ => fold_short i _ _))

theorem mean_contraction (hx : finiteFirst μ X) (hy : finiteFirst μ Y) :
    d (meanP μ X) (meanP μ Y) ≤ ∫ ω, d (X ω) (Y ω) ∂μ :=
  bary_lipschitz (moments_feasible hx) (moments_feasible hy)
    (integral_nonneg (fun _ => d_nonneg _ _)) (moments_coupling hx hy)

theorem finiteSecond.first [IsFiniteMeasure μ] (h : finiteSecond μ X) : finiteFirst μ X := by
  refine ⟨h.1,?_⟩
  apply (h.2.add (integrable_const (1:ℝ))).mono'
    (radius_cont.measurable.comp_aemeasurable h.1).aestronglyMeasurable
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (radius_nonneg _),Pi.add_apply]
  nlinarith [sq_nonneg (radius (X ω) - 1)]

theorem square_expansion (x y : Point) :
    d x y ^ 2 = radius x ^ 2 + radius y ^ 2 - 2*radius y*fold (label y) x := by
  simpa [point_rep] using square_distance x (label y) (radius_nonneg y)

theorem finiteSecond.loss [IsFiniteMeasure μ] (h : finiteSecond μ X) (y : Point) :
    Integrable (fun ω => d (X ω) y ^ 2) μ := by
  simp_rw [square_expansion]
  exact (h.2.add (integrable_const _)).sub ((h.first.fold _).const_mul _)

theorem centered_expansion (x y : Point) :
    d x y ^ 2 - radius x ^ 2 = radius y ^ 2 - 2*radius y*fold (label y) x := by
  rw [square_expansion]; ring

theorem finiteFirst.centered_loss [IsFiniteMeasure μ] (h : finiteFirst μ X) (y : Point) :
    Integrable (fun ω => d (X ω) y ^ 2 - radius (X ω) ^ 2) μ := by
  simp_rw [centered_expansion]
  exact (integrable_const _).sub ((h.fold _).const_mul _)

variable [IsProbabilityMeasure μ]

theorem centered_formula (h : finiteFirst μ X) (y : Point) :
    centeredRisk μ X y = score (moments μ X) y := by
  unfold centeredRisk
  simp_rw [centered_expansion]
  rw [integral_sub (integrable_const _) ((h.fold (label y)).const_mul (2*radius y)),
    integral_const,integral_const_mul]
  simp [score,moments]

theorem centered_inequality (h : finiteFirst μ X) (y : Point) :
    centeredRisk μ X (meanP μ X) + d (meanP μ X) y ^ 2 ≤ centeredRisk μ X y := by
  rw [centered_formula h,centered_formula h]
  exact score_gap (moments_feasible h) y

theorem centered_minimizer (h : finiteFirst μ X) (y : Point) :
    centeredRisk μ X y ≤ centeredRisk μ X (meanP μ X) ↔ y = meanP μ X := by
  rw [centered_formula h,centered_formula h]
  exact score_minimizer (moments_feasible h) y

theorem centered_exists_unique (h : finiteFirst μ X) :
    ∃! y, ∀ z, centeredRisk μ X y ≤ centeredRisk μ X z := by
  refine ⟨meanP μ X, fun z => ?_,fun y hy => (centered_minimizer h y).mp (hy _)⟩
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (centered_inequality h z)

theorem risk_formula (h : finiteSecond μ X) (y : Point) :
    risk μ X y = (∫ ω, radius (X ω)^2 ∂μ) + score (moments μ X) y := by
  unfold risk
  simp_rw [square_expansion]
  have ha : Integrable (fun ω => radius (X ω)^2 + radius y^2) μ :=
    h.2.add (integrable_const _)
  rw [integral_sub ha ((h.first.fold (label y)).const_mul (2*radius y)),
    integral_add h.2 (integrable_const _),integral_const,integral_const_mul]
  simp [score,moments,sub_eq_add_neg,add_assoc]

theorem risk_ray (h : finiteSecond μ X) (i : Sign) {r : ℝ} (hr : 0 ≤ r) :
    risk μ X (branch i r) =
       (∫ ω, radius (X ω)^2 ∂μ) + r^2 - 2*r*moments μ X i := by
  rw [risk_formula h]
  rcases hr.eq_or_lt with e|e
  · subst r; simp [score,radius]
  · simp [branch_pos _ e,score,radius,label]; ring

theorem variance_identity (h : finiteSecond μ X) :
    varianceP μ X = (∫ ω, radius (X ω)^2 ∂μ) - radius (meanP μ X)^2 := by
  rw [varianceP,risk_formula h,meanP,score_bary (moments_feasible h.first),sub_eq_add_neg]

theorem variance_inequality (h : finiteSecond μ X) (y : Point) :
    varianceP μ X + d (meanP μ X) y ^ 2 ≤ risk μ X y := by
  rw [varianceP,risk_formula h,risk_formula h,add_assoc]
  exact add_le_add_right (score_gap (moments_feasible h.first) y) _

theorem frechet_minimizer (h : finiteSecond μ X) (y : Point) :
    risk μ X y ≤ risk μ X (meanP μ X) ↔ y = meanP μ X := by
  rw [risk_formula h,risk_formula h,add_le_add_iff_left]
  exact score_minimizer (moments_feasible h.first) y

theorem frechet_exists_unique (h : finiteSecond μ X) :
    ∃! y, ∀ z, risk μ X y ≤ risk μ X z := by
  refine ⟨meanP μ X, fun z => ?_,fun y hy => (frechet_minimizer h y).mp (hy _)⟩
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (variance_inequality h z)

theorem variance_zero_iff (h : finiteSecond μ X) :
    varianceP μ X = 0 ↔ ∀ᵐ ω ∂μ, X ω = meanP μ X := by
  unfold varianceP risk
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (h.loss _)]
  apply eventually_congr
  exact ae_of_all _ fun ω => by
    simp only [Pi.zero_apply,sq_eq_zero_iff,d_zero]

theorem metric_chebyshev (h : finiteSecond μ X) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ d (X ω) (meanP μ X)} ≤ varianceP μ X / t^2 := by
  have e : {ω | t ≤ d (X ω) (meanP μ X)} = {ω | t^2 ≤ d (X ω) (meanP μ X)^2} := by
    ext ω
    simp only [mem_ofPred_eq]
    constructor <;> intro a <;> nlinarith [d_nonneg (X ω) (meanP μ X)]
  rw [e,le_div_iff₀ (sq_pos_of_pos ht),mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _))
    (h.loss _) _

end Tripod
