module
public import Tripod.Measure.Length
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Integration of ordinary scalar functions with respect to tripod length. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point MeasureTheory Set Metric

theorem integrable_length_iff {f : Point → ℝ} (hf : Measurable f) :
    Integrable f lengthMeasure ↔
      ∀ i : Sign, IntegrableOn (fun t => f (branch i t)) (Ioi 0) volume := by
  rw [lengthMeasure,integrable_finsetSum_measure]
  simp only [rayLength,integrable_map_measure hf.aestronglyMeasurable
    (branch_cont _).measurable.aemeasurable,Finset.mem_univ,true_implies,IntegrableOn,Function.comp_def]

theorem length_integral {f : Point → ℝ} (hf : Integrable f lengthMeasure) :
    (∫ x, f x ∂lengthMeasure) = ∑ i : Sign, ∫ t in Ioi (0:ℝ), f (branch i t) := by
  rw [lengthMeasure] at hf ⊢
  have hi := integrable_finsetSum_measure.mp hf
  rw [integral_finsetSum_measure hi]
  exact Finset.sum_congr rfl fun i h =>
    integral_map (branch_cont i).measurable.aemeasurable (hi i h).aestronglyMeasurable

theorem root_ball_restrict (r : ℝ) :
    lengthMeasure.restrict (ball O r) =
      ∑ i : Sign, Measure.map (branch i) (volume.restrict (Ioo 0 r)) := by
  ext s hs
  rw [Measure.restrict_apply hs,length_apply (hs.inter measurableSet_ball), sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.map_apply (branch_cont i).measurable hs, Measure.restrict_apply' measurableSet_Ioo]
  congr 1
  ext t
  simp only [mem_inter_iff,mem_preimage,mem_Ioi,mem_Ioo,mem_ball,← radius_dist]
  by_cases ht : 0 < t
  · simp [ht,radius]
  · simp [ht]

theorem length_integral_ball {f : Point → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : IntegrableOn f (ball O r) lengthMeasure) :
    (∫ x in ball O r, f x ∂lengthMeasure) = ∑ i : Sign, ∫ t in (0:ℝ)..r, f (branch i t) := by
  unfold IntegrableOn at hf
  rw [root_ball_restrict] at hf ⊢
  have hi := integrable_finsetSum_measure.mp hf
  rw [integral_finsetSum_measure hi]
  apply Finset.sum_congr rfl
  intro i h
  rw [integral_map (branch_cont i).measurable.aemeasurable (hi i h).aestronglyMeasurable,
      intervalIntegral.integral_of_le hr,integral_Ioc_eq_integral_Ioo]

theorem continuous_integrable_ball {f : Point → ℝ} (hf : Continuous f) (x : Point) (r : ℝ) :
    IntegrableOn f (ball x r) lengthMeasure :=
  (hf.continuousOn.integrableOn_compact (μ := lengthMeasure) (compact_closed_ball x r)).mono_set
    ball_subset_closedBall

theorem radial_integral {g : ℝ → ℝ} (hg : Continuous g) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in ball O r, g (radius x) ∂lengthMeasure) = 3 * ∫ t in (0:ℝ)..r, g t := by
  rw [length_integral_ball (f := fun x => g (radius x)) hr (continuous_integrable_ball (hg.comp radius_cont) _ _)]
  have h (i : Sign) : (∫ t in (0:ℝ)..r, g (radius (branch i t))) = ∫ t in (0:ℝ)..r, g t := by
    rw [intervalIntegral.integral_of_le hr,intervalIntegral.integral_of_le hr]
    apply setIntegral_congr_fun measurableSet_Ioc
    exact fun t ht => congrArg g (radius_branch i ht.1.le)
  simp_rw [h]
  simp [nsmul_eq_mul]

theorem radial_moment (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in ball O r, radius x ^ n ∂lengthMeasure) = 3 * (r^(n+1)/(n+1 : ℝ)) := by
  rw [radial_integral (g := fun t => t^n) (by fun_prop) hr, integral_pow]
  simp

theorem radial_derivative {g : ℝ → ℝ} (hg : Continuous g) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun b => ∫ x in ball O b, g (radius x) ∂lengthMeasure) (3*g r) r := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable (0:ℝ) r) hg.aestronglyMeasurable.stronglyMeasurableAtFilter
    hg.continuousAt
  apply (hd.const_mul (3:ℝ)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with b hb using radial_integral hg hb.le

/-- A finite star has one copy of the initial endpoint in each ray integral. -/
theorem star_FTC (f : Point → ℝ) (df : Sign → ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hf : Continuous f)
    (hd : ∀ i, ∀ t ∈ Ioo 0 r, HasDerivAt (f ∘ branch i) (df i t) t)
    (hi : ∀ i, IntervalIntegrable (df i) volume 0 r) :
    (∑ i : Sign, ∫ t in (0:ℝ)..r, df i t) = (∑ i : Sign, f (branch i r)) - 3 * f O := by
  have h (i : Sign) : (∫ t in (0:ℝ)..r, df i t) = f (branch i r) - f O := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr
      (hf.comp (branch_cont i)).continuousOn (hd i) (hi i)
  simp_rw [h]
  simp [Finset.sum_sub_distrib,nsmul_eq_mul]

end Tripod
