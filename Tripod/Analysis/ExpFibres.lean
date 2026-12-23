module
public import Tripod.Analysis.SignedLevels
public import Tripod.Algebra.SignedRadii
public import Tripod.Measure.Length

/-! The real lift of a left-associated series can be chosen consistently
over all its prefixes. For the exponential this gives a dimension bound
for every fibre, without any restriction on the radius of the input. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point Set Real Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal MeasureTheory

/-- Starting from either lift of the old radius, at least one choice of
sign for the next term produces a lift of the new radius. -/
theorem prefix_sign_step {x : Point} {s : ℝ} (hs : |s| = radius x) (y : Point) :
    |s + radius y| = radius (x ⊕ₚ y) ∨ |s - radius y| = radius (x ⊕ₚ y) := by
  obtain ⟨p,q,e⟩ := signed_radius_add x y
  have he : |polarity p * radius x + polarity q * radius y| = radius (x ⊕ₚ y) := by
    rw [← e,abs_of_nonneg (radius_nonneg _)]
  rcases (abs_eq (radius_nonneg x)).mp hs with rfl|rfl <;>
    cases p <;> cases q <;> norm_num [polarity] at he <;>
    rw [← he,abs_eq_abs,abs_eq_abs] <;> ring_nf <;> simp

def liftedPrefix (a : ℕ → Point) : ℕ → ℝ
  | 0 => 0
  | n+1 => if |liftedPrefix a n + radius (a n)| = radius (partials a (n+1))
    then liftedPrefix a n + radius (a n) else liftedPrefix a n - radius (a n)

def prefixSigns (a : ℕ → Point) : Itinerary :=
  fun n => decide (|liftedPrefix a n + radius (a n)| = radius (partials a (n+1)))

theorem lifted_radius (a : ℕ → Point) (n : ℕ) :
    |liftedPrefix a n| = radius (partials a n) := by
  induction n with
  | zero => simp [liftedPrefix,partials,radius]
  | succ n ih =>
    rw [liftedPrefix]
    split
    · assumption
    · next e => exact (prefix_sign_step ih (a n)).resolve_left e

theorem lifted_prefix_sum (a : ℕ → Point) (n : ℕ) :
    liftedPrefix a n = ∑ j ∈ Finset.range n, stepSign (prefixSigns a j) * radius (a j) := by
  induction n with
  | zero => simp [liftedPrefix]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih,liftedPrefix]
    simp only [stepSign,prefixSigns,decide_eq_true_eq]
    split <;> simp [sub_eq_add_neg]

theorem signed_negate (c : Itinerary) (t : ℝ) :
    signedSeries (fun n => !(c n)) t = -signedSeries c t := by
  rw [signedSeries,signedSeries,← tsum_neg]
  apply tsum_congr
  intro n
  cases c n <;> simp [stepSign]

theorem exponential_signed (x : Point) :
    radius x ∈ signedLevel (radius (expP x)) := by
  let a := term x
  let c := prefixSigns a
  have hs : Summable fun j => stepSign (c j) * taylorSize (radius x) j :=
    signed_summable c _ 0
  have ht : Tendsto (liftedPrefix a) atTop (𝓝 (signedSeries c (radius x))) := by
    refine hs.hasSum.tendsto_sum_nat.congr' (Eventually.of_forall fun n => ?_)
    simp only [lifted_prefix_sum,a,c,term_size,taylorSize]
  have hz := (radius_cont.tendsto (expP x)).comp (expP_limit x)
  have he : |signedSeries c (radius x)| = radius (expP x) :=
    tendsto_nhds_unique ht.abs (hz.congr' (Eventually.of_forall fun n =>
      (lifted_radius a n).symm))
  rcases (abs_eq (radius_nonneg _)).mp he with h|h
  · exact ⟨c,h⟩
  · exact ⟨fun n => !(c n),by rw [signed_negate,h,neg_neg]⟩

theorem branch_lipschitz (i : Sign) : LipschitzWith 1 (branch i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [branch_dist,← Real.dist_eq]
  exact (LipschitzWith.id.max_const 0).dist_le_mul x y

/-- All inputs giving the same output radius, on any of the three rays. -/
def expRadiusLevel (r : ℝ) : Set Point := {x | radius (expP x) = r}

theorem exp_level_signed {r : ℝ} {x : Point} (hx : x ∈ expRadiusLevel r) :
    radius x ∈ signedLevel r := by
  change radius (expP x) = r at hx
  rw [← hx]
  exact exponential_signed x

variable (r : ℝ)

theorem exp_level_subset :
    expRadiusLevel r ⊆ ⋃ i : Sign, branch i '' signedLevel r :=
  fun x hx => mem_iUnion.mpr ⟨label x,radius x,exp_level_signed hx,point_rep x⟩

theorem exp_level_dimension : dimH (expRadiusLevel r) = 0 := by
  refine le_bot_iff.mp ((dimH_mono (exp_level_subset r)).trans ?_)
  rw [dimH_iUnion]
  exact iSup_le fun i => ((branch_lipschitz i).dimH_image_le (signedLevel r)).trans
    (signed_dimension r).le

theorem exp_level_hausdorff {s : ℝ} (hs : 0 < s) : μH[s] (expRadiusLevel r) = 0 := by
  apply measure_mono_null (exp_level_subset r)
  apply measure_iUnion_null
  intro i
  have h := (branch_lipschitz i).hausdorffMeasure_image_le hs.le (signedLevel r)
  rw [signed_hausdorff r hs,mul_zero] at h
  exact le_bot_iff.mp h

theorem exp_level_closed : IsClosed (expRadiusLevel r) :=
  isClosed_eq (radius_cont.comp expP_cont) continuous_const

theorem exp_level_length : lengthMeasure (expRadiusLevel r) = 0 := by
  rw [length_apply (exp_level_closed r).measurableSet]
  apply Finset.sum_eq_zero
  intro i _
  apply measure_mono_null _ (signed_null r)
  rintro t ⟨ht,hp⟩
  simpa only [radius_branch i (le_of_lt hp)] using
    exp_level_signed (r := r) (x := branch i t) ht

theorem exp_level_nowhere_dense : IsNowhereDense (expRadiusLevel r) := by
  rw [IsNowhereDense,(exp_level_closed r).closure_eq]
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have h := measure_mono_null hsub (exp_level_length r)
  rw [length_ball x hε.le] at h
  exact (ENNReal.ofReal_pos.mpr (by linarith [le_max_right (ε - radius x) 0])).ne' h

theorem exp_fibre_subset (p : Point) : {x | expP x = p} ⊆ expRadiusLevel (radius p) :=
  fun _ h => congrArg radius h

theorem exp_fibre_dimension (p : Point) : dimH {x | expP x = p} = 0 :=
  le_bot_iff.mp ((dimH_mono (exp_fibre_subset p)).trans (exp_level_dimension _).le)

theorem exp_fibre_length (p : Point) : lengthMeasure {x | expP x = p} = 0 :=
  measure_mono_null (exp_fibre_subset p) (exp_level_length _)

theorem exp_fibre_nowhere_dense (p : Point) : IsNowhereDense {x | expP x = p} :=
  (exp_level_nowhere_dense _).mono (exp_fibre_subset p)

end Tripod
