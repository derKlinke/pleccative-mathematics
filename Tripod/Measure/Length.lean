module
public import Tripod.Analysis.Chambers
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Length is obtained by pushing Lebesgue measure on each open ray to
the tripod. The root carries no atom. All radii in this module are real. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point Set MeasureTheory Metric Topology Filter
open scoped ENNReal

theorem compact_closed_ball (x : Point) (r : ℝ) : IsCompact (closedBall x r) := by
  have K : IsCompact (⋃ i : Sign, branch i '' Icc 0 (r + radius x)) :=
    isCompact_iUnion fun i => isCompact_Icc.image (branch_cont i)
  apply K.of_isClosed_subset isClosed_closedBall
  intro y hy
  refine mem_iUnion.mpr ⟨label y, radius y, ⟨radius_nonneg y,?_⟩,point_rep y⟩
  rw [radius_dist,radius_dist]
  exact (dist_triangle y x O).trans (add_le_add_left (mem_closedBall.mp hy) _)

instance : ProperSpace Point := ⟨compact_closed_ball⟩
instance : MeasurableSpace Point := borel Point
instance : BorelSpace Point := ⟨rfl⟩

def rayLength (i : Sign) : Measure Point :=
  Measure.map (branch i) (volume.restrict (Ioi (0 : ℝ)))

def lengthMeasure : Measure Point := ∑ i : Sign, rayLength i

theorem rayLength_apply (i : Sign) {s : Set Point} (hs : MeasurableSet s) :
    rayLength i s = volume (branch i ⁻¹' s ∩ Ioi (0 : ℝ)) := by
  rw [rayLength, Measure.map_apply (branch_cont _).measurable hs,
    Measure.restrict_apply' measurableSet_Ioi]

theorem length_apply {s : Set Point} (hs : MeasurableSet s) :
    lengthMeasure s = ∑ i : Sign, volume (branch i ⁻¹' s ∩ Ioi (0 : ℝ)) := by
  simp only [lengthMeasure,sum_apply,rayLength_apply _ hs]

theorem length_singleton (x : Point) : lengthMeasure {x} = 0 := by
  rw [length_apply (measurableSet_singleton x)]
  apply Finset.sum_eq_zero
  intro i _
  apply measure_mono_null _ (measure_singleton (μ := volume) (radius x))
  rintro t ⟨et,ht⟩
  change branch i t = x at et
  change t = radius x
  rw [← et, radius_branch _ (le_of_lt ht)]

instance : NullSingletonClass lengthMeasure := ⟨length_singleton⟩

theorem branch_distance_formula (i j : Sign) {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    dist (branch i t) (branch j a) = if i = j then |t-a| else t+a := by
  rcases ha.eq_or_lt with h|h
  · subst a; rw [branch_zero,← radius_dist,radius_branch _ ht.le]; simp [abs_of_pos ht]
  · rw [branch_pos i ht,branch_pos j h]; rfl

theorem ball_preimage (i j : Sign) {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    branch i ⁻¹' ball (branch j a) r ∩ Ioi 0 =
      if i = j then Ioo (max 0 (a-r)) (a+r) else Ioo 0 (r-a) := by
  ext t
  rw [mem_inter_iff,mem_preimage,mem_ball,mem_Ioi]
  by_cases ht : 0 < t
  · rw [branch_distance_formula i j ht ha]
    split <;> simp [abs_lt,max_lt_iff] <;> grind
  · split <;> simp [ht,max_lt_iff]

theorem ray_ball (i j : Sign) {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    rayLength i (ball (branch j a) r) = ENNReal.ofReal
      (max (r-a) 0 + (if i = j then 2 * min r a else 0)) := by
  rw [rayLength_apply i measurableSet_ball,ball_preimage i j ha]
  split
  · rw [Real.volume_Ioo]
    congr 1; simp only [min_def,max_def]; split_ifs <;> linarith
  · rw [Real.volume_Ioo,add_zero,ENNReal.ofReal_max]; simp

theorem length_ball (x : Point) {r : ℝ} (hr : 0 ≤ r) :
    lengthMeasure (ball x r) = ENNReal.ofReal (2*r + max (r-radius x) 0) := by
  let j := label x
  let a := radius x
  have ha : 0 ≤ a := radius_nonneg _
  have h (i : Sign) : rayLength i (ball x r) =
      ENNReal.ofReal (max (r-a) 0 + (if i = j then 2 * min r a else 0)) := by
    simpa [j,a,point_rep] using ray_ball i j ha r
  rw [lengthMeasure,sum_apply]
  simp_rw [h]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_ite_eq',Finset.card_univ,
      sign_count]
    change _ = 2 * r + max (r-a) 0
    simp [nsmul_eq_mul,min_def,max_def]; split_ifs <;> linarith
  · intro i _
    apply add_nonneg (le_max_right _ _)
    split
    · exact mul_nonneg (by norm_num) (le_min hr ha)
    · exact le_rfl

theorem length_ball_root {r : ℝ} (hr : 0 ≤ r) :
    lengthMeasure (ball O r) = ENNReal.ofReal (3*r) := by
  rw [length_ball O hr]
  change ENNReal.ofReal (2*r + max (r-0) 0) = _
  rw [sub_zero,max_eq_left hr]; congr 1; ring

instance : IsLocallyFiniteMeasure lengthMeasure := by
  constructor
  intro x
  exact ⟨ball x 1,ball_mem_nhds x one_pos,by rw [length_ball x zero_le_one]; finiteness⟩

end Tripod
