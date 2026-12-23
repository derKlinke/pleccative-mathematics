module
public import Tripod.Analysis.SignedSeries
public import Tripod.Analysis.ZeroDimension

/-! A countable cover by intervals with a common lower estimate. Prefix
bounds apply in each interval even if the original zero is multiple. -/
@[expose] public section
noncomputable section
namespace Tripod
open Set Real Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal MeasureTheory

variable {c e : Itinerary} {x y B d : ℝ} {k : ℕ}

theorem signed_prefix (he : samePrefix k c e) (hx : |x| ≤ B) :
    |signedSeries c x - signedSeries e x| ≤ 2 * taylorTail B k := by
  have hp : ∑ j ∈ Finset.range k, stepSign (c j) * taylorSize x j =
      ∑ j ∈ Finset.range k, stepSign (e j) * taylorSize x j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [he j (Finset.mem_range.mp hj)]
  have h (b : Itinerary) : Summable fun j => stepSign (b j) * taylorSize x j :=
    signed_summable b x 0
  rw [signedSeries,signedSeries,← (h c).sum_add_tsum_nat_add k,
    ← (h e).sum_add_tsum_nat_add k,hp,add_sub_add_left_eq_sub]
  exact (abs_sub _ _).trans (by
    linarith [signed_tail_bound c x k,signed_tail_bound e x k,taylor_tail_mono (abs_nonneg _) hx k])

variable (z : ℝ)

def rootEstimate (a b : ℚ) (m : ℕ) (x : ℝ) (c : Itinerary) : Prop :=
  x ∈ Ioo (a : ℝ) b ∧ signedSeries c x = z ∧
    ∀ y ∈ Ioo (a : ℝ) b, |y-x| ≤ (m:ℝ) * |signedSeries c y - z|

def rootPatch (a b : ℚ) (m : ℕ) := {x | ∃ c, rootEstimate z a b m x c}

theorem signed_cover : simpleLevel z ⊆ ⋃ a : ℚ, ⋃ b : ℚ, ⋃ m : ℕ, rootPatch z a b m := by
  intro t ht
  obtain ⟨c,hc,hc'⟩ := ht
  obtain ⟨m,hm⟩ := signed_local c t hc hc'
  obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm
  obtain ⟨a,hla,hat⟩ := exists_rat_btwn hl
  obtain ⟨b,htb,hbu⟩ := exists_rat_btwn hu
  exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,mem_iUnion.mpr
    ⟨m,c,⟨hat,htb⟩,hc,fun _ hy => hs ⟨hla.trans hy.1,hy.2.trans hbu⟩⟩⟩⟩

variable (a b : ℚ) (m : ℕ)

/-- The interval fixes the argument bound. The integer bounds the
inverse slope at the particular root selected on that interval. -/
def rootCylinder (k : ℕ) (w : Fin k → Bool) : Set ℝ :=
  {x | ∃ c, rootEstimate z a b m x c ∧ ∀ i : Fin k, c i.val = w i}

theorem patch_cover (k : ℕ) : rootPatch z a b m ⊆ ⋃ w, rootCylinder z a b m k w := by
  rintro t ⟨c,hc⟩
  exact mem_iUnion.mpr ⟨fun i => c i.val,c,hc,fun _ => rfl⟩

theorem patch_width (k : ℕ) (w : Fin k → Bool) :
    ediam (rootCylinder z a b m k w) ≤
      ENNReal.ofReal ((m:ℝ) * 2 * taylorTail (|(a:ℝ)| + |(b:ℝ)|) k) := by
  apply ediam_le
  rintro t ⟨c,hc,ht⟩ s ⟨e,he,hs⟩
  rw [edist_dist,dist_comm,Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  have hn : samePrefix k c e :=
    fun j hj => (ht ⟨j,hj⟩).trans (hs ⟨j,hj⟩).symm
  have hb : |s| ≤ |(a:ℝ)| + |(b:ℝ)| := by
    apply abs_le.mpr
    constructor
    · linarith [he.1.1,neg_le_abs (a:ℝ),abs_nonneg (b:ℝ)]
    · linarith [he.1.2,le_abs_self (b:ℝ),abs_nonneg (a:ℝ)]
  have hx := signed_prefix hn hb
  rw [he.2.1] at hx
  rw [mul_assoc]
  exact (hc.2.2 _ he.1).trans (mul_le_mul_of_nonneg_left hx (by positivity))

/-- Rescaling the argument absorbs the number of coefficient words. -/
theorem tail_scale {a : ℝ} (ha : 1 ≤ a) (hB : 0 ≤ B) (k : ℕ) :
    a^k * taylorTail B k ≤ taylorTail (a*B) k := by
  unfold taylorTail
  rw [← (taylor_summable B k).tsum_mul_left]
  apply ((taylor_summable B k).mul_left _).tsum_le_tsum _ (taylor_summable _ k)
  intro j
  simp only [taylorSize,mul_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (Nat.le_add_left k j))
      (pow_nonneg hB _)) (by positivity)

theorem tail_cost (hd : 0 < d) (hB : 0 ≤ B) {A : ℝ} (hA : 0 ≤ A) :
    Tendsto (fun k : ℕ => (2:ℝ)^k * (A * taylorTail B k)^d) atTop (𝓝 0) := by
  let a := (2:ℝ) ^ d⁻¹
  have ha : 1 ≤ a := one_le_rpow (by norm_num) (by positivity)
  have ha' : 0 ≤ a := zero_le_one.trans ha
  have ht := ((taylor_tail_limit (a*B)).const_mul A).rpow_const (Or.inr hd.le)
  rw [mul_zero,Real.zero_rpow hd.ne'] at ht
  refine squeeze_zero (fun k => mul_nonneg (by positivity)
    (rpow_nonneg (mul_nonneg hA (taylor_tail_nonneg hB k)) _)) (fun k => ?_) ht
  have hl : a^k * (A * taylorTail B k) ≤ A * taylorTail (a*B) k := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (tail_scale ha hB k) hA
  have e := Real.rpow_le_rpow (mul_nonneg (pow_nonneg ha' _)
    (mul_nonneg hA (taylor_tail_nonneg hB k))) hl hd.le
  rw [Real.mul_rpow (pow_nonneg ha' _) (mul_nonneg hA (taylor_tail_nonneg hB k)),
    ← Real.rpow_pow_comm ha',show a ^ d = 2 from
      Real.rpow_inv_rpow (by norm_num) hd.ne'] at e
  exact e

theorem patch_null (hd : 0 < d) : μH[d] (rootPatch z a b m) = 0 := by
  let B : ℝ := |(a:ℝ)| + |(b:ℝ)|
  let A : ℝ := (m:ℝ) * 2
  have hb : 0 ≤ B := by unfold B; positivity
  have ha : 0 ≤ A := by unfold A; positivity
  exact binary_cover_zero (rootCylinder z a b m) hd
    (fun k => mul_nonneg ha (taylor_tail_nonneg hb k))
    (by simpa only [mul_zero] using (taylor_tail_limit B).const_mul A)
    (tail_cost hd hb ha) (patch_width z a b m) (patch_cover z a b m)

theorem simple_hausdorff (hd : 0 < d) : μH[d] (simpleLevel z) = 0 :=
  measure_mono_null (signed_cover z) (measure_iUnion_null fun a =>
    measure_iUnion_null fun b => measure_iUnion_null fun m => patch_null z a b m hd)

theorem signed_hausdorff (hd : 0 < d) : μH[d] (signedLevel z) = 0 :=
  measure_mono_null (signed_level_split z)
    (measure_union_null (simple_hausdorff z hd) (simple_hausdorff 0 hd))

theorem signed_dimension : dimH (signedLevel z) = 0 :=
  dimension_zero_of_null fun _ hd => signed_hausdorff z hd

theorem signed_null : volume (signedLevel z) = 0 := by
  rw [← hausdorffMeasure_real,signed_hausdorff z one_pos]

end Tripod
