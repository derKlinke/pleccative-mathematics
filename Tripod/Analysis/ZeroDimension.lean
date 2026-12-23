module
public import Tripod.Analysis.PrefixWidth
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! The zero radii in (0,1) have vanishing Hausdorff measure in every
positive dimension. The cover at level k consists of at most 2^k sets
of diameter at most 12 / (k+2)!. -/
@[expose] public section
noncomputable section
namespace Tripod
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal MeasureTheory

/-- The zero radii with the prescribed first k comparisons. -/
def zeroCylinder (k : ℕ) (w : Fin k → Bool) : Set ℝ :=
  {t ∈ unitZeros 1 | ∀ i : Fin k, retains t i.val = w i}

theorem zero_cover (k : ℕ) : unitZeros 1 ⊆ ⋃ w, zeroCylinder k w :=
  fun t ht => mem_iUnion.mpr ⟨fun i => retains t i.val, ht, fun _ => rfl⟩

theorem cylinder_width (k : ℕ) (w : Fin k → Bool) :
    ediam (zeroCylinder k w) ≤ ENNReal.ofReal (prefixWidth k) := by
  apply ediam_le
  rintro t ⟨ht,hx⟩ s ⟨hs,hy⟩
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have he : samePrefix k (retains t) (retains s) :=
    fun i hi => (hx ⟨i,hi⟩).trans (hy ⟨i,hi⟩).symm
  simpa only [decode_zero ht, decode_zero hs] using codeRoot_distance he

variable {d : ℝ}

/-- At any positive exponent the factorial decay dominates the number of words. -/
theorem prefix_cost_limit (hd : 0 < d) :
    Tendsto (fun k : ℕ => (2 : ℝ)^(k+2) * prefixWidth k ^ d) atTop (𝓝 0) := by
  let a := (2 : ℝ) ^ d⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  have h := (((Real.summable_pow_div_factorial a).tendsto_atTop_zero.comp
    (tendsto_add_atTop_nat 2)).const_mul 12).rpow_const (Or.inr hd.le)
  rw [mul_zero,Real.zero_rpow hd.ne'] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  change (12 * (a^(k+2) / ((k+2).factorial : ℝ))) ^ d = _
  rw [show 12 * (a^(k+2) / ((k+2).factorial : ℝ)) = a^(k+2) * prefixWidth k by
      unfold prefixWidth; ring,
    Real.mul_rpow (pow_nonneg ha _) (prefixWidth_pos k).le, ← Real.rpow_pow_comm ha]
  unfold a
  rw [Real.rpow_inv_rpow (by norm_num) hd.ne']

/-- A general binary covering lemma, used both on the unit interval
and for the unrestricted signed generating series. -/
theorem binary_cover_zero {S : Set ℝ} {width : ℕ → ℝ}
    (U : ∀ k : ℕ, (Fin k → Bool) → Set ℝ) (hd : 0 < d)
    (hw : ∀ k, 0 ≤ width k) (hl : Tendsto width atTop (𝓝 0))
    (hc : Tendsto (fun k : ℕ => (2:ℝ)^k * width k ^ d) atTop (𝓝 0))
    (hb : ∀ k i, ediam (U k i) ≤ ENNReal.ofReal (width k))
    (hu : ∀ k, S ⊆ ⋃ i, U k i) : μH[d] S = 0 := by
  have cost (k : ℕ) : ∑ i, ediam (U k i) ^ d ≤
      ENNReal.ofReal ((2:ℝ)^k * width k ^ d) := by
    calc
      _ ≤ ∑ _i : Fin k → Bool, (ENNReal.ofReal (width k)) ^ d :=
        Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hb k i) hd.le
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
          Fintype.card_bool,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_rpow_of_nonneg (hw k) hd.le]
        norm_num
  have h := Measure.hausdorffMeasure_le_liminf_sum (ι := fun k : ℕ => Fin k → Bool)
    d S (fun k => ENNReal.ofReal (width k))
    (by simpa using ENNReal.tendsto_ofReal hl)
    U (Eventually.of_forall hb) (Eventually.of_forall hu)
  have hlim := (ENNReal.tendsto_ofReal hc).liminf_eq
  rw [ENNReal.ofReal_zero] at hlim
  exact le_bot_iff.mp ((h.trans (liminf_le_liminf (Eventually.of_forall cost))).trans hlim.le)

theorem dimension_zero_of_null {S : Set ℝ} (hs : ∀ d : ℝ, 0 < d → μH[d] S = 0) :
    dimH S = 0 := by
  apply le_bot_iff.mp
  apply dimH_le
  intro d hd
  rcases eq_zero_or_pos d with h | h
  · simp [h]
  · rw [hs _ (show 0 < (d : ℝ) from h)] at hd
    exact (ENNReal.zero_ne_top hd).elim

theorem hausdorff_zero (hd : 0 < d) : μH[d] (unitZeros 1) = 0 := by
  refine binary_cover_zero zeroCylinder hd (fun k => (prefixWidth_pos k).le)
    prefixWidth_limit ?_ cylinder_width zero_cover
  refine squeeze_zero (fun k => mul_nonneg (by positivity)
    (Real.rpow_nonneg (prefixWidth_pos k).le _)) (fun k => ?_) (prefix_cost_limit hd)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : k ≤ k+2))
    (Real.rpow_nonneg (prefixWidth_pos k).le d)

theorem zero_dimension : dimH (unitZeros 1) = 0 :=
  dimension_zero_of_null fun _ hd => hausdorff_zero hd

theorem unitZeros_null : volume (unitZeros 1) = 0 := by
  rw [← hausdorffMeasure_real, hausdorff_zero one_pos]

end Tripod
