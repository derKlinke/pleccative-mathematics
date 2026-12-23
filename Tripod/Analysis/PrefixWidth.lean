module
public import Tripod.Analysis.Decode

/-! Agreement of finite words controls the distance between the corresponding
roots. The metric estimate applies even before admissibility is imposed. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point Set Filter Topology

def samePrefix (k : ℕ) (c d : Itinerary) := ∀ j < k, c j = d j

def prefixWidth (k : ℕ) : ℝ := 12 / (k+2).factorial

variable {k : ℕ} {c d : Itinerary} {t : ℝ}

theorem samePrefix.symm (h : samePrefix k c d) : samePrefix k d c :=
  fun i hi => (h i hi).symm

theorem codeSign_prefix (h : samePrefix k c d) {j : ℕ} (hj : j ≤ k) :
    codeSign c j = codeSign d j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [codeSign,codeSign,ih (by omega),h j hj]

theorem codeTail_prefix (ht : 0 ≤ t) (c : Itinerary) (k : ℕ) :
    codeTail c t 0 = (∑ j ∈ Finset.range k, codeTerm c t j) + codeTail c t k := by
  have hs : Summable (codeTerm c t) := by simpa using code_summable c ht 0
  simpa only [codeTail,Nat.add_zero] using (hs.sum_add_tsum_nat_add k).symm

theorem codeValue_prefix (h : samePrefix k c d) (ht : t ∈ Icc (0:ℝ) 1) :
    |codeValue c t - codeValue d t| ≤ 2 * taylorTail 1 (k+2) := by
  have hsum : ∑ j ∈ Finset.range k, codeTerm c t j =
      ∑ j ∈ Finset.range k, codeTerm d t j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [codeTerm,codeTerm,codeSign_prefix h (Finset.mem_range.mp hj).le]
  rw [codeValue,codeValue,add_sub_add_left_eq_sub,codeTail_prefix ht.1 c k,
    codeTail_prefix ht.1 d k,hsum,add_sub_add_left_eq_sub]
  exact (abs_sub _ _).trans (by
    linarith [codeTail_abs c ht.1 k,codeTail_abs d ht.1 k,taylor_tail_mono ht.1 ht.2 (k+2)])

theorem codeRoot_change (h : samePrefix k c d) (hle : codeRoot c ≤ codeRoot d) :
    codeRoot d - codeRoot c ≤ prefixWidth k := by
  have e := codeValue_slope c (codeRoot_mem c).1.le hle (codeRoot_mem d).2.le
  have ht := codeRoot_mem d
  have f := codeValue_prefix h (t := codeRoot d) ⟨ht.1.le,ht.2.le⟩
  rw [codeRoot_eq] at e f
  have b := taylor_tail_bound (t := 1) (n := k+2) (by simp) (by omega)
  rw [taylorSize,one_pow] at b
  unfold prefixWidth
  rw [one_div] at b
  rw [div_eq_mul_inv]
  linarith [(abs_le.mp f).2]

theorem codeRoot_distance (h : samePrefix k c d) : dist (codeRoot c) (codeRoot d) ≤ prefixWidth k := by
  rw [Real.dist_eq]
  rcases le_total (codeRoot c) (codeRoot d) with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr e),neg_sub]; exact codeRoot_change h e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]; exact codeRoot_change h.symm e

theorem prefixWidth_pos (n : ℕ) : 0 < prefixWidth n := by unfold prefixWidth; positivity

theorem prefixWidth_limit : Tendsto prefixWidth atTop (𝓝 0) := by
  have h := ((Real.summable_pow_div_factorial 1).tendsto_atTop_zero.comp
    (tendsto_add_atTop_nat 2)).const_mul 12
  unfold prefixWidth
  simpa [Function.comp_def,div_eq_mul_inv] using h

theorem eventually_samePrefix (c : Itinerary) (k : ℕ) :
    ∀ᶠ d in 𝓝 c, samePrefix k d c := by
  have he (j : Fin k) : ∀ᶠ d in 𝓝 c, d j.val = c j.val := by
    have h : Tendsto (fun d : Itinerary => d j.val) (𝓝 c) (𝓝 (c j.val)) :=
      (continuous_apply j.val).continuousAt
    exact h.eventually (show ∀ᶠ b in 𝓝 (c j.val), b = c j.val by simp [nhds_discrete])
  filter_upwards [eventually_all.mpr he] with d hd
  exact fun j hj => hd ⟨j,hj⟩

theorem codeRoot_continuous : Continuous codeRoot := by
  refine continuous_iff_continuousAt.mpr fun c => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := (prefixWidth_limit.eventually_lt_const hε).exists
  filter_upwards [eventually_samePrefix c k] with d hd
  exact lt_of_le_of_lt (codeRoot_distance hd) hk

end Tripod
