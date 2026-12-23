module
public import Tripod.Analysis.ZeroEquations

/-! Rational certificates for decimal intervals containing specified
zero radii. Each certificate uses the Taylor polynomial up to degree 13. -/
@[expose] public section
noncomputable section
namespace Tripod
open Set

def codePolynomial (c : Itinerary) (k : ℕ) (t : ℝ) :=
  t + ∑ j ∈ Finset.range k, codeTerm c t j

theorem polynomial_error (c : Itinerary) (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |codeValue c t - codePolynomial c k t| ≤ 3/2 * taylorSize t (k+2) := by
  rw [codeValue,codePolynomial,codeTail_prefix ht.1 c k,add_sub_add_left_eq_sub,
      add_sub_cancel_left]
  exact (codeTail_abs c ht.1 k).trans (taylor_tail_bound ht (by omega))

theorem bracket_root (c : Itinerary) (k : ℕ) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (h : codePolynomial c k a + 3/2 * taylorSize a (k+2) < 1)
    (h' : 1 < codePolynomial c k b - 3/2 * taylorSize b (k+2)) :
    a < codeRoot c ∧ codeRoot c < b := by
  have ht : codeRoot c ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (codeRoot_mem c)
  constructor
  · apply ((codeValue_strict c).lt_iff_lt ha ht).mp
    rw [codeRoot_eq]
    linarith [(abs_le.mp (polynomial_error c k ha)).2]
  · apply ((codeValue_strict c).lt_iff_lt ht hb).mp
    rw [codeRoot_eq]
    linarith [(abs_le.mp (polynomial_error c k hb)).1]

theorem first_zero_bounds :
    0.765509925 < codeRoot leftCode ∧ codeRoot leftCode < 0.765509926 := by
  apply bracket_root leftCode 12 (by norm_num) (by norm_num) <;>
    norm_num [codePolynomial, Finset.sum_range_succ, codeTerm, left_sign, taylorSize, Nat.factorial]

theorem switch_zero_bounds :
    0.768039047 < codeRoot switchCode ∧ codeRoot switchCode < 0.768039048 := by
  apply bracket_root switchCode 12 (by norm_num) (by norm_num) <;>
    norm_num [codePolynomial, Finset.sum_range_succ, codeTerm, switch_sign, taylorSize, Nat.factorial]

theorem last_zero_bounds :
    0.785856177 < codeRoot rightCode ∧ codeRoot rightCode < 0.785856178 := by
  apply bracket_root rightCode 12 (by norm_num) (by norm_num) <;>
    norm_num [codePolynomial, Finset.sum_range_succ, codeTerm, right_sign, taylorSize, Nat.factorial]

theorem zero_interval : unitZeros 1 ⊆ Ioo (0.765509925:ℝ) 0.785856178 :=
  fun _ ht => ⟨first_zero_bounds.1.trans_le (first_zero.2 ht),
    (last_unit_zero.2 ht).trans_lt last_zero_bounds.2⟩

end Tripod
