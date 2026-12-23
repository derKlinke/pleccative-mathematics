module
public import Tripod.Analysis.UnitExponential

/-! Geometric control of the ordinary Taylor tails on the unit interval.
The ratio bound is summed over an entire tail before rearrangement. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point Set Filter Topology

def taylorSize (t : ℝ) (n : ℕ) := t^n / n.factorial
def taylorTail (t : ℝ) (n : ℕ) := ∑' j, taylorSize t (j+n)

variable {t s : ℝ}

theorem taylor_pos (ht : 0 < t) (n : ℕ) : 0 < taylorSize t n := by
  unfold taylorSize; positivity

theorem taylor_nonneg (ht : 0 ≤ t) (n : ℕ) : 0 ≤ taylorSize t n := by
  unfold taylorSize; positivity

theorem taylor_mono (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) :
    taylorSize s n ≤ taylorSize t n :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ hs hst _) (by positivity)

theorem taylor_summable (t : ℝ) (n : ℕ) :
    Summable (fun j => taylorSize t (j+n)) :=
  (summable_nat_add_iff n).mpr (Real.summable_pow_div_factorial t)

theorem taylor_tail_exp (t : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, taylorSize t j) + taylorTail t n = Real.exp t := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial t).sum_add_tsum_nat_add n

theorem taylor_tail_succ (t : ℝ) (n : ℕ) :
    taylorTail t n = taylorSize t n + taylorTail t (n+1) := by
  have e := taylor_tail_exp t (n+1)
  rw [Finset.sum_range_succ] at e
  linarith [taylor_tail_exp t n]

theorem taylor_tail_nonneg (ht : 0 ≤ t) (n : ℕ) : 0 ≤ taylorTail t n :=
  tsum_nonneg (fun _ => taylor_nonneg ht _)

theorem taylor_tail_mono (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) :
    taylorTail s n ≤ taylorTail t n :=
  (taylor_summable s n).tsum_le_tsum (fun _ => taylor_mono hs hst _) (taylor_summable t n)

theorem taylor_tail_limit (t : ℝ) : Tendsto (taylorTail t) atTop (𝓝 0) :=
  tendsto_sum_nat_add (taylorSize t)

theorem taylor_step (t : ℝ) (n : ℕ) :
    ((n:ℝ) + 1) * taylorSize t (n+1) = t * taylorSize t n := by
  simp only [taylorSize,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem taylor_ratio (ht : t ∈ Icc (0:ℝ) 1) {n : ℕ} (hn : 2 ≤ n) :
    3 * taylorSize t (n+1) ≤ taylorSize t n := by
  have he : (2:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [taylor_step t n,taylor_nonneg ht.1 (n+1),taylor_nonneg ht.1 n,ht.2]

theorem taylor_tail_half (ht : t ∈ Icc (0:ℝ) 1) {n : ℕ} (hn : 2 ≤ n) :
    taylorTail t (n+1) ≤ taylorSize t n / 2 := by
  have e : 3 * taylorTail t (n+1) ≤ taylorTail t n := by
    unfold taylorTail
    rw [← (taylor_summable t (n+1)).tsum_mul_left 3]
    apply ((taylor_summable t (n+1)).mul_left 3).tsum_le_tsum _ (taylor_summable t n)
    intro j
    rw [← Nat.add_assoc]
    exact taylor_ratio ht (by omega)
  linarith [taylor_tail_succ t n]

theorem taylor_tail_bound (ht : t ∈ Icc (0:ℝ) 1) {n : ℕ} (hn : 2 ≤ n) :
    taylorTail t n ≤ 3/2 * taylorSize t n := by
  linarith [taylor_tail_succ t n,taylor_tail_half ht hn]

theorem unit_power_change (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (n : ℕ) :
    t^n - s^n ≤ n * (t-s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst n) (sub_nonneg.mpr ht)
    have b := mul_le_mul_of_nonneg_right (pow_le_one₀ hs (hst.trans ht) (n := n))
      (sub_nonneg.mpr hst)
    linarith

theorem taylor_change (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (n : ℕ) :
    |taylorSize t (n+1) - taylorSize s (n+1)| ≤ taylorSize 1 n * (t-s) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (taylor_mono hs hst _))]
  have e := unit_power_change hs hst ht (n+1)
  simp only [taylorSize,Nat.factorial_succ,Nat.cast_mul,one_pow,← sub_div]
  rw [div_le_iff₀ (by positivity)]
  exact e.trans_eq (by field_simp)

end Tripod
