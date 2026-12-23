module
public import Tripod.Analysis.ZeroOrder

/-! Closed equations for the two outermost zero radii and the
all-switch example. These are real equations on the open unit interval. -/
@[expose] public section
noncomputable section
namespace Tripod
open Set Point

/-- The itinerary which switches signs at every step. -/
def switchCode : Itinerary := fun _ => false

theorem switch_admissible : admissible switchCode := by simp [switchCode,admissible]

theorem switch_sign (k : ℕ) : codeSign switchCode k = (-1:ℝ) ^ k := by
  induction k with
  | zero => simp [codeSign]
  | succ k ih => rw [codeSign,ih,pow_succ]; rfl

theorem switch_value (t : ℝ) :
    codeValue switchCode t = 2 * t + Real.exp (-t) - 1 := by
  have h : codeTail switchCode t 0 = taylorTail (-t) 2 := by
    apply tsum_congr
    intro k
    rw [add_zero,codeTerm,switch_sign,taylorSize,taylorSize,neg_eq_neg_one_mul t,
      mul_pow,pow_add (-1:ℝ) k 2]
    ring
  rw [codeValue,h, ← taylor_tail_exp (-t) 2]
  norm_num [Finset.sum_range_succ,taylorSize]
  ring

theorem left_filter_term (t : ℝ) (k : ℕ) :
    filterTerm 1 t (k+2) = -codeTerm leftCode t k := by
  have h := cubicPhase_coeff (k+1)
  rw [← pow_succ'] at h
  rw [filterTerm,one_mul,h,codeTerm,left_sign,taylorSize]
  split_ifs <;> first | ring1 | omega

theorem right_filter_term (t : ℝ) (k : ℕ) :
    filterTerm cubicPhase t (k+2) = codeTerm rightCode t k := by
  rw [filterTerm,cubicPhase_coeff,codeTerm,right_sign,taylorSize]
  split_ifs <;> first | rfl | omega

theorem filter_prefix (z : ℂ) (t : ℝ) :
    filterTerm z t 0 + filterTerm z t 1 + (∑' j, filterTerm z t (j+2)) =
      cubicFilter z t := by
  have h := cubicFilter_sum z t
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] using
    ((h.summable.sum_add_tsum_nat_add 2).trans h.tsum_eq)

theorem left_value (t : ℝ) : codeValue leftCode t = 1 - cubicFilter 1 t := by
  rw [← filter_prefix]
  simp only [left_filter_term,tsum_neg,codeValue,codeTail,add_zero]
  norm_num [filterTerm,cubicPhase]
  ring

theorem right_value (t : ℝ) :
    codeValue rightCode t = 1 + 2 * t + cubicFilter cubicPhase t := by
  have e (j : ℕ) : filterTerm cubicPhase t j =
      (if j % 3 = 2 then 1 else -1) * (t ^ j / j.factorial) := by
    rw [filterTerm,cubicPhase_coeff]
  rw [← filter_prefix]
  simp only [right_filter_term,codeValue,codeTail,add_zero,e 0,e 1]
  norm_num
  ring

variable {t : ℝ}

theorem left_equation (ht : t ∈ Ioo (0:ℝ) 1) :
    t = codeRoot leftCode ↔ cubicFilter 1 t = 0 := by
  constructor
  · rintro rfl
    have e := codeRoot_eq leftCode
    rw [left_value] at e
    linarith
  · intro h
    exact codeRoot_unique leftCode ht (by rw [left_value]; linarith)

theorem right_equation (ht : t ∈ Ioo (0:ℝ) 1) :
    t = codeRoot rightCode ↔ 2 * t + cubicFilter cubicPhase t = 0 := by
  constructor
  · rintro rfl
    have e := codeRoot_eq rightCode
    rw [right_value] at e
    linarith
  · intro h
    exact codeRoot_unique rightCode ht (by rw [right_value]; linarith)

theorem switch_equation (ht : t ∈ Ioo (0:ℝ) 1) :
    t = codeRoot switchCode ↔ 2 * t + Real.exp (-t) = 2 := by
  constructor
  · rintro rfl
    have e := codeRoot_eq switchCode
    rw [switch_value] at e
    linarith
  · intro h
    exact codeRoot_unique switchCode ht (by rw [switch_value]; linarith)

theorem switch_zero (ht : t ∈ Ioo (0:ℝ) 1) (h : 2 * t + Real.exp (-t) = 2) :
    expP (branch 1 t) = O := by
  rw [(switch_equation ht).mpr h]
  exact codeRoot_zero switch_admissible

end Tripod
