module
public import Tripod.Analysis.PrefixWidth

/-! The first unequal Taylor coefficient orders the roots of the coding
equations. The two extremal admissible itineraries have period three. -/
@[expose] public section
noncomputable section
namespace Tripod
open Set Point

variable {c d : Itinerary} {k : ℕ} {t : ℝ}

theorem firstCodeDifference (h : c ≠ d) : ∃ k, samePrefix k c d ∧ c k ≠ d k := by
  have ex : ∃ k, c k ≠ d k := Function.ne_iff.mp h
  exact ⟨Nat.find ex, fun j hj => not_not.mp (Nat.find_min ex hj), Nat.find_spec ex⟩

theorem firstSign_opposite (h : samePrefix k c d) (hd : c k ≠ d k) :
    codeSign d (k+1) = -codeSign c (k+1) := by
  rw [codeSign,codeSign, codeSign_prefix h le_rfl]
  cases ec : c k <;> cases ed : d k <;> simp_all [stepSign]

theorem codeValue_order (ht : t ∈ Ioo (0:ℝ) 1) (h : samePrefix k c d)
    (hc : codeSign c (k+1) = 1) (hd : codeSign d (k+1) = -1) :
    codeValue d t < codeValue c t := by
  have hsum : ∑ j ∈ Finset.range (k+1), codeTerm c t j =
      ∑ j ∈ Finset.range (k+1), codeTerm d t j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [codeTerm,codeTerm,codeSign_prefix h (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  have hc' := codeRadius_pos c (t := t) ⟨ht.1,ht.2.le⟩ (k+1)
  have hd' := codeRadius_pos d (t := t) ⟨ht.1,ht.2.le⟩ (k+1)
  rw [codeRadius,hc] at hc'
  rw [codeRadius,hd] at hd'
  rw [codeValue,codeValue,codeTail_prefix ht.1.le c (k+1),
    codeTail_prefix ht.1.le d (k+1),hsum]
  linarith

theorem codeRoot_order (h : samePrefix k c d)
    (hc : codeSign c (k+1) = 1) (hd : codeSign d (k+1) = -1) :
    codeRoot c < codeRoot d := by
  have e := codeValue_order (codeRoot_mem d) h hc hd
  rw [codeRoot_eq] at e
  have x := codeRoot_mem c
  have y := codeRoot_mem d
  apply (codeValue_strict c).lt_iff_lt ⟨x.1.le,x.2.le⟩ ⟨y.1.le,y.2.le⟩ |>.mp
  rwa [codeRoot_eq]

/-- Repetition of 001. -/
def leftCode : Itinerary := fun k => decide (k % 3 = 2)

/-- Repetition of 010. -/
def rightCode : Itinerary := fun k => decide (k % 3 = 1)

theorem left_admissible : admissible leftCode := by
  refine ⟨rfl,?_⟩
  intro k
  simp only [leftCode,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem right_admissible : admissible rightCode := by
  refine ⟨rfl,?_⟩
  intro k
  simp only [rightCode,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem left_sign (n : ℕ) : codeSign leftCode n = if n % 3 = 1 then -1 else 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [codeSign,ih,stepSign,leftCode,decide_eq_true_eq]
    split_ifs <;> norm_num <;> omega

theorem right_sign (n : ℕ) : codeSign rightCode n = if n % 3 = 0 then 1 else -1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [codeSign,ih,stepSign,rightCode,decide_eq_true_eq]
    split_ifs <;> norm_num <;> omega

/-- A first difference between admissible words must follow a switch. -/
theorem difference_after_switch (hc : admissible c) (hd : admissible d)
    (h : samePrefix k c d) (hne : c k ≠ d k) : ∃ j, k = j+1 ∧ c j = false := by
  cases k with
  | zero => exact (hne (hc.1.trans hd.1.symm)).elim
  | succ j =>
    refine ⟨j,rfl,?_⟩
    cases e : c j
    · rfl
    · have e' := (h j (by omega)).symm.trans e
      exact (hne ((hc.2 j e).trans (hd.2 j e').symm)).elim

theorem leftCode_le (hc : admissible c) : codeRoot leftCode ≤ codeRoot c := by
  by_cases he : leftCode = c
  · rw [he]
  obtain ⟨k,hk,hne⟩ := firstCodeDifference he
  obtain ⟨j,rfl,hj⟩ := difference_after_switch left_admissible hc hk hne
  have e : codeSign leftCode (j+1+1) = 1 := by
    simp only [leftCode,decide_eq_false_iff_not] at hj
    rw [left_sign,ite_eq_right (by omega)]
  exact (codeRoot_order hk e (by rw [firstSign_opposite hk hne,e])).le

theorem le_rightCode (hc : admissible c) : codeRoot c ≤ codeRoot rightCode := by
  by_cases he : rightCode = c
  · rw [he]
  obtain ⟨k,hk,hne⟩ := firstCodeDifference he
  obtain ⟨j,rfl,hj⟩ := difference_after_switch right_admissible hc hk hne
  have e : codeSign rightCode (j+1+1) = -1 := by
    simp only [rightCode,decide_eq_false_iff_not] at hj
    rw [right_sign,ite_eq_right (by omega)]
  exact (codeRoot_order hk.symm (by rw [firstSign_opposite hk hne,e,neg_neg]) e).le

theorem first_zero : IsLeast (unitZeros 1) (codeRoot leftCode) := by
  refine ⟨⟨codeRoot_mem _,codeRoot_zero left_admissible⟩,?_⟩
  intro t ht
  simpa only [decode_zero ht] using leftCode_le (decoded_admissible ht)

theorem last_unit_zero : IsGreatest (unitZeros 1) (codeRoot rightCode) := by
  refine ⟨⟨codeRoot_mem _,codeRoot_zero right_admissible⟩,?_⟩
  intro t ht
  simpa only [decode_zero ht] using le_rightCode (decoded_admissible ht)

end Tripod
