module
public import Tripod.Analysis.ZeroOrder

/-! Extremal zero radii for arbitrary finite prefixes. The state records
the sign of the coefficient and whether a switch is forced. -/
@[expose] public section
noncomputable section
namespace Tripod
open Set

/-- Once the fixed prefix ends, choose the preferred next sign whenever
admissibility allows both digits. -/
def chooseDigit (c : Itinerary) (n : ℕ) (prefer : Bool) (k : ℕ) (s : Bool × Bool) :=
  if k < n then c k else !s.2 && (s.1 == prefer)

def wordState (c : Itinerary) (n : ℕ) (prefer : Bool) : ℕ → Bool × Bool
  | 0 => (true,true)
  | k+1 =>
    let s := wordState c n prefer k
    let b := chooseDigit c n prefer k s
    (if b then s.1 else !s.1, b)

def extremalWord (c : Itinerary) (n : ℕ) (prefer : Bool) : Itinerary :=
  fun k => chooseDigit c n prefer k (wordState c n prefer k)

/-- All zeros whose codes have the prescribed prefix. -/
def prefixZeros (c : Itinerary) (n : ℕ) : Set ℝ :=
  codeRoot '' {d | admissible d ∧ samePrefix n c d}

variable {c d : Itinerary} {n k : ℕ}

theorem extremal_prefix (c : Itinerary) (n : ℕ) (b : Bool) :
    samePrefix n c (extremalWord c n b) := by
  intro j hj
  simp [extremalWord,chooseDigit,hj]

theorem state_succ (c : Itinerary) (n : ℕ) (b : Bool) (k : ℕ) :
    wordState c n b (k+1) =
      (if extremalWord c n b k then (wordState c n b k).1 else !(wordState c n b k).1,
       extremalWord c n b k) := rfl

theorem extremal_admissible (hc : admissible c) (n : ℕ) (b : Bool) :
    admissible (extremalWord c n b) := by
  constructor
  · simp [extremalWord,chooseDigit,wordState,hc.1]
  · intro k hk
    by_cases h : k+1 < n
    · rw [← extremal_prefix c n b _ h]
      rw [← extremal_prefix c n b _ (by omega : k < n)] at hk
      exact hc.2 k hk
    · change chooseDigit c n b (k+1) (wordState c n b (k+1)) = false
      rw [state_succ, hk]
      simp [chooseDigit,h]

theorem state_sign (c : Itinerary) (n : ℕ) (b : Bool) (k : ℕ) :
    codeSign (extremalWord c n b) k = if (wordState c n b k).1 then 1 else -1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [codeSign,ih,state_succ]
    cases (extremalWord c n b k) <;> cases (wordState c n b k).1 <;> norm_num [stepSign]

theorem extremal_sign {b : Bool} (hc : admissible c) (hd : admissible d)
    (hs : samePrefix n c d) (hk : samePrefix k (extremalWord c n b) d)
    (hne : extremalWord c n b k ≠ d k) :
    codeSign (extremalWord c n b) (k+1) = if b then 1 else -1 := by
  have hn : ¬k < n := fun h => hne (((extremal_prefix c n b k h).symm).trans (hs k h))
  obtain ⟨j,rfl,hj⟩ := difference_after_switch (extremal_admissible hc n b) hd hk hne
  have he : (wordState c n b (j+1)).2 = false := hj
  have e : extremalWord c n b (j+1) = ((wordState c n b (j+1)).1 == b) := by
    simp [extremalWord,chooseDigit,hn,he]
  rw [state_sign,state_succ,e]
  cases (wordState c n b (j+1)).1 <;> cases b <;> rfl

theorem prefix_minimum (hc : admissible c) (n : ℕ) :
    IsLeast (prefixZeros c n) (codeRoot (extremalWord c n true)) := by
  refine ⟨⟨_,⟨extremal_admissible hc n true,extremal_prefix c n true⟩,rfl⟩,?_⟩
  rintro _ ⟨d,⟨hd,hs⟩,rfl⟩
  by_cases he : extremalWord c n true = d
  · rw [he]
  obtain ⟨k,hk,hne⟩ := firstCodeDifference he
  have e : codeSign (extremalWord c n true) (k+1) = 1 := extremal_sign hc hd hs hk hne
  exact (codeRoot_order hk e (by rw [firstSign_opposite hk hne,e])).le

theorem prefix_maximum (hc : admissible c) (n : ℕ) :
    IsGreatest (prefixZeros c n) (codeRoot (extremalWord c n false)) := by
  refine ⟨⟨_,⟨extremal_admissible hc n false,extremal_prefix c n false⟩,rfl⟩,?_⟩
  rintro _ ⟨d,⟨hd,hs⟩,rfl⟩
  by_cases he : extremalWord c n false = d
  · rw [he]
  obtain ⟨k,hk,hne⟩ := firstCodeDifference he
  have e : codeSign (extremalWord c n false) (k+1) = -1 := extremal_sign hc hd hs hk hne
  exact (codeRoot_order hk.symm (by rw [firstSign_opposite hk hne,e,neg_neg]) e).le

end Tripod
