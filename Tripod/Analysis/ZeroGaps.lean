module
public import Tripod.Analysis.ExtremalWords
public import Tripod.Analysis.ZeroBounds

/-! Successive magnifications around the all-switch itinerary. The
numerical endpoints of the gaps use exact rational Taylor bounds. -/
@[expose] public section
noncomputable section
namespace Tripod
open Set

/-- A prefix of n switches followed by digit b, padded with switches. -/
def forkCode (n : ℕ) (b : Bool) : Itinerary := fun k => if k = n then b else false

theorem fork_admissible (n : ℕ) (hn : 0 < n) (b : Bool) : admissible (forkCode n b) := by
  refine ⟨by simp [forkCode,hn.ne],?_⟩
  intro k hk
  by_cases h : k = n
  · subst k; simp [forkCode]
  · simp [forkCode,h] at hk

theorem fork_false (n : ℕ) : forkCode n false = switchCode := by
  funext k; simp [forkCode,switchCode]

theorem fork_prefix (n : ℕ) (b : Bool) (c : Itinerary) :
    samePrefix (n+1) (forkCode n b) c ↔ samePrefix n switchCode c ∧ c n = b := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_,?_⟩
    · simpa [forkCode,hk.ne,switchCode] using h k (by omega)
    · simpa [forkCode] using (h n (by omega)).symm
  · rintro ⟨h,hb⟩ k hk
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with e|e
    · subst k; simp [forkCode,hb]
    · simpa [forkCode,e.ne,switchCode] using h k e

theorem switch_split (n : ℕ) :
    prefixZeros switchCode n =
      prefixZeros (forkCode n false) (n+1) ∪ prefixZeros (forkCode n true) (n+1) := by
  unfold prefixZeros
  rw [← image_union]
  congr 1
  ext c
  simp only [mem_ofPred_eq,mem_union,fork_prefix]
  cases c n <;> simp

/-- Left or right endpoint of a child interval in the magnification diagram. -/
def forkEnd (n : ℕ) (b lower : Bool) :=
  codeRoot (extremalWord (forkCode n b) (n+1) lower)

theorem fork_bounds (n : ℕ) (hn : 0 < n) (b : Bool) :
    IsLeast (prefixZeros (forkCode n b) (n+1)) (forkEnd n b true) ∧
    IsGreatest (prefixZeros (forkCode n b) (n+1)) (forkEnd n b false) :=
  ⟨prefix_minimum (fork_admissible n hn b) _, prefix_maximum (fork_admissible n hn b) _⟩

theorem zoom_one :
    (0.768374255 < forkEnd 1 false false ∧ forkEnd 1 false false < 0.768374256) ∧
    (0.785393117 < forkEnd 1 true true ∧ forkEnd 1 true true < 0.785393118) := by
  constructor <;> unfold forkEnd <;>
    apply bracket_root _ 12 (by norm_num) (by norm_num) <;>
    norm_num [codePolynomial, Finset.sum_range_succ, codeTerm, state_sign, taylorSize,
      Nat.factorial,wordState,chooseDigit,forkCode]

theorem zoom_two :
    (0.765549157 < forkEnd 2 true false ∧ forkEnd 2 true false < 0.765549158) ∧
    (0.768001909 < forkEnd 2 false true ∧ forkEnd 2 false true < 0.768001910) := by
  constructor <;> unfold forkEnd <;>
    apply bracket_root _ 12 (by norm_num) (by norm_num) <;>
    norm_num [codePolynomial, Finset.sum_range_succ, codeTerm, state_sign, taylorSize,
      Nat.factorial,wordState,chooseDigit,forkCode]

theorem zoom_three :
    (0.768042648 < forkEnd 3 false false ∧ forkEnd 3 false false < 0.768042649) ∧
    (0.768370321 < forkEnd 3 true true ∧ forkEnd 3 true true < 0.768370322) := by
  constructor <;> unfold forkEnd <;>
    apply bracket_root _ 12 (by norm_num) (by norm_num) <;>
    norm_num [codePolynomial, Finset.sum_range_succ, codeTerm, state_sign, taylorSize,
      Nat.factorial,wordState,chooseDigit,forkCode]


theorem switch_prefix_one : prefixZeros switchCode 1 = unitZeros 1 := by
  rw [unitZeros_image,prefixZeros]
  congr 1
  ext c
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h,?_⟩
    change admissible c at h
    intro j hj
    rw [show j = 0 by omega]
    exact h.1.symm

/-- An explicit interval omitted at the second comparison. -/
theorem zero_gap {t : ℝ} (ht : t ∈ unitZeros 1) :
    t < 0.768374256 ∨ 0.785393117 < t := by
  rw [← switch_prefix_one, switch_split] at ht
  rcases ht with h|h
  · exact Or.inl (((fork_bounds 1 (by decide) false).2.2 h).trans_lt zoom_one.1.2)
  · exact Or.inr (zoom_one.2.1.trans_le ((fork_bounds 1 (by decide) true).1.2 h))

end Tripod
