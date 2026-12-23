module
public import Tripod.Analysis.PrefixWidth
public import Mathlib.Topology.Instances.CantorSet

/-! Parse admissible itineraries as concatenations of the words 0 and 01.
The zero radii are a topological copy of the Cantor set. -/
@[expose] public section
noncomputable section
namespace Tripod
open Set Filter Topology

def shiftBits (b : Itinerary) : Itinerary := fun n => b (n+1)

/-- Replace false by 0 and true by 01. -/
def expandBits (b : Itinerary) : ℕ → Bool
  | 0 => false
  | 1 => b 0
  | k+2 => if b 0 then expandBits (shiftBits b) k else expandBits (shiftBits b) (k+1)

def nextWord (c : Itinerary) : Itinerary := fun k =>
  if c 1 then c (k+2) else c (k+1)

def parseBits (c : Itinerary) : ℕ → Bool
  | 0 => c 1
  | k+1 => parseBits (nextWord c) k

variable {c b : Itinerary}

theorem expand_zero (h : b 0 = false) (n : ℕ) :
    expandBits b (n+1) = expandBits (shiftBits b) n := by
  cases n <;> simp [expandBits,h]

theorem expand_one (h : b 0 = true) (n : ℕ) :
    expandBits b (n+2) = expandBits (shiftBits b) n := by
  simp [expandBits,h]

theorem expand_admissible (b : Itinerary) : admissible (expandBits b) := by
  refine ⟨rfl,?_⟩
  intro k
  induction k using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    cases k with
    | zero => simp [expandBits]
    | succ k =>
      cases e : b 0 with
      | false =>
        rw [expand_zero e,expand_zero e]
        exact ih k (by omega) _
      | true =>
        cases k with
        | zero => simp [expandBits,e]
        | succ j =>
          rw [expand_one e,expand_one e]
          exact ih j (by omega) _

theorem nextWord_admissible (hc : admissible c) : admissible (nextWord c) := by
  constructor
  · cases e : c 1 with
    | false => simp [nextWord,e]
    | true => simpa [nextWord,e] using hc.2 1 e
  · intro k
    cases e : c 1 <;> simp only [nextWord,e,ite_true,Bool.false_eq_true,ite_false]
    · exact hc.2 (k+1)
    · exact hc.2 (k+2)

theorem nextWord_expand (b : Itinerary) : nextWord (expandBits b) = expandBits (shiftBits b) := by
  funext k
  unfold nextWord
  rw [show expandBits b 1 = b 0 from rfl]
  cases e : b 0
  · exact expand_zero e k
  · exact expand_one e k

theorem parse_expand (b : Itinerary) : parseBits (expandBits b) = b := by
  funext n
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [parseBits,nextWord_expand,ih]; rfl

theorem shift_parse (c : Itinerary) : shiftBits (parseBits c) = parseBits (nextWord c) := rfl

theorem expand_parse (hc : admissible c) : expandBits (parseBits c) = c := by
  funext k
  induction k using Nat.strong_induction_on generalizing c with
  | ind k ih =>
    cases k with
    | zero => exact hc.1.symm
    | succ k =>
      cases e : c 1 with
      | false =>
        rw [expand_zero (show parseBits c 0 = false from e),shift_parse,
          ih k (by omega) (nextWord_admissible hc)]
        simp [nextWord,e]
      | true =>
        cases k with
        | zero => rfl
        | succ j =>
          rw [expand_one (show parseBits c 0 = true from e),shift_parse,
            ih j (by omega) (nextWord_admissible hc)]
          simp [nextWord,e]

theorem expandBits_continuous : Continuous expandBits := by
  apply continuous_pi
  intro k
  have hs : Continuous shiftBits := continuous_pi fun j => continuous_apply (j+1)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact continuous_const
    | 1 => exact continuous_apply 0
    | k+2 =>
      have hl := (ih k (by omega)).comp hs
      have hr := (ih (k+1) (by omega)).comp hs
      have ht : Continuous (fun p : Bool × Bool × Bool => if p.1 then p.2.1 else p.2.2) :=
        continuous_of_discreteTopology
      exact ht.comp ((continuous_apply 0).prodMk (hl.prodMk hr))

def binaryZeros : Itinerary ≃ unitZeros 1 where
  toFun b := ⟨codeRoot (expandBits b), codeRoot_mem _, codeRoot_zero (expand_admissible b)⟩
  invFun x := parseBits (retains x.val)
  left_inv b := by
    change parseBits (retains (codeRoot (expandBits b))) = b
    rw [recover_code (expand_admissible b), parse_expand]
  right_inv x := by
    apply Subtype.ext
    change codeRoot (expandBits (parseBits (retains x.val))) = x.val
    rw [expand_parse (decoded_admissible x.property), decode_zero x.property]

def binaryZeroHomeo : Itinerary ≃ₜ unitZeros 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := binaryZeros)
    ((codeRoot_continuous.comp expandBits_continuous).subtype_mk _)

/-- A homeomorphism from the middle-thirds Cantor set to the zero radii. -/
def cantorZeroHomeo : cantorSet ≃ₜ unitZeros 1 :=
  cantorSetHomeomorphNatToBool.trans binaryZeroHomeo

theorem zero_cantor : Nonempty (cantorSet ≃ₜ unitZeros 1) := ⟨cantorZeroHomeo⟩

theorem zero_compact : IsCompact (unitZeros 1) :=
  isCompact_iff_compactSpace.mpr binaryZeroHomeo.compactSpace

end Tripod
