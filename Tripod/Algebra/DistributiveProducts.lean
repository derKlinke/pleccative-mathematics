module
public import Tripod.Analysis.Additive

/-! A fixed identity and the two distributive laws force cyclic
multiplication. More generally any separately additive operation is a
scalar multiple of the product with optional conjugation in each input. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point

/-- Additivity in each argument, without a unit or associativity requirement. -/
def BiadditiveP (B : Point → Point → Point) : Prop :=
  (∀ x, AdditiveP (B x)) ∧ ∀ y, AdditiveP (fun x => B x y)

def HasUnitP (B : Point → Point → Point) : Prop :=
  (∀ x, B unit x = x) ∧ ∀ x, B x unit = x

theorem times_biadditive : BiadditiveP times :=
  ⟨distribute,fun z x y => distribute_right x y z⟩

theorem times_unital : HasUnitP times := ⟨unit_times,times_unit⟩

theorem square_reflection (x : Point)
    (h : x ⊗ₚ x = starP x ⊗ₚ x ∨ x ⊗ₚ x = starP x ⊗ₚ starP x) :
    starP x = x := by
  cases x with
  | O => rfl
  | ray i r hr =>
    have e : ∀ k : Sign, k+k = -k+k ∨ k+k = -k + -k → -k = k := by decide
    simp only [starP,times,ray.injEq,and_true] at h ⊢
    exact e i h

variable {B : Point → Point → Point}

/-- The two distributive laws and identity alone determine the operation. -/
theorem product_unique (h : BiadditiveP B) (hu : HasUnitP B) : B = times := by
  have hr (x y : Point) : B x y = y ⊗ₚ x ∨ B x y = y ⊗ₚ starP x := by
    rcases (additive_classification _).mp (h.2 y) with e|e
    · exact Or.inl (by simpa only [hu.1] using e x)
    · exact Or.inr (by simpa only [hu.1] using e x)
  funext x y
  by_cases hx : starP x = x
  · rw [times_comm]
    exact (hr x y).elim id fun e => by rwa [hx] at e
  rcases (additive_classification _).mp (h.1 x) with e|e
  · simpa only [hu.2] using e y
  · have he := hr x (starP x)
    rw [e,hu.2,star_twice] at he
    exact (hx (square_reflection x he)).elim

theorem product_axioms (B : Point → Point → Point) :
    (BiadditiveP B ∧ HasUnitP B) ↔ B = times :=
  ⟨fun h => product_unique h.1 h.2,by rintro rfl; exact ⟨times_biadditive,times_unital⟩⟩

def twist (b : Bool) (x : Point) := if b then starP x else x

theorem twist_unit (b : Bool) : twist b unit = unit := by
  cases b <;> simp [twist,unit,starP]

theorem twist_twice (b : Bool) (x : Point) : twist b (twist b x) = x := by
  cases b <;> simp [twist,star_twice]

theorem twist_additive (b : Bool) : AdditiveP (twist b) := by
  cases b
  · exact fun _ _ => rfl
  · exact star_sum

theorem additive_twist {f : Point → Point} (hf : AdditiveP f) :
    ∃ b : Bool, ∀ x, f x = f unit ⊗ₚ twist b x := by
  rcases (additive_classification _).mp hf with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem biadditive_zero (h : BiadditiveP B) (hz : B unit unit = O) (x y : Point) :
    B x y = O :=
  additive_trivial (h.1 x) (additive_trivial (h.2 unit) hz x) y

theorem biadditive_normalization (h : BiadditiveP B) (p : Point) (a b : Bool) :
    BiadditiveP (fun x y => p ⊗ₚ B (twist a x) (twist b y)) := by
  constructor
  · intro x u v
    dsimp only
    rw [twist_additive b,h.1,distribute]
  · intro y u v
    have e := h.2 (twist b y) (twist a u) (twist a v)
    dsimp only at e ⊢
    rw [twist_additive a,e,distribute]

theorem biadditive_classification (B : Point → Point → Point) :
    BiadditiveP B ↔ ∃ a b : Bool, ∀ x y, B x y =
      B unit unit ⊗ₚ (twist a x ⊗ₚ twist b y) := by
  constructor
  · intro h
    by_cases hz : B unit unit = O
    · exact ⟨false,false,fun x y => by rw [hz,O_times,biadditive_zero h hz]⟩
    obtain ⟨a,ha⟩ := additive_twist (h.2 unit)
    obtain ⟨b,hb⟩ := additive_twist (h.1 unit)
    let C := fun x y => recip _ hz ⊗ₚ B (twist a x) (twist b y)
    have hu : HasUnitP C := by
      constructor
      · intro y
        unfold C
        rw [twist_unit,hb (twist b y),twist_twice,← times_assoc,recip_left hz,unit_times]
      · intro x
        unfold C
        rw [twist_unit,ha (twist a x),twist_twice,← times_assoc,recip_left hz,unit_times]
    have he : C = times := product_unique (biadditive_normalization h _ a b) hu
    refine ⟨a,b,?_⟩
    intro x y
    have e := congrFun (congrFun he (twist a x)) (twist b y)
    unfold C at e
    rw [twist_twice,twist_twice] at e
    rw [← e,← times_assoc,recip_right hz,unit_times]
  · rintro ⟨a,b,e⟩
    have he : B = fun x y => B unit unit ⊗ₚ (twist a x ⊗ₚ twist b y) :=
      funext fun x => funext fun y => e x y
    exact he.symm ▸ biadditive_normalization times_biadditive (B unit unit) a b

/-- A candidate addition agrees with the ordinary oriented line law on
every pair of distinct rays, including closure in that pair. -/
def PairwiseAddition (A : Point → Point → Point) : Prop :=
  ∀ i j : Sign, i ≠ j → ∀ x y, onPair i j x → onPair i j y →
    onPair i j (A x y) ∧ fold i (A x y) = fold i x + fold i y

theorem covered_by_pair (x y : Point) :
    ∃ i j : Sign, i ≠ j ∧ onPair i j x ∧ onPair i j y := by
  have hm (i j : Sign) (z : Point) (h : label z = i ∨ label z = j) :
      onPair i j z := by cases z <;> simp_all [label,onPair]
  by_cases h : label x = label y
  · have hn : ∀ i : Sign, i ≠ i + 1 := by decide
    exact ⟨label x, label x + 1, hn _,hm _ _ x (Or.inl rfl), hm _ _ y (Or.inl h.symm)⟩
  · exact ⟨label x,label y,h,hm _ _ x (Or.inl rfl),hm _ _ y (Or.inr rfl)⟩

theorem addition_axiom (A : Point → Point → Point) : PairwiseAddition A ↔ A = plus := by
  constructor
  · intro h
    funext x y
    obtain ⟨i,j,hne,hx,hy⟩ := covered_by_pair x y
    obtain ⟨hc,he⟩ := h i j hne x y hx hy
    exact fold_faithful hc (pair_closed hx hy) (he.trans (fold_linear hx hy).symm)
  · rintro rfl _ _ _ _ _ hx hy
    exact ⟨pair_closed hx hy,fold_linear hx hy⟩

/-- An intrinsic specification of the two operations on the fixed tripod. -/
def ScalarAxioms (A B : Point → Point → Point) : Prop :=
  PairwiseAddition A ∧ HasUnitP B ∧
    (∀ x y z, B x (A y z) = A (B x y) (B x z)) ∧
    (∀ x y z, B (A x y) z = A (B x z) (B y z))

theorem scalar_characterization (A B : Point → Point → Point) :
    ScalarAxioms A B ↔ A = plus ∧ B = times := by
  constructor
  · rintro ⟨ha,hu,hl,hr⟩
    obtain rfl := (addition_axiom A).mp ha
    exact ⟨rfl,product_unique ⟨hl,fun z x y => hr x y z⟩ hu⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨(addition_axiom plus).mpr rfl,times_unital,distribute,distribute_right⟩

end Tripod
