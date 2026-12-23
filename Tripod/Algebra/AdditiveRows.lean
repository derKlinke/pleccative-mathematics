module
public import Tripod.Analysis.Additive

/-! An additive map from a finite product to the tripod uses at most one
coordinate. The restriction already holds on an arbitrary product as soon
as the map is nonzero on one coordinate axis. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point
open scoped Classical

variable {I : Type} {i j : I} {f : Vec I → Point}

def AdditiveRow (f : Vec I → Point) : Prop :=
  ∀ x y, f (sumV x y) = f x ⊕ₚ f y

def axisVector (i : I) (a : Point) : Vec I := fun j => if i = j then a else O

def clearCoord (i : I) (x : Vec I) : Vec I := fun j => if i = j then O else x j

theorem axis_decomposition (i : I) (x : Vec I) :
    sumV (axisVector i (x i)) (clearCoord i x) = x := by
  funext j
  by_cases h : i = j <;> simp [sumV,axisVector,clearCoord,h]

theorem axis_sum (i : I) (a b : Point) :
    axisVector i (a ⊕ₚ b) = sumV (axisVector i a) (axisVector i b) := by
  funext j
  by_cases h : i = j <;> simp [axisVector,sumV,h]

theorem axis_act (i : I) (a b : Point) :
    axisVector i (a ⊗ₚ b) = act a (axisVector i b) := by
  funext j
  by_cases h : i = j <;> simp [axisVector,act,h]

theorem axis_off_assoc {z : Vec I} (hz : z i = O) (a b : Point) :
    sumV (sumV (axisVector i a) (axisVector i b)) z =
      sumV (axisVector i a) (sumV (axisVector i b) z) := by
  funext j
  by_cases h : i = j
  · subst j; simp [sumV,hz]
  · simp [sumV,axisVector,h]

theorem right_nucleus {z : Point} :
    (∀ x y, (x ⊕ₚ y) ⊕ₚ z = x ⊕ₚ (y ⊕ₚ z)) ↔ z = O := by
  constructor
  · intro h
    cases z with
    | O => rfl
    | ray s a ha =>
      have ne : ∀ i : Sign, i+1 ≠ i+2 ∧ i+2 ≠ i ∧ i+1 ≠ i := by decide
      exact (fails_assoc ha (ne s).1 (ne s).2.1 (ne s).2.2 (h _ _)).elim
  · rintro rfl x y; simp

theorem axis_additive (hf : AdditiveRow f) (i : I) :
    AdditiveP (f ∘ axisVector i) := by
  intro a b
  simp only [Function.comp_apply,axis_sum,hf _ _]

theorem vanishes_off_axis (hf : AdditiveRow f) (hi : f (axisVector i unit) ≠ O)
    {z : Vec I} (hz : z i = O) : f z = O := by
  apply right_nucleus.mp
  have hs := additive_surjective (axis_additive hf i) hi
  intro x y
  obtain ⟨a,rfl⟩ := hs x
  obtain ⟨b,rfl⟩ := hs y
  simpa only [Function.comp_apply,hf _ _] using congrArg f (axis_off_assoc hz a b)

theorem row_factors (hf : AdditiveRow f) (hi : f (axisVector i unit) ≠ O) (x : Vec I) :
    f x = f (axisVector i (x i)) := by
  have h := congrArg f (axis_decomposition i x)
  rw [hf,vanishes_off_axis hf hi (show clearCoord i x i = O by simp [clearCoord]),plus_O] at h
  exact h.symm

theorem unique_active_axis (hf : AdditiveRow f)
    (hi : f (axisVector i unit) ≠ O) (hj : f (axisVector j unit) ≠ O) : i = j := by
  by_contra h
  exact hj (vanishes_off_axis hf hi (by simp [axisVector,Ne.symm h]))

theorem row_origin (hf : AdditiveRow f) : f (fun _ => O) = O := by
  have h := hf (fun _ => O) (fun _ => O)
  rw [vector_zero] at h
  have e := radius_double (f (fun _ => O))
  rw [← h] at e
  exact (rad_zero _).mp (by linarith)

theorem row_zero_finite_support (hf : AdditiveRow f) (h : ∀ i, f (axisVector i unit) = O)
    (s : Finset I) (x : Vec I) (hx : ∀ j, j ∉ s → x j = O) : f x = O := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have he : x = (fun _ => O) := funext fun i => hx i (by simp)
    rw [he,row_origin hf]
  | @insert i s _ ih =>
    have ha : f (axisVector i (x i)) = O := additive_trivial (axis_additive hf i) (h i) _
    have hz : f (clearCoord i x) = O := by
      apply ih
      intro j hj
      by_cases he : i = j
      · simp [clearCoord,he]
      · simp [clearCoord,he,hx j (by simp [Ne.symm he,hj])]
    conv_lhs => rw [← axis_decomposition i x, hf, ha, hz, O_plus]

theorem row_zero [Finite I] (hf : AdditiveRow f) (h : ∀ i, f (axisVector i unit) = O)
    (x : Vec I) : f x = O := by
  let _ := Fintype.ofFinite I
  exact row_zero_finite_support hf h Finset.univ x (by simp)

theorem additive_row_classification [Finite I] (f : Vec I → Point) :
    AdditiveRow f ↔ (∀ x, f x = O) ∨ ∃ i p, p ≠ O ∧
      ((∀ x, f x = p ⊗ₚ x i) ∨ (∀ x, f x = p ⊗ₚ starP (x i))) := by
  constructor
  · intro hf
    by_cases h : ∀ i, f (axisVector i unit) = O
    · exact Or.inl (row_zero hf h)
    push Not at h
    obtain ⟨i,hi⟩ := h
    refine Or.inr ⟨i,f (axisVector i unit),hi,?_⟩
    rcases (additive_classification _).mp (axis_additive hf i) with e|e
    · exact Or.inl fun x => (row_factors hf hi x).trans (e _)
    · exact Or.inr fun x => (row_factors hf hi x).trans (e _)
  · rintro (h|⟨i,p,_,h|h⟩) x y
    · rw [h,h x,h y,O_plus]
    · rw [h,h x,h y]; exact distribute ..
    · rw [h,h x,h y,show sumV x y i = x i ⊕ₚ y i from rfl,star_sum,distribute]

end Tripod
