module
public import Tripod.Geometry.Circle

/-! Realize the product unit circle as a quotient of nine closed intervals,
identifying exactly the three starts at each X and the three ends at each Y.
All topology here is the product topology on two metric tripods. -/
@[expose] public section
noncomputable section
namespace Tripod
open Set Topology

abbrev UnitCircle := {z : Plane // sphere z}
abbrev ArcSpace := Σ _ : Sign × Sign, Icc (0 : ℝ) Q

/-- The defining identifications of the complete bipartite graph K₃,₃. -/
def edgeRel (u v : ArcSpace) : Prop :=
  u.2.val = v.2.val ∧ (u.2.val = Q ∨ u.1.1 = v.1.1) ∧
    (u.2.val = 0 ∨ u.1.2 = v.1.2)

def arcMap (u : ArcSpace) : UnitCircle :=
  ⟨arc u.1.1 u.1.2 u.2.val, arc_unit _ _ u.2.property⟩

theorem arcMap_continuous : Continuous arcMap := by
  apply continuous_sigma_iff.mpr
  intro p
  exact ((arc_cont p.1 p.2).comp continuous_subtypeVal).subtype_mk _

theorem arcMap_surjective : Function.Surjective arcMap := by
  rintro ⟨z,hz⟩
  obtain ⟨i,j,t,ht,he⟩ := (covers z).mp hz
  exact ⟨⟨(i,j),⟨t,ht⟩⟩,Subtype.ext he⟩

theorem arcMap_fibre (u v : ArcSpace) : arcMap u = arcMap v ↔ edgeRel u v := by
  obtain ⟨⟨i,j⟩,⟨t,ht⟩⟩ := u
  obtain ⟨⟨k,l⟩,⟨s,hs⟩⟩ := v
  rw [Subtype.ext_iff]
  change arc i j t = arc k l s ↔ t = s ∧ (t = Q ∨ i = k) ∧ (t = 0 ∨ j = l)
  by_cases e : t = s
  · subst s
    rcases ht.1.eq_or_lt with h0|h0
    · subst t
      simp [arc_start,(endpoints i k).1,qpos.ne]
    rcases ht.2.eq_or_lt with hQ|hQ
    · subst t
      simp [arc_end,(endpoints j l).2.1,qpos.ne']
    · simp only [hQ.ne,h0.ne',false_or,true_and]
      exact ⟨interior_unique ⟨h0,hQ⟩,by rintro ⟨rfl,rfl⟩; rfl⟩
  · exact iff_of_false (fun h => e (angle_unique ht hs h)) (fun h => e h.1)

def edgeSetoid : Setoid ArcSpace where
  r := edgeRel
  iseqv := by
    constructor
    · exact fun u => (arcMap_fibre u u).mp rfl
    · exact fun {u v} h => (arcMap_fibre v u).mp ((arcMap_fibre u v).mpr h).symm
    · exact fun {u v w} h g => (arcMap_fibre u w).mp
        (((arcMap_fibre u v).mpr h).trans ((arcMap_fibre v w).mpr g))

abbrev UnitGraph := Quotient edgeSetoid

def realizeGraph : UnitGraph → UnitCircle :=
  Quotient.lift arcMap (fun u v => (arcMap_fibre u v).mpr)

theorem realizeGraph_bijective : Function.Bijective realizeGraph := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | h u =>
      induction b using Quotient.inductionOn with
      | h v => exact fun he => Quotient.sound ((arcMap_fibre u v).mp he)
  · intro x
    obtain ⟨u,rfl⟩ := arcMap_surjective x
    exact ⟨Quotient.mk _ u,rfl⟩

theorem realizeGraph_continuous : Continuous realizeGraph :=
  continuous_quot_lift (fun u v => (arcMap_fibre u v).mpr) arcMap_continuous

def unitGraphHomeo : UnitGraph ≃ₜ UnitCircle :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective realizeGraph realizeGraph_bijective)
    realizeGraph_continuous

theorem unitGraph_homeomorphism : Nonempty (UnitGraph ≃ₜ UnitCircle) := ⟨unitGraphHomeo⟩

theorem circle_compact : IsCompact {z : Plane | sphere z} :=
  isCompact_iff_compactSpace.mpr unitGraphHomeo.compactSpace

end Tripod
