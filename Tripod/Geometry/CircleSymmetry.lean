module
public import Tripod.Geometry.Vertices

/-! The full group of bijections preserving chord distance consists of
independent permutations of the two sets of labels and a possible
exchange of coordinates. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point Set

abbrev CircleIso := {e : Equiv.Perm UnitCircle //
  ∀ x y, chordSq (e x) (e y) = chordSq x y}

def relabelRay (p : Equiv.Perm Sign) : Point → Point
  | O => O
  | ray i r h => ray (p i) r h

theorem relabel_radius (p : Equiv.Perm Sign) (x : Point) :
    radius (relabelRay p x) = radius x := by cases x <;> rfl

theorem relabel_distance (p : Equiv.Perm Sign) (x y : Point) :
    d (relabelRay p x) (relabelRay p y) = d x y := by
  cases x <;> cases y <;> simp [relabelRay,d,radius,p.injective.eq_iff]

theorem relabel_left (p : Equiv.Perm Sign) (x : Point) :
    relabelRay p.symm (relabelRay p x) = x := by
  cases x <;> simp [relabelRay]

def relabelCircle (p q : Equiv.Perm Sign) (x : UnitCircle) : UnitCircle :=
  ⟨(relabelRay p x.val.1,relabelRay q x.val.2),by
    simpa only [sphere,relabel_radius] using circle_radii x⟩

def labelSymmetry (p q : Equiv.Perm Sign) : CircleIso :=
  ⟨⟨relabelCircle p q, relabelCircle p.symm q.symm,
    fun x => Subtype.ext (Prod.ext (relabel_left _ _) (relabel_left _ _)),
    fun x => Subtype.ext (Prod.ext (relabel_left p.symm _) (relabel_left q.symm _))⟩,by
    intro x y
    change chordSq (relabelCircle p q x) (relabelCircle p q y) = chordSq x y
    simp only [chordSq,relabelCircle,relabel_distance]⟩

def swapCircle (x : UnitCircle) : UnitCircle :=
  ⟨(x.val.2,x.val.1),by rw [sphere,add_comm]; exact circle_radii x⟩

def swapSymmetry : CircleIso :=
  ⟨⟨swapCircle,swapCircle,fun _ => rfl,fun _ => rfl⟩,fun _ _ => add_comm ..⟩

def afterSwap (e : CircleIso) : CircleIso :=
  ⟨e.val.trans swapSymmetry.val,fun x y =>
    (swapSymmetry.property (e.val x) (e.val y)).trans (e.property x y)⟩

abbrev SymmetryData := Bool × Equiv.Perm Sign × Equiv.Perm Sign

def circleSymmetry (a : SymmetryData) : CircleIso :=
  let e := labelSymmetry a.2.1 a.2.2
  if a.1 then afterSwap e else e

theorem symmetry_X (b : Bool) (p q : Equiv.Perm Sign) (i : Sign) :
    (circleSymmetry (b,p,q)).val (vertex false i) = vertex b (p i) := by cases b <;> rfl

theorem symmetry_Y (b : Bool) (p q : Equiv.Perm Sign) (i : Sign) :
    (circleSymmetry (b,p,q)).val (vertex true i) = vertex (!b) (q i) := by cases b <;> rfl

theorem circleSymmetry_injective : Function.Injective circleSymmetry := by
  rintro ⟨b,p,q⟩ ⟨c,r,s⟩ h
  have hx (i : Sign) : vertex b (p i) = vertex c (r i) := by
    rw [← symmetry_X b p q,h,symmetry_X]
  have hy (i : Sign) : vertex (!b) (q i) = vertex (!c) (s i) := by
    rw [← symmetry_Y b p q,h,symmetry_Y]
  exact Prod.ext (vertex_injective (hx 0)).1 (Prod.ext
    (Equiv.ext fun i => (vertex_injective (hx i)).2)
    (Equiv.ext fun i => (vertex_injective (hy i)).2))

theorem iso_vertex (e : CircleIso) (b : Bool) (i : Sign) :
    IsVertex (e.val (vertex b i)) := by
  apply (vertex_iff_antipodes _).mpr
  intro x y hx hy
  obtain ⟨u,rfl⟩ := e.val.surjective x
  obtain ⟨v,rfl⟩ := e.val.surjective y
  rw [e.property] at hx hy ⊢
  exact vertex_condition b i u v hx hy

theorem vertex_distance_two (a b : Bool) (i j : Sign) :
    chordSq (vertex a i) (vertex b j) = 2 ↔ a ≠ b := by
  rw [vertex_distance]
  split_ifs <;> simp_all

theorem image_vertex_classes (e : CircleIso) :
    ∃ b, (∀ i, ∃ j, e.val (vertex false i) = vertex b j) ∧
         (∀ i, ∃ j, e.val (vertex true i) = vertex (!b) j) := by
  obtain ⟨b,k,hk⟩ := iso_vertex e false 0
  refine ⟨b,?_,?_⟩
  · intro i
    obtain ⟨a,j,hj⟩ := iso_vertex e false i
    have he := e.property (vertex false i) (vertex false 0)
    rw [hj,hk] at he
    have hab : a = b := by
      by_contra hne
      have h := (vertex_distance_two a b j k).mpr hne
      rw [he,vertex_distance_two] at h
      exact h rfl
    exact ⟨j,hab ▸ hj⟩
  · intro i
    obtain ⟨a,j,hj⟩ := iso_vertex e true i
    have he := e.property (vertex true i) (vertex false 0)
    rw [hj,hk] at he
    have hne := (vertex_distance_two a b j k).mp
      (he.trans ((vertex_distance_two true false i 0).mpr (by decide)))
    have hab : a = (!b) := by cases a <;> cases b <;> simp_all
    exact ⟨j,hab ▸ hj⟩

theorem iso_ext {e g : CircleIso} (h : ∀ b i, e.val (vertex b i) = g.val (vertex b i)) :
    e = g := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply g.val.symm.injective
  rw [Equiv.symm_apply_apply]
  apply vertex_distances_determine
  intro b i
  rw [← g.property (vertex b i),Equiv.apply_symm_apply,← h,e.property]

theorem circleSymmetry_surjective : Function.Surjective circleSymmetry := by
  intro e
  obtain ⟨b,hx,hy⟩ := image_vertex_classes e
  choose p hp using hx
  choose q hq using hy
  have hip : Function.Injective p := by
    intro i j he
    exact (vertex_injective (e.val.injective (show e.val (vertex false i) =
      e.val (vertex false j) by rw [hp,hp,he]))).2
  have hiq : Function.Injective q := by
    intro i j he
    exact (vertex_injective (e.val.injective (show e.val (vertex true i) =
      e.val (vertex true j) by rw [hq,hq,he]))).2
  refine ⟨(b,Equiv.ofBijective p hip.bijective_of_finite,Equiv.ofBijective q hiq.bijective_of_finite),?_⟩
  apply iso_ext
  intro a i
  cases a
  · rw [symmetry_X]; exact (hp i).symm
  · rw [symmetry_Y]; exact (hq i).symm

def circleIsoEquiv : SymmetryData ≃ CircleIso :=
  Equiv.ofBijective circleSymmetry ⟨circleSymmetry_injective,circleSymmetry_surjective⟩

theorem circle_symmetry_count : Nat.card CircleIso = 72 := by
  rw [← Nat.card_congr circleIsoEquiv,SymmetryData,Nat.card_prod,Nat.card_prod,Nat.card_perm,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_bool,sign_count]
  decide

/-- Every pointwise continuous family of chord isometries on a connected
parameter space is constant. In particular there is no rotation flow. -/
theorem circle_isometric_family {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
    (e : A → CircleIso) (hc : ∀ x, Continuous fun a => (e a).val x) (s t : A) :
    e s = e t := by
  let _ : Finite CircleIso := Finite.of_equiv SymmetryData circleIsoEquiv
  apply Subtype.ext
  apply Equiv.ext
  intro x
  let g : CircleIso → UnitCircle := fun v => v.val x
  let _ : Finite (range g) := (finite_range g).to_subtype
  let f : A → range g := fun a => ⟨(e a).val x, e a,rfl⟩
  have h : Continuous f := (hc x).subtype_mk _
  have he : f s = f t := (isPreconnected_range h).subsingleton (mem_range_self s) (mem_range_self t)
  exact congrArg Subtype.val he

end Tripod
