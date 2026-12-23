module
public import Tripod.Geometry.UnitGraph

/-! Squared chord distance on the unit circle. Distances to the six
vertices give the six folds. The vertices themselves admit an intrinsic
characterization in terms of points at chord distance two. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point

def chordSq (x y : UnitCircle) : ℝ :=
  d x.val.1 y.val.1 ^ 2 + d x.val.2 y.val.2 ^ 2

def vertex : Bool → Sign → UnitCircle
  | false, i => ⟨X i, by norm_num [sphere,X,U,radius]⟩
  | true, j => ⟨Y j, by norm_num [sphere,Y,U,radius]⟩

theorem circle_radii (x : UnitCircle) : radius x.val.1 ^ 2 + radius x.val.2 ^ 2 = 1 :=
  x.property

theorem chord_symm (x y : UnitCircle) : chordSq x y = chordSq y x := by
  unfold chordSq
  rw [d_symm x.val.1,d_symm x.val.2]

theorem unit_fold_distance (i : Sign) (x : Point) :
    d (U i) x ^ 2 = 1 + radius x ^ 2 - 2 * fold i x := by
  cases x with
  | O => simp [d,U,radius,fold]
  | ray j a ha =>
    by_cases he : i = j <;> simp [d,U,radius,fold,he,sq_abs] <;> ring

theorem vertex_chord (b : Bool) (i : Sign) (x : UnitCircle) :
    chordSq (vertex b i) x = 2 - 2 * fold i (if b then x.val.2 else x.val.1) := by
  cases b
  · change d (U i) x.val.1 ^ 2 + radius x.val.2 ^ 2 = 2 - 2 * fold i x.val.1
    rw [unit_fold_distance]
    linarith [circle_radii x]
  · change radius x.val.1 ^ 2 + d (U i) x.val.2 ^ 2 = 2 - 2 * fold i x.val.2
    rw [unit_fold_distance]
    linarith [circle_radii x]

theorem vertex_distance (a b : Bool) (i j : Sign) :
    chordSq (vertex a i) (vertex b j) = if a = b then (if i = j then 0 else 4) else 2 := by
  rw [vertex_chord]
  cases a <;> cases b <;> by_cases e : i = j <;>
    norm_num [vertex,X,Y,U,fold,e]

theorem vertex_injective {a b : Bool} {i j : Sign} (h : vertex a i = vertex b j) :
    a = b ∧ i = j := by
  have e := vertex_distance a b i j
  rw [h,vertex_distance] at e
  split_ifs at e <;> simp_all

theorem folds_determine {x y : Point} (h : ∀ i, fold i x = fold i y) : x = y := by
  obtain ⟨i,e⟩ := fold_exact x y
  rw [h i,sub_self,abs_zero] at e
  exact (d_zero x y).mp e.symm

theorem vertex_distances_determine {x y : UnitCircle}
    (h : ∀ b i, chordSq (vertex b i) x = chordSq (vertex b i) y) : x = y := by
  apply Subtype.ext
  apply Prod.ext
  · apply folds_determine
    intro i
    have e := h false i
    simp only [vertex_chord,Bool.false_eq_true,ite_false] at e
    linarith
  · apply folds_determine
    intro i
    have e := h true i
    simp only [vertex_chord,ite_true] at e
    linarith

theorem vertex_antipode (b : Bool) (i : Sign) {x : UnitCircle}
    (h : chordSq (vertex b i) x = 4) : ∃ j, x = vertex b j := by
  rw [vertex_chord] at h
  have e : fold i (if b then x.val.2 else x.val.1) = -1 := by linarith
  have hr := fold_abs i (if b then x.val.2 else x.val.1)
  rw [e,abs_neg,abs_one] at hr
  have he := circle_radii x
  cases b
  · change 1 = radius x.val.1 at hr
    obtain ⟨j,hj⟩ := (unit_points _).mp hr.symm
    have hz : x.val.2 = O := (rad_zero _).mp (by nlinarith)
    exact ⟨j,Subtype.ext (Prod.ext hj hz)⟩
  · change 1 = radius x.val.2 at hr
    obtain ⟨j,hj⟩ := (unit_points _).mp hr.symm
    have hz : x.val.1 = O := (rad_zero _).mp (by nlinarith)
    exact ⟨j,Subtype.ext (Prod.ext hz hj)⟩

def IsVertex (z : UnitCircle) := ∃ b i, z = vertex b i

def AntipodeCondition (z : UnitCircle) : Prop :=
  ∀ x y, chordSq z x = 4 → chordSq z y = 4 → chordSq x y = 0 ∨ chordSq x y = 4

theorem vertex_condition (b : Bool) (i : Sign) : AntipodeCondition (vertex b i) := by
  intro x y hx hy
  obtain ⟨j,rfl⟩ := vertex_antipode b i hx
  obtain ⟨k,rfl⟩ := vertex_antipode b i hy
  rw [vertex_distance,ite_eq_left rfl]
  split <;> simp

theorem interior_fails_condition {i j : Sign} {r s : ℝ} {hr : 0 < r} {hs : 0 < s}
    {h : sphere (ray i r hr, ray j s hs)} :
    ¬ AntipodeCondition ⟨(ray i r hr, ray j s hs),h⟩ := by
  have e : r^2 + s^2 = 1 := h
  let u : UnitCircle := ⟨(ray (i+1) r hr, ray (j+1) s hs),e⟩
  let v : UnitCircle := ⟨(ray (i+2) r hr, ray (j+1) s hs),e⟩
  have hn : ∀ a : Sign, a ≠ a+1 ∧ a ≠ a+2 ∧ a+1 ≠ a+2 := by decide
  intro hp
  have hu := hp u v
  simp only [u,v,chordSq,d,ite_eq_right (hn i).1,ite_eq_right (hn j).1,
    ite_eq_right (hn i).2.1,ite_eq_right (hn i).2.2,ite_true,sub_self,abs_zero] at hu
  rcases hu (by nlinarith) (by nlinarith) with h|h <;> nlinarith [sq_pos_of_pos hr,sq_pos_of_pos hs]

theorem vertex_iff_antipodes (z : UnitCircle) : IsVertex z ↔ AntipodeCondition z := by
  constructor
  · rintro ⟨b,i,rfl⟩; exact vertex_condition b i
  obtain ⟨⟨x,y⟩,h⟩ := z
  cases x with
  | O =>
    have e : radius y = 1 := by
      change 0^2 + radius y ^ 2 = 1 at h
      nlinarith [radius_nonneg y]
    obtain ⟨j,rfl⟩ := (unit_points _).mp e
    exact fun _ => ⟨true,j,rfl⟩
  | ray i r hr =>
    cases y with
    | O =>
      have e : radius (ray i r hr) = 1 := by
        change r^2 + 0^2 = 1 at h
        change r = 1
        nlinarith
      obtain ⟨j,hj⟩ := (unit_points _).mp e
      exact fun _ => ⟨false,j,Subtype.ext (Prod.ext hj rfl)⟩
    | ray j s hs => exact fun hc => (interior_fails_condition hc).elim

end Tripod
