module
public import Tripod.Algebra.MapRadii

/-! The real determinant of the matrix of radii is multiplicative for
additive maps. On finite square products it detects precisely the failure
of bijectivity, equivalently a nonzero vector sent to the origin. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point
open scoped Classical

variable {I : Type} {F : Vec I → Vec I}

/-- For a square additive map, distinct used columns must use distinct rows. -/
theorem active_permutation [Finite I] (hf : AdditiveMap F)
    (h : ∀ j, j ∈ usedInputs F) :
    ∃ p : Equiv.Perm I, ∀ j, columns F (p j) j ≠ O := by
  have he (j : I) : ∃ i, columns F i j ≠ O := h j
  choose p hp using he
  have hinj : Function.Injective p := by
    intro j k e
    exact additive_columns hf (p j) j k (hp j) (by rw [e]; exact hp k)
  exact ⟨Equiv.ofBijective p hinj.bijective_of_finite,hp⟩

theorem additive_surjective_of_full [Finite I] (hf : AdditiveMap F)
    (h : ∀ j, j ∈ usedInputs F) : Function.Surjective F := by
  obtain ⟨p,hp⟩ := active_permutation hf h
  intro y
  have he (j : I) : ∃ a, F (axisVector j a) (p j) = y (p j) :=
    additive_surjective (axis_additive (additive_components.mp hf (p j)) j) (hp j) _
  choose x hx using he
  refine ⟨x,?_⟩
  funext i
  obtain ⟨j,rfl⟩ := p.surjective i
  exact (row_factors (additive_components.mp hf (p j)) (hp j) x).trans (hx j)

variable [Fintype I] [DecidableEq I]

def mapDet (F : Vec I → Vec I) : ℝ := (mapRadii F).det

omit [Fintype I] in
theorem mapRadii_id : mapRadii (id : Vec I → Vec I) = 1 := by
  ext i j
  by_cases e : j = i
  · subst j; simp [mapRadii_apply,columns,axisVector,unit,radius]
  · simp [mapRadii_apply,columns,axisVector,radius,e,Ne.symm e]

theorem mapDet_id : mapDet (id : Vec I → Vec I) = 1 := by
  rw [mapDet,mapRadii_id,Matrix.det_one]

theorem mapDet_comp (hf : AdditiveMap F) (G : Vec I → Vec I) :
    mapDet (F ∘ G) = mapDet F * mapDet G := by
  simp only [mapDet, mapRadii_comp hf, Matrix.det_mul]

theorem mapDet_ne_of_surjective (hf : AdditiveMap F) (hs : Function.Surjective F) :
    mapDet F ≠ 0 := by
  have e : F ∘ Function.surjInv hs = id := funext (Function.rightInverse_surjInv hs)
  intro h
  have he := mapDet_comp hf (Function.surjInv hs)
  rw [e,mapDet_id,h,zero_mul] at he
  exact one_ne_zero he

theorem full_of_mapDet_ne (h : mapDet F ≠ 0) : ∀ j, j ∈ usedInputs F := by
  intro j
  by_contra hne
  apply h
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  have e : columns F i j = O := by_contra fun hi => hne ⟨i,hi⟩
  rw [mapRadii_apply,e,radius]

theorem mapDet_ne_iff (hf : AdditiveMap F) :
    mapDet F ≠ 0 ↔ Function.Bijective F := by
  constructor
  · intro h
    have hfull := full_of_mapDet_ne h
    exact ⟨(map_injective_iff hf).mpr hfull,additive_surjective_of_full hf hfull⟩
  · exact fun h => mapDet_ne_of_surjective hf h.2

theorem mapDet_injective_iff (hf : AdditiveMap F) :
    mapDet F ≠ 0 ↔ Function.Injective F := by
  rw [map_injective_iff hf]
  exact ⟨full_of_mapDet_ne, fun h => mapDet_ne_of_surjective hf (additive_surjective_of_full hf h)⟩

theorem mapDet_surjective_iff (hf : AdditiveMap F) :
    mapDet F ≠ 0 ↔ Function.Surjective F :=
  ⟨fun h => ((mapDet_ne_iff hf).mp h).2,mapDet_ne_of_surjective hf⟩

theorem mapDet_kernel_iff (hf : AdditiveMap F) :
    mapDet F = 0 ↔ ∃ x : Vec I, x ≠ (fun _ => O) ∧ F x = (fun _ => O) := by
  constructor
  · intro h
    have hne : ¬∀ j, j ∈ usedInputs F := by
      intro hfull
      exact mapDet_ne_of_surjective hf (additive_surjective_of_full hf hfull) h
    push Not at hne
    obtain ⟨j,hj⟩ := hne
    exact ⟨axisVector j unit,axis_ne_zero _,inactive_axis hj⟩
  · rintro ⟨x,hx,he⟩
    by_contra h
    exact hx (((mapDet_ne_iff hf).mp h).1 (he.trans (map_origin hf).symm))

theorem mapDet_two (A : M₂) : mapDet (mult₂ A) = detR A := by
  have e : columns (mult₂ A) = A := recover_matrix [false,true] (by decide) (by decide) A
  have h : (mapRadii (mult₂ A)).submatrix finTwoEquiv finTwoEquiv = radii₂ A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rw [Matrix.submatrix_apply,mapRadii_apply,e] <;> rfl
  rw [mapDet,← Matrix.det_submatrix_equiv_self finTwoEquiv,h,detR]

omit [Fintype I] [DecidableEq I] in
theorem additive_inverse (hf : AdditiveMap F) (hb : Function.Bijective F) :
    AdditiveMap (Equiv.ofBijective F hb).symm := by
  let e := Equiv.ofBijective F hb
  change AdditiveMap e.symm
  intro x y
  have ha : AdditiveMap e := hf
  apply e.injective
  rw [e.apply_symm_apply,ha,e.apply_symm_apply,e.apply_symm_apply]

omit [Fintype I] [DecidableEq I] in
theorem linear_inverse (hf : LinearP F) (hb : Function.Bijective F) :
    LinearP (Equiv.ofBijective F hb).symm := by
  refine ⟨additive_inverse hf.1 hb,?_⟩
  let e := Equiv.ofBijective F hb
  have ha : LinearP e := hf
  intro a x
  change e.symm (act a x) = act a (e.symm x)
  apply e.injective
  rw [e.apply_symm_apply,ha.2,e.apply_symm_apply]

omit [DecidableEq I] in
/-- Invertible linear actions permute the coordinates and independently
scale each of them by a nonzero tripod point. -/
theorem linear_permutation (hf : LinearP F) (hb : Function.Bijective F) :
    ∃ (p : Equiv.Perm I) (a : I → Point), (∀ j, a j ≠ O) ∧
      ∀ x j, F x (p j) = a j ⊗ₚ x j := by
  obtain ⟨p,hp⟩ := active_permutation hf.1 ((map_injective_iff hf.1).mp hb.1)
  refine ⟨p,fun j => columns F (p j) j,hp,?_⟩
  intro x j
  have e := row_factors (additive_components.mp hf.1 (p j)) (hp j) x
  change F x (p j) = F (axisVector j (x j)) (p j) at e
  have ev : axisVector j (x j) = act (x j) (axisVector j unit) := by
    rw [← axis_act,times_unit]
  rw [e,ev,hf.2,act]
  exact times_comm ..

theorem mapDet_product (l : List I) (hn : l.Nodup) (hall : ∀ i, i ∈ l)
    {A : Mat I I} (h : RowSparse A) (B : Mat I I) :
    mapDet (applyM l (product l A B)) = mapDet (applyM l A) * mapDet (applyM l B) := by
  rw [sparse_composition l hn hall h,mapDet_comp (sparse_additive l hn hall h)]

end Tripod
