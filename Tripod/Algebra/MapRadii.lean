module
public import Tripod.Algebra.LinearMaps
public import Tripod.Geometry.Euclidean

/-! A real matrix of radii attached to an additive map.
The active columns record the fibres. Radii compose even for coordinate
maps involving conjugation, which need not be homogeneous. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point
open scoped Classical

variable {I J K : Type} {F : Vec J → Vec I}

def mapRadii (F : Vec J → Vec I) : Matrix I J ℝ :=
  Matrix.of fun i j => radius (columns F i j)

def usedInputs (F : Vec J → Vec I) : Set J := {j | ∃ i, columns F i j ≠ O}

theorem mapRadii_apply (F : Vec J → Vec I) (i : I) (j : J) :
    mapRadii F i j = radius (columns F i j) := rfl

theorem row_distance (hf : AdditiveMap F) {i : I} {j : J}
    (h : columns F i j ≠ O) (x y : Vec J) :
    d (F x i) (F y i) = mapRadii F i j * d (x j) (y j) := by
  have hi := additive_components.mp hf i
  rw [show F x i = F (axisVector j (x j)) i from row_factors hi h x,
    show F y i = F (axisVector j (y j)) i from row_factors hi h y]
  exact additive_similarity (axis_additive hi j) _ _

theorem map_origin (hf : AdditiveMap F) : F (fun _ => O) = fun _ => O :=
  funext fun i => row_origin (additive_components.mp hf i)

theorem map_fibres [Finite J] (hf : AdditiveMap F) (x y : Vec J) :
    F x = F y ↔ ∀ j ∈ usedInputs F, x j = y j := by
  constructor
  · rintro he j ⟨i,hij⟩
    have h := row_distance hf hij x y
    rw [he,(d_zero _ _).mpr rfl,mapRadii_apply] at h
    exact (d_zero _ _).mp ((mul_eq_zero.mp h.symm).resolve_left (rad_pos hij).ne')
  · intro h
    funext i
    have hi := additive_components.mp hf i
    by_cases hz : ∀ j, columns F i j = O
    · exact (row_zero hi hz x).trans (row_zero hi hz y).symm
    push Not at hz
    obtain ⟨j,hj⟩ := hz
    have he : x j = y j := h j ⟨i,hj⟩
    exact (row_factors hi hj x).trans (by rw [he]; exact (row_factors hi hj y).symm)

theorem additive_kernel [Finite J] (hf : AdditiveMap F) (x : Vec J) :
    F x = (fun _ => O) ↔ ∀ j ∈ usedInputs F, x j = O := by
  simpa only [map_origin hf] using map_fibres hf x (fun _ => O)

theorem inactive_axis {j : J} (h : j ∉ usedInputs F) :
    F (axisVector j unit) = (fun _ => O) := by
  funext i
  exact by_contra fun hi => h ⟨i,hi⟩

theorem axis_ne_zero (j : J) : axisVector j unit ≠ fun _ => O := by
  intro h
  have e := congrFun h j
  simp [axisVector,unit] at e

theorem map_injective_iff [Finite J] (hf : AdditiveMap F) :
    Function.Injective F ↔ ∀ j, j ∈ usedInputs F := by
  constructor
  · intro hinj j
    by_contra h
    exact axis_ne_zero j (hinj ((inactive_axis h).trans (map_origin hf).symm))
  · intro h x y he
    exact funext fun j => (map_fibres hf x y).mp he j (h j)

theorem sum_mapRadii [Fintype J] (hf : AdditiveMap F) (x : Vec J) (i : I) :
    radius (F x i) = ∑ j, mapRadii F i j * radius (x j) := by
  have hi := additive_components.mp hf i
  by_cases hz : ∀ j, columns F i j = O
  · have h : F x i = O := row_zero hi hz x
    simp [h,mapRadii_apply,hz,radius]
  push Not at hz
  obtain ⟨j,hj⟩ := hz
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [show F x i = F (axisVector j (x j)) i from row_factors hi hj x]
    exact additive_radius (axis_additive hi j) (x j)
  · intro k _ he
    have e : columns F i k = O := by_contra fun hk => he (additive_columns hf i k j hk hj)
    rw [mapRadii_apply,e,radius,zero_mul]

theorem mapRadii_comp [Fintype J] (hf : AdditiveMap F) (G : Vec K → Vec J) :
    mapRadii (F ∘ G) = mapRadii F * mapRadii G := by
  ext i j
  rw [Matrix.mul_apply]
  exact sum_mapRadii hf (G (axisVector j unit)) i

theorem squared_distance_row [Fintype J] (hf : AdditiveMap F) (x y : Vec J) (i : I) :
    d (F x i) (F y i) ^ 2 = ∑ j, (mapRadii F i j) ^ 2 * d (x j) (y j) ^ 2 := by
  have hi := additive_components.mp hf i
  by_cases hz : ∀ j, columns F i j = O
  · have h (v : Vec J) : F v i = O := row_zero hi hz v
    simp [h,mapRadii_apply,hz,d,radius]
  push Not at hz
  obtain ⟨j,hj⟩ := hz
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [row_distance hf hj,mul_pow]
  · intro k _ he
    have e : columns F i k = O := by_contra fun hk => he (additive_columns hf i k j hk hj)
    simp [mapRadii_apply,e,radius]

theorem additive_distance [Fintype I] [Fintype J] (hf : AdditiveMap F) (x y : Vec J) :
    D (F x) (F y) ^ 2 =
      ∑ j, (∑ i, mapRadii F i j ^ 2) * d (x j) (y j) ^ 2 := by
  rw [D_sq]
  simp_rw [squared_distance_row hf, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The image of a unit coordinate vector reads off one column norm. -/
theorem column_length [Fintype I] (F : Vec J → Vec I) (j : J) :
    D (F (axisVector j unit)) (fun _ => O) ^ 2 = ∑ i, mapRadii F i j ^ 2 := by
  rw [D_sq]
  apply Finset.sum_congr rfl
  intro i _
  rw [mapRadii_apply,columns,radius_dist]
  rfl

theorem axis_length [Fintype J] (j : J) :
    D (axisVector j unit) (fun _ => O) ^ 2 = 1 := by
  rw [D_sq,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [axisVector,unit,d,radius]
  · intro k _ he
    simp [axisVector,Ne.symm he,d,radius]

theorem additive_isometry_iff [Fintype I] [Fintype J] (hf : AdditiveMap F) :
    (∀ x y, D (F x) (F y) = D x y) ↔ ∀ j, ∑ i, mapRadii F i j ^ 2 = 1 := by
  constructor
  · intro h j
    have e := h (axisVector j unit) (fun _ => O)
    rw [map_origin hf] at e
    rw [← column_length,e,axis_length]
  · intro h x y
    have e := additive_distance hf x y
    simp only [h,one_mul] at e
    rw [← D_sq] at e
    nlinarith [D_nonneg (F x) (F y),D_nonneg x y]

end Tripod
