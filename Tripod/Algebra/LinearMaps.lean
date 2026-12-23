module
public import Tripod.Algebra.AdditiveRows
public import Tripod.Algebra.Eigenvalues

/-! The matrix actions preserving coordinatewise addition are exactly the
matrices with at most one nonzero entry per row. They represent all maps
preserving both addition and the scalar action. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point
open scoped Classical

variable {I J K : Type} {A : Mat I J} {F : Vec J → Vec I}

def AdditiveMap (F : Vec J → Vec I) : Prop :=
  ∀ x y, F (sumV x y) = sumV (F x) (F y)

def LinearP (F : Vec J → Vec I) : Prop :=
  AdditiveMap F ∧ ∀ a x, F (act a x) = act a (F x)

def RowSparse (A : Mat I J) : Prop :=
  ∀ i j k, A i j ≠ O → A i k ≠ O → j = k

def columns (F : Vec J → Vec I) : Mat I J := fun i j => F (axisVector j unit) i

theorem additive_components :
    AdditiveMap F ↔ ∀ i, AdditiveRow (fun x => F x i) := by
  constructor
  · intro hf i x y; exact congrFun (hf x y) i
  · intro h x y; exact funext fun i => h i x y

theorem additive_columns (hf : AdditiveMap F) : RowSparse (columns F) := by
  intro i j k hj hk
  exact unique_active_axis (i := j) (j := k) (additive_components.mp hf i) hj hk

theorem reduce_zeros (l : List J) : reduce (fun _ => O) l = O := by
  induction l <;> simp_all [reduce]

variable (l : List J) (hn : l.Nodup) (hall : ∀ j, j ∈ l)

include hn hall in
theorem applyM_axis (A : Mat I J) (i : I) (j : J) (a : Point) :
    applyM l A (axisVector j a) i = A i j ⊗ₚ a := by
  have e : (fun k => A i k ⊗ₚ axisVector j a k) =
      (fun k => (if j = k then a else O) ⊗ₚ A i k) := by
    funext k; exact times_comm ..
  rw [applyM,e,reduce_one l hn,ite_eq_left (hall j),times_comm]

include hn hall in
theorem recover_matrix (A : Mat I J) : columns (applyM l A) = A := by
  funext i j
  rw [columns,applyM_axis l hn hall,times_unit]

include hn hall in
theorem matrix_action_injective :
    Function.Injective (fun A : Mat I J => applyM l A) := by
  intro A B h
  change applyM l A = applyM l B at h
  rw [← recover_matrix l hn hall A,← recover_matrix l hn hall B,h]

theorem zero_row_action (A : Mat I J) (i : I) (hz : ∀ j, A i j = O) (x : Vec J) :
    applyM l A x i = O := by
  simp only [applyM,hz,O_times,reduce_zeros]

include hn hall in
theorem sparse_action (h : RowSparse A) {i : I} {j : J} (hij : A i j ≠ O) (x : Vec J) :
    applyM l A x i = A i j ⊗ₚ x j := by
  have e : A i = fun k => if j = k then A i j else O := by
    funext k
    by_cases he : j = k
    · subst k; simp
    · rw [ite_eq_right he]
      exact by_contra fun hk => he (h i j k hij hk)
  rw [applyM,e,reduce_one l hn,ite_eq_left (hall j)]
  simp

include hn hall in
theorem sparse_additive (h : RowSparse A) : AdditiveMap (applyM l A) := by
  intro x y
  funext i
  change applyM l A (sumV x y) i = applyM l A x i ⊕ₚ applyM l A y i
  by_cases hz : ∀ j, A i j = O
  · rw [zero_row_action l A i hz,zero_row_action l A i hz,zero_row_action l A i hz,O_plus]
  push Not at hz
  obtain ⟨j,hj⟩ := hz
  rw [sparse_action l hn hall h hj,sparse_action l hn hall h hj,sparse_action l hn hall h hj]
  exact distribute ..

include hn hall in
theorem matrix_additive_iff (A : Mat I J) :
    AdditiveMap (applyM l A) ↔ RowSparse A := by
  constructor
  · intro h
    simpa only [recover_matrix l hn hall] using additive_columns h
  · exact sparse_additive l hn hall

include hn hall in
theorem sparse_order_independent (h : RowSparse A) (l' : List J)
    (hn' : l'.Nodup) (hall' : ∀ j, j ∈ l') : applyM l A = applyM l' A := by
  funext x i
  by_cases hz : ∀ j, A i j = O
  · rw [zero_row_action l A i hz,zero_row_action l' A i hz]
  push Not at hz
  obtain ⟨j,hj⟩ := hz
  rw [sparse_action l hn hall h hj,sparse_action l' hn' hall' h hj]

include hn hall in
theorem represent_linear [Finite J] (hf : LinearP F) :
    applyM l (columns F) = F := by
  funext x i
  have hi := additive_components.mp hf.1 i
  by_cases hz : ∀ j, columns F i j = O
  · rw [zero_row_action l _ i hz]
    exact (row_zero hi hz x).symm
  push Not at hz
  obtain ⟨j,hj⟩ := hz
  have e : F x i = F (axisVector j (x j)) i := row_factors hi hj x
  have ev : axisVector j (x j) = act (x j) (axisVector j unit) := by
    rw [← axis_act,times_unit]
  rw [sparse_action l hn hall (additive_columns hf.1) hj,e,ev,hf.2,act,columns,times_comm]

include hn hall in
theorem linear_representation [Finite J] (F : Vec J → Vec I) :
    LinearP F ↔ ∃! A : Mat I J, RowSparse A ∧ applyM l A = F := by
  constructor
  · intro hf
    refine ⟨columns F,⟨additive_columns hf.1,represent_linear l hn hall hf⟩,?_⟩
    rintro B ⟨_,rfl⟩
    exact (recover_matrix l hn hall _).symm
  · rintro ⟨A,⟨h,rfl⟩,_⟩
    exact ⟨sparse_additive l hn hall h, homogeneous l A⟩

include hn hall in
/-- A sparse left factor acts by genuine composition, even on an arbitrary
ordered action in the right factor. -/
theorem sparse_composition (h : RowSparse A) (m : List K) (B : Mat J K) :
    applyM m (product l A B) = (applyM l A) ∘ (applyM m B) := by
  funext x i
  have he (k : K) : product l A B i k = applyM l A (fun j => B j k) i := rfl
  rw [Function.comp_apply]
  by_cases hz : ∀ j, A i j = O
  · have h0 (k : K) : product l A B i k = O := by rw [he,zero_row_action l _ i hz]
    rw [zero_row_action m _ i h0,zero_row_action l A i hz]
  push Not at hz
  obtain ⟨j,hj⟩ := hz
  have h1 (k : K) : product l A B i k = A i j ⊗ₚ B j k := by
    rw [he,sparse_action l hn hall h hj]
  rw [sparse_action l hn hall h hj]
  simp only [applyM,h1,times_assoc]
  exact reduce_scale (A i j) (fun k => B j k ⊗ₚ x k) m

include hn hall in
theorem sparse_product (h : RowSparse A) {B : Mat J K} (hb : RowSparse B) :
    RowSparse (product l A B) := by
  intro i a b ha hne
  have he (k : K) : product l A B i k = applyM l A (fun j => B j k) i := rfl
  rw [he] at ha hne
  by_cases hz : ∀ j, A i j = O
  · exact (ha (zero_row_action l A i hz _)).elim
  push Not at hz
  obtain ⟨j,hj⟩ := hz
  rw [sparse_action l hn hall h hj] at ha hne
  exact hb j a b (fun e => ha (by rw [e,times_O])) (fun e => hne (by rw [e,times_O]))

end Tripod
