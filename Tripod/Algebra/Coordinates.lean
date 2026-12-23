module
public import Tripod.Algebra.Scalar
@[expose] public section
noncomputable section
namespace Tripod
open Point
variable {I J K : Type}

abbrev Vec (I : Type) := I → Point
def sumV (x y : Vec I) : Vec I := fun i => x i ⊕ₚ y i
def act (a : Point) (x : Vec I) : Vec I := fun i => a ⊗ₚ x i

theorem vector_comm (x y : Vec I) : sumV x y = sumV y x :=
  funext fun _ => plus_comm ..
theorem vector_zero (x : Vec I) : sumV x (fun _ => O) = x :=
  funext fun _ => plus_O _
theorem vector_unit (x : Vec I) : act unit x = x :=
  funext fun _ => unit_times _
theorem vector_assoc (a b : Point) (x : Vec I) : act (a ⊗ₚ b) x = act a (act b x) :=
  funext fun _ => times_assoc ..
theorem vector_distrib (a : Point) (x y : Vec I) :
    act a (sumV x y) = sumV (act a x) (act a y) :=
  funext fun _ => distribute ..
theorem scalar_distrib (a b : Point) (x : Vec I) :
    act (a ⊕ₚ b) x = sumV (act a x) (act b x) :=
  funext fun _ => distribute_right ..

def U (s : Sign) := ray s 1 one_pos
theorem witness : (U 0 ⊕ₚ U 1) ⊕ₚ U 2 ≠ U 0 ⊕ₚ (U 1 ⊕ₚ U 2) :=
  fails_assoc one_pos (by decide : (0 : Sign) ≠ 1) (by decide : (1 : Sign) ≠ 2) (by decide)
theorem vector_failure (i : I) :
    ∃ x y z : Vec I, sumV (sumV x y) z ≠ sumV x (sumV y z) :=
  ⟨fun _ => U 0, fun _ => U 1, fun _ => U 2, fun h => witness (congrFun h i)⟩

def starP : Point → Point
  | O => O
  | ray s a ha => ray (-s) a ha
theorem star_twice (x : Point) : starP (starP x) = x := by
  cases x <;> simp [starP]
theorem star_product (x y : Point) : starP (x ⊗ₚ y) = starP x ⊗ₚ starP y := by
  cases x <;> cases y <;> simp [starP, times, add_comm]
theorem star_sum (x y : Point) : starP (x ⊕ₚ y) = starP x ⊕ₚ starP y := by
  cases x <;> cases y <;> simp [starP, plus]
  split_ifs <;> rfl

/-- Explicit right nesting, in the supplied order. -/
def reduce (f : Vec I) : List I → Point
  | [] => O
  | i :: l => f i ⊕ₚ reduce f l

theorem reduce_scale (a : Point) (f : Vec I) (l : List I) :
    reduce (act a f) l = a ⊗ₚ reduce f l := by
  induction l <;> simp_all [reduce, act, distribute]
theorem reduce_star (f : Vec I) (l : List I) :
    reduce (fun i => starP (f i)) l = starP (reduce f l) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [reduce, ih, star_sum]

def dot (l : List I) (x y : Vec I) := reduce (fun i => starP (x i) ⊗ₚ y i) l
theorem hermitian (l : List I) (x y : Vec I) : starP (dot l x y) = dot l y x := by
  unfold dot
  rw [← reduce_star]
  simp only [star_product, star_twice]
  congr 1; funext; apply times_comm
theorem dot_scale (l : List I) (x y : Vec I) (a : Point) :
    dot l x (act a y) = a ⊗ₚ dot l x y := by
  unfold dot
  rw [← reduce_scale]
  congr 1; funext i
  simp only [act, ← times_assoc, times_comm (starP (x i)) a]

def posAxis : Point → Prop
  | O => True
  | ray s _ _ => s = 0
theorem pos_add {x y : Point} (h : posAxis x) (k : posAxis y) :
    posAxis (x ⊕ₚ y) ∧ radius (x ⊕ₚ y) = radius x + radius y := by
  cases x <;> cases y <;> simp_all [posAxis, plus, radius]
theorem energy (l : List I) (x : Vec I) :
    posAxis (dot l x x) ∧ radius (dot l x x) = (l.map fun i => (radius (x i))^2).sum := by
  induction l with
  | nil => simp [dot, reduce, posAxis, radius]
  | cons i l ih =>
    have h : posAxis (starP (x i) ⊗ₚ x i) ∧
        radius (starP (x i) ⊗ₚ x i) = (radius (x i))^2 := by
      cases x i <;> simp [posAxis, starP, times, radius, pow_two]
    have k := pos_add h.1 ih.1
    rw [h.2, ih.2] at k
    simpa [dot, reduce] using k

abbrev Mat (I J : Type) := I → J → Point
def product (l : List J) (A : Mat I J) (B : Mat J K) : Mat I K :=
  fun i k => reduce (fun j => A i j ⊗ₚ B j k) l
def applyM (l : List J) (A : Mat I J) (x : Vec J) : Vec I :=
  fun i => reduce (fun j => A i j ⊗ₚ x j) l

theorem homogeneous (l : List J) (A : Mat I J) (a : Point) (x : Vec J) :
    applyM l A (act a x) = act a (applyM l A x) := by
  funext i
  simp only [applyM, act]
  rw [← reduce_scale]
  congr 1; funext j
  simp only [act, ← times_assoc, times_comm (A i j) a]

def mat2 (a b c d : Point) : Mat Bool Bool
  | false, false => a
  | false, true => b
  | true, false => c
  | true, true => d
def mm := product (I := Bool) (K := Bool) [false,true]
def eye := mat2 unit O O unit
theorem id_left (A : Mat Bool Bool) : mm eye A = A := by
  funext i j; cases i <;> simp [mm, product, reduce, eye, mat2]
theorem id_right (A : Mat Bool Bool) : mm A eye = A := by
  funext i j; cases j <;> simp [mm, product, reduce, eye, mat2]
theorem matrix_failure : ∃ A B C, mm (mm A B) C ≠ mm A (mm B C) := by
  refine ⟨mat2 unit unit O O, mat2 (U 0) (U 1) O (U 2), mat2 unit O unit O, ?_⟩
  intro h
  apply witness
  simpa [mm, product, reduce, mat2] using (congrFun (congrFun h false) false).symm

theorem linear_failure :
    ∃ (A : Mat Bool Bool) (x y : Vec Bool),
    applyM [false,true] A (sumV x y) ≠
      sumV (applyM [false,true] A x) (applyM [false,true] A y) := by
  refine ⟨mat2 unit unit O O, mat2 (U 0) (U 1) O (U 2) false,
    mat2 (U 0) (U 1) O (U 2) true, ?_⟩
  intro h
  apply witness
  simpa [applyM, sumV, reduce, mat2] using (congrFun h false).symm

/-- Any homomorphic image in an associative operation collapses to one point. -/
theorem collapse {D : Type} (op : D → D → D)
    (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    (f : Point → D) (hom : ∀ x y, f (x ⊕ₚ y) = op (f x) (f y)) (x : Point) :
    f x = f O := by
  cases x with
  | O => rfl
  | ray s a ha =>
    have h := half_pos ha
    let p := ray s (a/2) h
    let q := ray (s+1) (a/2) h
    let r := ray (s+2) (a/2) h
    have pq : p ⊕ₚ q = O := cancel h ((other_labels s _).mpr (Or.inl rfl))
    have qr : q ⊕ₚ r = O := by
      have e : ∀ j : Sign, j+1 ≠ j+2 := by decide
      exact cancel h (e s)
    have pr : p ⊕ₚ r = O := cancel h ((other_labels s _).mpr (Or.inr rfl))
    have eq : f p = f r := by
      have e := assoc (f p) (f q) (f r)
      simp only [← hom, pq, qr, O_plus, plus_O] at e
      exact e.symm
    have pp : p ⊕ₚ p = ray s a ha := by simp [p, plus]
    calc
      f (ray s a ha) = op (f p) (f p) := by rw [← pp, hom]
      _ = op (f p) (f r) := congrArg (op (f p)) eq
      _ = f O := by rw [← hom, pr]
end Tripod
