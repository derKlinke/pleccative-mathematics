module
public import Tripod.Analysis.Series
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Determinants defined by equations and by the matrix of radii. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point

abbrev M₂ := Mat Bool Bool
abbrev V₂ := Vec Bool

def col (x y : Point) : V₂
  | false => x
  | true => y

def mult₂ (A : M₂) := applyM [false,true] A

theorem mult₂_apply (A : M₂) (v : V₂) (i : Bool) :
    mult₂ A v i = A i false ⊗ₚ v false ⊕ₚ A i true ⊗ₚ v true := by
  simp [mult₂, applyM, reduce]

def hasNull (A : M₂) : Prop :=
  ∃ v : V₂, v ≠ (fun _ => O) ∧ mult₂ A v = (fun _ => O)

def label : Point → Sign
  | O => 0
  | ray s _ _ => s

theorem rad_zero (x : Point) : radius x = 0 ↔ x = O := by
  cases x <;> simp [radius]; linarith

theorem rad_pos {x : Point} (h : x ≠ O) : 0 < radius x :=
  lt_of_le_of_ne (radius_nonneg x) (Ne.symm (mt (rad_zero x).mp h))

theorem rad_branch (s : Sign) (r : ℝ) : radius (branch s r) = max r 0 := by
  unfold branch; split <;> simp [radius,max_def] <;> intro <;> linarith

theorem point_rep (x : Point) : branch (label x) (radius x) = x := by
  cases x with
  | O => exact branch_zero _
  | ray _ _ ha => exact branch_pos _ ha

theorem product_branch (x : Point) (s : Sign) {r : ℝ} (hr : 0 ≤ r) :
    x ⊗ₚ branch s r = branch (label x + s) (radius x * r) := by
  rcases hr.eq_or_lt with e|e
  · subst r; simp
  cases x with
  | O => simp [radius]
  | ray i a ha => simp [branch_pos _ e, times, label, radius, branch_pos _ (mul_pos ha e)]

theorem sum_zero_radii {x y : Point} (h : x ⊕ₚ y = O) : radius x = radius y := by
  have e := step_distance x y
  rw [h, ← radius_dist] at e
  exact e

theorem cancel_branch {i j : Sign} (hne : i ≠ j) (r : ℝ) :
    branch i r ⊕ₚ branch j r = O := by
  unfold branch
  split <;> first | exact cancel _ hne | rfl

def mainProd (A : M₂) := A false false ⊗ₚ A true true
def crossProd (A : M₂) := A false true ⊗ₚ A true false
def detRel (A : M₂) := diff (mainProd A) (crossProd A)
def radii₂ (A : M₂) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![radius (A false false),radius (A false true);radius (A true false),radius (A true true)]
def detR (A : M₂) := (radii₂ A).det

theorem detR_formula (A : M₂) :
    detR A = radius (A false false) * radius (A true true) -
      radius (A false true) * radius (A true false) := by
  simp [detR,radii₂,Matrix.det_fin_two]

theorem detR_products (A : M₂) : detR A = radius (mainProd A) - radius (crossProd A) := by
  rw [detR_formula,mainProd,crossProd,radius_product,radius_product]

theorem detRel_zero (A : M₂) : O ∈ detRel A ↔ mainProd A = crossProd A := by
  simp [detRel, diff, eq_comm]

theorem detRel_size (A : M₂) : (∃ z, detRel A = {z}) ∨ doubleton (detRel A) :=
  one_or_two ..

theorem detRel_radius {A : M₂} {z : Point} (hz : z ∈ detRel A) :
    radius z = d (crossProd A) (mainProd A) := diff_radius hz

theorem detRel_bound {A : M₂} {z : Point} (hz : z ∈ detRel A) :
    |detR A| ≤ radius z := by
  rw [detR_products,detRel_radius hz,radius_dist,radius_dist,d_symm]
  exact abs_dist_sub_le _ _ _

theorem detRel_identity : detRel eye = {unit} := by
  simp [detRel,mainProd,crossProd,eye,mat2,diff_O]

theorem detR_identity : detR eye = 1 := by simp [detR_formula,eye,mat2,unit,radius]

/-- Scaling a row carries the entire subtraction fibre to its scaled image. -/
theorem diff_scale {k : Point} (hk : k ≠ O) (x y : Point) :
    diff (k ⊗ₚ x) (k ⊗ₚ y) = (fun z => k ⊗ₚ z) '' diff x y := by
  ext z
  constructor
  · intro h
    change (k ⊗ₚ y) ⊕ₚ z = k ⊗ₚ x at h
    refine ⟨recip k hk ⊗ₚ z,?_,?_⟩
    · change y ⊕ₚ (recip k hk ⊗ₚ z) = x
      have e := congrArg (times (recip k hk)) h
      simpa only [distribute, ← times_assoc, recip_left hk, unit_times] using e
    · dsimp only; rw [← times_assoc,recip_right hk,unit_times]
  · rintro ⟨w,h,rfl⟩
    change y ⊕ₚ w = x at h
    change k ⊗ₚ y ⊕ₚ k ⊗ₚ w = k ⊗ₚ x
    rw [← distribute,h]

def firstRowScale (k : Point) (A : M₂) :=
  mat2 (k ⊗ₚ A false false) (k ⊗ₚ A false true) (A true false) (A true true)

theorem detRel_scale {k : Point} (hk : k ≠ O) (A : M₂) :
    detRel (firstRowScale k A) = (fun z => k ⊗ₚ z) '' detRel A := by
  simpa [detRel, firstRowScale, mainProd,crossProd,mat2,times_assoc] using
    diff_scale hk (mainProd A) (crossProd A)

theorem detR_scale (k : Point) (A : M₂) :
    detR (firstRowScale k A) = radius k * detR A := by
  simp [detR_formula, firstRowScale, mat2,radius_product,mul_assoc,mul_sub]

theorem detR_swap (a b c e : Point) :
    detR (mat2 c e a b) = -detR (mat2 a b c e) := by
  simp [detR_formula,mat2]; ring

theorem avoid_two (s t : Sign) : ∃ i : Sign, i ≠ s ∧ i ≠ t := by
  revert s t; decide

theorem balanced_row (a b : Point) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (e : radius a * r = radius b * s) {i : Sign} (h : i ≠ label a - label b) :
    (a ⊗ₚ branch 0 r) ⊕ₚ (b ⊗ₚ branch i s) = O := by
  rw [product_branch a _ hr, product_branch b _ hs, e, add_zero]
  apply cancel_branch
  intro eq
  exact h (eq_sub_iff_add_eq.mpr ((add_comm i _).trans eq.symm))

theorem scale_witness (A : M₂) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hn : 0 < r ∨ 0 < s)
    (h : ∀ i, radius (A i false) * r = radius (A i true) * s) : hasNull A := by
  let bad (i : Bool) := label (A i false) - label (A i true)
  obtain ⟨k,hf,ht⟩ := avoid_two (bad false) (bad true)
  refine ⟨col (branch 0 r) (branch k s),?_,?_⟩
  · intro eq
    rcases hn with h|h
    · have e := congrFun eq false; simp [col,branch_pos _ h] at e
    · have e := congrFun eq true; simp [col,branch_pos _ h] at e
  · funext i; rw [mult₂_apply]
    cases i
    · exact balanced_row _ _ hr hs (h false) hf
    · exact balanced_row _ _ hr hs (h true) ht

theorem radial_balance_iff {a b c e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    a*e-b*c = 0 ↔
      ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ (0 < r ∨ 0 < s) ∧ a*r = b*s ∧ c*r = e*s := by
  constructor
  · intro h
    by_cases t : 0 < b ∨ 0 < a
    · exact ⟨b,a,hb,ha,t,mul_comm _ _,by linarith⟩
    push Not at t
    have ea : a = 0 := by linarith
    have eb : b = 0 := by linarith
    by_cases u : 0 < e ∨ 0 < c
    · exact ⟨e,c,he,hc,u,by simp [ea,eb],mul_comm _ _⟩
    push Not at u
    exact ⟨1,0,zero_le_one,le_rfl,Or.inl one_pos,by simp [ea],by linarith⟩
  · rintro ⟨r,s,_,_,h,h₁,h₂⟩
    rcases h with h|h
    · apply mul_right_cancel₀ h.ne'
      rw [zero_mul]; linear_combination e * h₁ - b * h₂
    · apply mul_right_cancel₀ h.ne'
      rw [zero_mul]; linear_combination c * h₁ - a * h₂

/-- The ordinary determinant of the radii detects a nonzero null vector exactly. -/
theorem kernel_criterion (A : M₂) : hasNull A ↔ detR A = 0 := by
  rw [detR_formula, radial_balance_iff (radius_nonneg _) (radius_nonneg _)
    (radius_nonneg _) (radius_nonneg _)]
  constructor
  · rintro ⟨v,hv,h⟩
    have e (i : Bool) := congrFun h i
    have bal (i : Bool) :
        radius (A i false) * radius (v false) = radius (A i true) * radius (v true) := by
      rw [← radius_product, ← radius_product]
      exact sum_zero_radii ((mult₂_apply A v i).symm.trans (e i))
    refine ⟨radius (v false),radius (v true),radius_nonneg _,radius_nonneg _,?_,bal _,bal _⟩
    by_cases hf : v false = O
    · right; apply rad_pos; intro ht
      apply hv; funext i; cases i <;> assumption
    · exact Or.inl (rad_pos hf)
  · rintro ⟨r,s,hr,hs,h,h₁,h₂⟩
    apply scale_witness A hr hs h
    intro i; cases i <;> assumption

theorem detRel_implies_null (A : M₂) (h : O ∈ detRel A) : hasNull A := by
  rw [kernel_criterion,detR_products,(detRel_zero A).mp h,sub_self]

/-- With positive and negative signs only, the two forbidden labels could
exhaust the possibilities. Here the third sign gives a joint solution. -/
def paradoxA := mat2 unit unit (U 1) unit
def paradoxB := mat2 unit (U 2) unit unit
def halfUnit := ray 0 (1/2) (by norm_num)
def invA : M₂ := fun i j => halfUnit ⊗ₚ paradoxB i j

theorem paradox_null : hasNull paradoxA := by
  rw [kernel_criterion]; norm_num [detR_formula,paradoxA,mat2,U,unit,radius]

theorem paradox_det : O ∉ detRel paradoxA := by
  rw [detRel_zero]; simp [mainProd,crossProd,paradoxA,mat2,U,unit,times]

theorem mm_right_scale (A B : M₂) (k : Point) (i j : Bool) :
    mm A (fun r s => k ⊗ₚ B r s) i j = k ⊗ₚ mm A B i j := by
  simp only [mm, product,reduce,plus_O,distribute,← times_assoc,times_comm (A i false) k,
    times_comm (A i true) k]

theorem mm_left_scale (A B : M₂) (k : Point) (i j : Bool) :
    mm (fun r s => k ⊗ₚ A r s) B i j = k ⊗ₚ mm A B i j := by
  simp only [mm, product,reduce,plus_O,distribute,times_assoc]

theorem opposite_units : unit ⊕ₚ U 1 = O ∧ unit ⊕ₚ U 2 = O ∧ U 1 ⊗ₚ U 2 = unit := by
  refine ⟨cancel one_pos (by decide : (0 : Sign) ≠ 1),
    cancel one_pos (by decide : (0 : Sign) ≠ 2),?_⟩
  simp [U,times,unit]
  decide

theorem diagonal_two : halfUnit ⊗ₚ (unit ⊕ₚ unit) = unit := by
  norm_num [halfUnit,unit,plus,times]

theorem inverse_paradox : mm paradoxA invA = eye ∧ mm invA paradoxA = eye := by
  obtain ⟨e,f,g⟩ := opposite_units
  have e' := (plus_comm _ _).trans e
  have f' := (plus_comm _ _).trans f
  have g' := (times_comm _ _).trans g
  constructor
  · funext i j; unfold invA; rw [mm_right_scale]
    cases i <;> cases j <;>
      simp [mm,product,reduce,paradoxA,paradoxB,eye,mat2,e',f',g,diagonal_two]
  · funext i j; unfold invA; rw [mm_left_scale]
    cases i <;> cases j <;>
      simp [mm,product,reduce,paradoxA,paradoxB,eye,mat2,e,f,g',diagonal_two]

theorem no_kernel_determinant (D' : M₂ → ℝ) (h : D' eye = 1)
    (prod : ∀ A B, D' (mm A B) = D' A * D' B)
    (vanishes : ∀ A, hasNull A → D' A = 0) : False := by
  have eq := prod paradoxA invA
  rw [inverse_paradox.1,h,vanishes _ paradox_null,zero_mul] at eq
  exact one_ne_zero eq

theorem no_relational_multiplicativity :
    ¬ ∀ A B : M₂, detRel (mm A B) =
      {z | ∃ x ∈ detRel A, ∃ y ∈ detRel B, x ⊗ₚ y = z} := by
  intro h
  let swap := mat2 O unit unit O
  have square : mm swap swap = eye := by
    funext i j; cases i <;> cases j <;> simp [mm,product,reduce,swap,eye,mat2]
  have e : U 1 ∈ detRel swap := by
    change crossProd swap ⊕ₚ U 1 = mainProd swap
    simpa [crossProd,mainProd,swap,mat2] using opposite_units.1
  have r : U 1 ⊗ₚ U 1 ∈ detRel (mm swap swap) := by
    rw [h]; exact ⟨_,e,_,e,rfl⟩
  rw [square,detRel_identity,Set.mem_singleton_iff] at r
  have x : (1 : Sign) + 1 ≠ 0 := by decide
  simp [times,U,unit,x] at r

theorem null_vector_explicit : mult₂ paradoxA (col unit (U 2)) = (fun _ => O) := by
  funext i
  rw [mult₂_apply]
  cases i
  · simpa [paradoxA,mat2,col] using opposite_units.2.1
  · simpa [paradoxA,mat2,col,U] using (cancel one_pos (by decide : (1 : Sign) ≠ 2))

/-- The same obstruction applies to a scalar-valued multiplicative determinant. -/
theorem no_native_determinant (D' : M₂ → Point) (h : D' eye = unit)
    (prod : ∀ A B, D' (mm A B) = D' A ⊗ₚ D' B)
    (vanishes : ∀ A, hasNull A → D' A = O) : False := by
  have eq := prod paradoxA invA
  rw [inverse_paradox.1,h,vanishes _ paradox_null,O_times] at eq
  cases eq

def shear := mat2 unit unit O unit

theorem shear_regular : detR shear = 1 := by
  simp [detR_formula, shear, mat2, unit, radius]

theorem shear_surjective : Function.Surjective (mult₂ shear) := by
  intro v
  obtain ⟨z,hz⟩ : ∃ z, z ∈ diff (v false) (v true) := by
    rcases one_or_two (v false) (v true) with ⟨z,e⟩ | ⟨z,_,_,e⟩
    · exact ⟨z, by rw [e]; simp⟩
    · exact ⟨z, by rw [e]; simp⟩
  change v true ⊕ₚ z = v false at hz
  refine ⟨col z (v true),?_⟩
  funext i; rw [mult₂_apply]
  cases i <;> simp [shear,mat2,col,plus_comm z,hz]

theorem shear_not_injective : ¬ Function.Injective (mult₂ shear) := by
  intro h
  have eq : mult₂ shear (col (U 1) unit) = mult₂ shear (col (U 2) unit) := by
    funext i
    simp only [mult₂_apply]
    cases i <;> simp [shear,mat2,col,plus_comm _ unit,opposite_units.1,opposite_units.2.1]
  have bad := congrFun (h eq) false
  simp [col,U, show (1 : Sign) ≠ 2 by decide] at bad

end Tripod
