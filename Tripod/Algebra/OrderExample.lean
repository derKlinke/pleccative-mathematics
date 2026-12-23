module
public import Tripod.Algebra.SignedRadii

/-! In dimension three both the sign labels and the order of summation
affect whether the origin is an eigenvalue. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point

def twoA := ray 0 2 (by norm_num)

def orderMatrix (q : Point) : Mat (Fin 3) (Fin 3) :=
  !![unit,unit,O; O,unit,unit; twoA,unit,q]

theorem same_radii_three (i j : Fin 3) :
    radius (orderMatrix unit i j) = radius (orderMatrix (U 1) i j) := by
  fin_cases i <;> fin_cases j <;> simp [orderMatrix,U,unit,radius]

theorem radius_det_three :
    (signedRadii (orderMatrix unit) (fun _ _ => false)).det = 2 := by
  norm_num [signedRadii,orderMatrix,polarity,Matrix.det_fin_three,radius,U,unit,twoA]

theorem ordered_kernel_trivial :
    O ∉ specP (applyM [0,1,2] (orderMatrix unit)) := by
  rintro ⟨x,hx,h⟩
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  simp [applyM,reduce,orderMatrix,act] at a b c
  rw [b,plus_O] at c
  have e : x 0 = O := by
    by_contra he; exact nonzero_product (by simp [twoA]) he c
  rw [e,O_plus] at a
  rw [a,O_plus] at b
  apply hx
  funext i; fin_cases i
  · exact e
  · exact a
  · exact b

theorem reordered_zero_eigen :
    O ∈ specP (applyM [1,0,2] (orderMatrix unit)) := by
  refine ⟨![unit,U 1,U 2],?_,?_⟩
  · intro h
    have he := congrFun h 0
    simp [unit] at he
  · funext i
    fin_cases i <;> norm_num [applyM,reduce,orderMatrix,act,unit,U,twoA,plus,times,
      show (1:Sign) ≠ 2 by decide,show (0:Sign) ≠ 2 by decide]

theorem relabelled_zero_eigen :
    O ∈ specP (applyM [0,1,2] (orderMatrix (U 1))) := by
  refine ⟨![unit,U 1,unit],?_,?_⟩
  · intro h
    have he := congrFun h 0
    simp [unit] at he
  · funext i
    fin_cases i <;> norm_num [applyM,reduce,orderMatrix,act,unit,U,twoA,plus,times]

theorem signed_null_not_sufficient :
    (∃ s, (signedRadii (orderMatrix unit) s).det = 0) ∧
      O ∉ specP (applyM [0,1,2] (orderMatrix unit)) := by
  refine ⟨signed_null_test _ [1,0,2] (by decide) ?_ reordered_zero_eigen,
    ordered_kernel_trivial⟩
  intro j; fin_cases j <;> simp

theorem no_radial_kernel_test :
    ¬ ∃ P : Matrix (Fin 3) (Fin 3) ℝ → Prop, ∀ A : Mat (Fin 3) (Fin 3),
      P (Matrix.of fun i j => radius (A i j)) ↔ O ∈ specP (applyM [0,1,2] A) := by
  rintro ⟨P,hP⟩
  have he : (Matrix.of fun i j => radius (orderMatrix unit i j)) =
      Matrix.of fun i j => radius (orderMatrix (U 1) i j) :=
    Matrix.ext fun i j => same_radii_three i j
  apply ordered_kernel_trivial
  rw [← hP,he,hP]
  exact relabelled_zero_eigen

end Tripod
