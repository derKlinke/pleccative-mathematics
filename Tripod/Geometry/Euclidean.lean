module
public import Tripod.Analysis.Series
@[expose] public section
noncomputable section
namespace Tripod
open Point Real
variable {I : Type} [Fintype I]

def D (x y : Vec I) := √(∑ i, d (x i) (y i) ^ 2)
def lengthV (x : Vec I) := √(∑ i, radius (x i) ^ 2)

theorem D_nonneg (x y : Vec I) : 0 ≤ D x y := sqrt_nonneg _
theorem D_symm (x y : Vec I) : D x y = D y x := by
  unfold D; congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [d_symm]
theorem D_sq (x y : Vec I) : D x y ^ 2 = ∑ i, d (x i) (y i) ^ 2 :=
  Real.sq_sqrt (by positivity)
theorem D_zero (x y : Vec I) : D x y = 0 ↔ x = y := by
  unfold D
  rw [Real.sqrt_eq_zero (by positivity), Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [d_zero, funext_iff]

theorem D_triangle (x y z : Vec I) : D x z ≤ D x y + D y z := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (D_nonneg ..) (D_nonneg ..), ?_⟩
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => d (x i) (y i)) (fun i => d (y i) (z i))
  change _ ≤ D x y * D y z at h
  calc
    _ ≤ ∑ i, (d (x i) (y i)^2 + 2 * (d (x i) (y i)*d (y i) (z i)) +
        d (y i) (z i)^2) := by
      apply Finset.sum_le_sum
      intro i _
      have q := pow_le_pow_left₀ (d_nonneg ..) (d_triangle (x i) (y i) (z i)) 2
      linarith
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← D_sq, ← D_sq]
      linarith

theorem D_length (x : Vec I) : D x (fun _ => O) = lengthV x := by
  unfold D lengthV
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> rfl

theorem D_scale (x y : Vec I) (a : Point) :
    D (act a x) (act a y) = radius a * D x y := by
  simp only [D,act,similarity,mul_pow,← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (radius_nonneg _)]

theorem length_scale (x : Vec I) (a : Point) :
    lengthV (act a x) = radius a * lengthV x := by
  simpa [show act a (fun _ : I => O) = (fun _ => O) by funext; simp [act], D_length]
    using D_scale x (fun _ => O) a

theorem self_dot (x : Vec I) :
    radius (dot Finset.univ.toList x x) = (lengthV x)^2 := by
  rw [(energy ..).2, Finset.sum_map_toList]
  exact (Real.sq_sqrt (by positivity)).symm

theorem add_bound (x y : Point) : radius (x ⊕ₚ y) ≤ radius x + radius y := by
  have e := dist_triangle (x ⊕ₚ y) x O
  rw [dist_comm (x ⊕ₚ y) x, step_distance] at e
  rw [radius_dist, radius_dist x]
  linarith

omit [Fintype I] in
theorem dot_bound (l : List I) (x y : Vec I) :
    radius (dot l x y) ≤ (l.map fun i => radius (x i) * radius (y i)).sum := by
  induction l with
  | nil => simp [dot,reduce,radius]
  | cons i l ih =>
    have h := add_bound (starP (x i) ⊗ₚ y i) (dot l x y)
    have e : radius (starP (x i)) = radius (x i) := by cases x i <;> rfl
    rw [radius_product,e] at h
    simpa only [List.map_cons, List.sum_cons,dot,reduce] using h.trans (add_le_add le_rfl ih)

theorem schwarz (x y : Vec I) :
    radius (dot Finset.univ.toList x y) ≤ lengthV x * lengthV y := by
  apply (dot_bound _ x y).trans
  rw [Finset.sum_map_toList]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ (fun i => radius (x i)) (fun i => radius (y i))

theorem norm_triangle (x y : Vec I) :
    lengthV (sumV x y) ≤ lengthV x + lengthV y := by
  have e := D_triangle (sumV x y) x (fun _ => O)
  have h : D (sumV x y) x = lengthV y := by
    rw [D_symm]; unfold D lengthV
    congr 1; apply Finset.sum_congr rfl
    intro i _
    exact congrArg (· ^ 2) (step_distance (x i) (y i))
  rw [D_length,D_length,h,add_comm] at e
  exact e
end Tripod
