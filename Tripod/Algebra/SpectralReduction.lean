module
public import Tripod.Algebra.Eigenvalues

/-! Two-term rows reduce exactly to real equations once the output ray
is fixed and has positive radius. This leads to a finite spectrum test. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point

theorem sum_ray_iff (x y : Point) (k : Sign) {u : ℝ} (hu : 0 < u) :
    x ⊕ₚ y = ray k u hu ↔ fold k x + fold k y = u := by
  cases x <;> cases y <;> simp [plus,fold,hu.ne] <;> split_ifs <;> grind

theorem fold_product (x : Point) (k j : Sign) {r : ℝ} (hr : 0 < r) :
    fold k (x ⊗ₚ ray j r hr) = fold (k-j) x * r := by
  cases x <;> simp [fold,times,sub_eq_iff_eq_add]

theorem row_ray_iff (a b : Point) (i j k : Sign) {r s u : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) :
    (a ⊗ₚ ray i r hr) ⊕ₚ (b ⊗ₚ ray j s hs) = ray k u hu ↔
      fold (k-i) a * r + fold (k-j) b * s = u := by
  rw [sum_ray_iff, fold_product, fold_product]

abbrev Real₂ := Matrix (Fin 2) (Fin 2) ℝ

def signedBlock (A : M₂) (k t : Sign) : Real₂ :=
  !![fold k (A false false), fold (k-t) (A false true);
    fold (k+t) (A true false), fold k (A true true)]

def blockEquation (M : Real₂) (u r s : ℝ) : Prop :=
  M 0 0 * r + M 0 1 * s = u*r ∧ M 1 0 * r + M 1 1 * s = u*s

def positivePair (M : Real₂) (u : ℝ) : Prop :=
  ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ blockEquation M u r s

theorem positivePair_iff (M : Real₂) (u : ℝ) :
    positivePair M u ↔ ∃ t : ℝ, 0 < t ∧ blockEquation M u 1 t := by
  constructor
  · rintro ⟨r,s,hr,hs,e,f⟩
    refine ⟨s/r, div_pos hs hr, ?_, ?_⟩
    · field_simp; linarith
    · field_simp; linarith
  · rintro ⟨s,hs,h⟩; exact ⟨1,s,one_pos,hs,h⟩

theorem full_support_iff (A : M₂) (k i j : Sign) {r s u : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) :
    ((A false false ⊗ₚ ray i r hr) ⊕ₚ (A false true ⊗ₚ ray j s hs) =
        ray k u hu ⊗ₚ ray i r hr ∧
     (A true false ⊗ₚ ray i r hr) ⊕ₚ (A true true ⊗ₚ ray j s hs) =
        ray k u hu ⊗ₚ ray j s hs) ↔
      blockEquation (signedBlock A k (j-i)) u r s := by
  have prod (a : Sign) (b : ℝ) (hb : 0 < b) :
      ray k u hu ⊗ₚ ray a b hb = ray (k+a) (u*b) (mul_pos hu hb) := rfl
  rw [prod, prod, row_ray_iff, row_ray_iff]
  have f : k+i-j = k-(j-i) := by abel
  have g : k+j-i = k+(j-i) := by abel
  simp [f,g,blockEquation,signedBlock]

def axisEigen (A : M₂) (z : Point) : Prop :=
  (A true false = O ∧ A false false = z) ∨ (A false true = O ∧ A true true = z)

theorem spectral_reduction (A : M₂) (k : Sign) {u : ℝ} (hu : 0 < u) :
    ray k u hu ∈ specP (mult₂ A) ↔
      axisEigen A (ray k u hu) ∨ ∃ t, positivePair (signedBlock A k t) u := by
  rw [eigen_two_iff]
  constructor
  · rintro ⟨x,y,h,e,f⟩
    cases x with
    | O =>
      have hy := h.resolve_left (by simp)
      simp only [times_O,O_plus] at e f
      exact Or.inl (Or.inr ⟨right_cancel_point hy (e.trans (O_times y).symm),
        right_cancel_point hy f⟩)
    | ray i r hr =>
      cases y with
      | O =>
        have hx : ray i r hr ≠ O := by simp
        simp only [times_O,plus_O] at e f
        exact Or.inl (Or.inl ⟨right_cancel_point hx (f.trans (O_times _).symm),
          right_cancel_point hx e⟩)
      | ray j s hs =>
        exact Or.inr ⟨j-i,r,s,hr,hs,(full_support_iff A k i j hr hs hu).mp ⟨e,f⟩⟩
  · rintro ((⟨ha,hb⟩|⟨ha,hb⟩)|⟨t,r,s,hr,hs,e⟩)
    · exact ⟨unit,O,Or.inl (by simp [unit]),by simp [hb],by simp [ha]⟩
    · exact ⟨O,unit,Or.inr (by simp [unit]),by simp [ha],by simp [hb]⟩
    · exact ⟨ray 0 r hr,ray t s hs,Or.inl (by simp),
        (full_support_iff A k 0 t hr hs hu).mpr (by simpa using e)⟩

theorem block_polynomial (M : Real₂) (u : ℝ) :
    M.charpoly.IsRoot u ↔ (u - M 0 0) * (u - M 1 1) = M 0 1 * M 1 0 := by
  rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two, Matrix.det_fin_two,
    Matrix.trace_fin_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  constructor <;> intro h <;> linarith

/-- A characteristic root must pass the positivity test on the coordinates.
The last two alternatives handle both degenerate rows without dividing by zero. -/
theorem positive_test (M : Real₂) (u : ℝ) :
    positivePair M u ↔ M.charpoly.IsRoot u ∧
      (0 < (u-M 0 0) * M 0 1 ∨
       (M 0 1 = 0 ∧ M 0 0 = u ∧
        (0 < M 1 0 * (u-M 1 1) ∨ (M 1 0 = 0 ∧ M 1 1 = u)))) := by
  rw [positivePair_iff, block_polynomial]
  constructor
  · rintro ⟨t,ht,e,f⟩
    have ea : u - M 0 0 = M 0 1 * t := by linarith
    have eb : M 1 0 = (u - M 1 1) * t := by linarith
    constructor
    · rw [ea,eb]; ring
    by_cases a : M 0 1 = 0
    · right; refine ⟨a,by rw [a] at ea; linarith,?_⟩
      by_cases b : u - M 1 1 = 0
      · exact Or.inr ⟨by rw [eb,b,zero_mul],by linarith⟩
      · left; rw [eb, mul_right_comm]; exact mul_pos (mul_self_pos.mpr b) ht
    · left; rw [ea,mul_right_comm]; exact mul_pos (mul_self_pos.mpr a) ht
  · rintro ⟨p,h|⟨a,b,h|⟨c,d⟩⟩⟩
    · have hn : M 0 1 ≠ 0 := right_ne_zero_of_mul (ne_of_gt h)
      refine ⟨(u-M 0 0)/M 0 1,(div_pos_iff.mpr (mul_pos_iff.mp h)),?_,?_⟩
      · field_simp; ring
      · apply mul_right_cancel₀ hn
        field_simp; linarith
    · have hn : u - M 1 1 ≠ 0 := right_ne_zero_of_mul (ne_of_gt h)
      refine ⟨M 1 0 / (u-M 1 1),div_pos_iff.mpr (mul_pos_iff.mp h),by simp [a,b],?_⟩
      field_simp; ring
    · exact ⟨1,one_pos,by simp [a,b],by simp [c,d]⟩

theorem eigen_root (A : M₂) (k : Sign) {u : ℝ} (hu : 0 < u)
    (h : ray k u hu ∈ specP (mult₂ A)) :
    ∃ t : Sign, (signedBlock A k t).charpoly.IsRoot u := by
  rw [spectral_reduction] at h
  rcases h with (⟨ha,hb⟩|⟨ha,hb⟩)|⟨t,h⟩
  · exact ⟨0,(block_polynomial _ _).mpr (by simp [signedBlock,ha,hb,fold])⟩
  · exact ⟨0,(block_polynomial _ _).mpr (by simp [signedBlock,ha,hb,fold])⟩
  · exact ⟨t,((positive_test _ _).mp h).1⟩

theorem fold_abs (i : Sign) (x : Point) : |fold i x| = radius x := by
  cases x with
  | O => simp [fold, radius]
  | ray j a ha => simp [fold,radius]; split <;> simp [abs_of_pos ha]

/-- For each eigenvalue label only two monic real quadratics are needed. -/
theorem six_quadratics (A : M₂) (k : Sign) {u : ℝ} (hu : 0 < u)
    (h : ray k u hu ∈ specP (mult₂ A)) :
    |(u - fold k (A false false)) * (u - fold k (A true true))| =
      radius (A false true) * radius (A true false) := by
  obtain ⟨t,ht⟩ := eigen_root A k hu h
  rw [block_polynomial] at ht
  simpa [signedBlock,abs_mul,fold_abs] using congrArg abs ht

def testBlock (A : M₂) (p : Sign × Bool) : Real₂ :=
  !![fold p.1 (A false false), radius (A false true);
     (if p.2 then -radius (A true false) else radius (A true false)), fold p.1 (A true true)]

open scoped Classical in
def testValues (A : M₂) (p : Sign × Bool) : Finset Point :=
  (testBlock A p).charpoly.roots.toFinset.image (branch p.1)

open scoped Classical in
def candidates (A : M₂) : Finset Point :=
  Finset.univ.biUnion (testValues A)

theorem testValues_bound (A : M₂) (p : Sign × Bool) : (testValues A p).card ≤ 2 := by
  classical
  let M := testBlock A p
  calc
    _ ≤ M.charpoly.roots.toFinset.card := Finset.card_image_le
    _ ≤ M.charpoly.roots.card := Multiset.toFinset_card_le _
    _ ≤ M.charpoly.natDegree := Polynomial.card_roots' _
    _ = 2 := by rw [Matrix.charpoly_natDegree_eq_dim]; simp

theorem candidates_bound (A : M₂) : (candidates A).card ≤ 12 := by
  classical
  calc
    _ ≤ ∑ p : Sign × Bool, (testValues A p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : Sign × Bool, 2 := Finset.sum_le_sum (fun p _ => testValues_bound A p)
    _ = 12 := by simp

theorem candidate_rule (A : M₂) (k : Sign) (u : ℝ)
    (h : |(u - fold k (A false false)) * (u - fold k (A true true))| =
      radius (A false true) * radius (A true false)) : branch k u ∈ candidates A := by
  classical
  obtain ⟨b,hb⟩ : ∃ b : Bool, (testBlock A (k,b)).charpoly.IsRoot u := by
    rcases (abs_eq (mul_nonneg (radius_nonneg _) (radius_nonneg _))).mp h with h|h
    · exact ⟨false,(block_polynomial _ _).mpr (by simpa [testBlock] using h)⟩
    · exact ⟨true,(block_polynomial _ _).mpr (by simpa [testBlock] using h)⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨(k,b),Finset.mem_univ _,Finset.mem_image.mpr ⟨u,?_,rfl⟩⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots
      (testBlock A (k,b)).charpoly_monic.ne_zero).mpr hb)

theorem spectrum_subset (A : M₂) : specP (mult₂ A) ⊆ ↑(candidates A) := by
  intro z h
  cases z with
  | O =>
    rw [zero_eigen_iff, detR_formula, sub_eq_zero] at h
    have f := candidate_rule A 0 0 (by simpa [abs_mul,fold_abs] using h)
    simpa using f
  | ray k u hu =>
    simpa [branch_pos k hu] using candidate_rule A k u (six_quadratics A k hu h)

theorem spectrum_finite (A : M₂) : (specP (mult₂ A)).Finite :=
  (candidates A).finite_toSet.subset (spectrum_subset A)

theorem spectrum_bound (A : M₂) : (specP (mult₂ A)).ncard ≤ 12 :=
  (Set.ncard_le_ncard (spectrum_subset A)).trans
    ((Set.ncard_coe_finset _).le.trans (candidates_bound A))

/-- A two-by-two example with three distinct positive eigenvalues. -/
def threeMatrix : M₂ := mat2 (ray 0 7 (by norm_num)) unit
    (ray 1 6 (by norm_num)) (ray 0 2 (by norm_num))

theorem threeMatrix_vectors :
    mult₂ threeMatrix (col unit (ray 2 6 (by norm_num))) =
      act unit (col unit (ray 2 6 (by norm_num))) ∧
    mult₂ threeMatrix (col unit (ray 1 3 (by norm_num))) =
      act (ray 0 4 (by norm_num)) (col unit (ray 1 3 (by norm_num))) ∧
    mult₂ threeMatrix (col unit (ray 1 2 (by norm_num))) =
      act (ray 0 5 (by norm_num)) (col unit (ray 1 2 (by norm_num))) := by
  have h : (1 : Sign) ≠ 2 := by decide
  refine ⟨?_,?_,?_⟩ <;> funext i <;> cases i <;> rw [mult₂_apply] <;>
    norm_num [threeMatrix,mat2,col,act,unit,times,plus,h,show (0:Sign) ≠ 2 by decide]

theorem threeMatrix_excludes_eight :
    ray 0 8 (by norm_num) ∉ specP (mult₂ threeMatrix) := by
  rw [spectral_reduction]
  rintro (h|⟨t,r,s,hr,hs,e,f⟩)
  · simp [axisEigen,threeMatrix,mat2,unit] at h
  have t_cases : ∀ j : Sign, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have h : (1 : Sign) ≠ 2 := by decide
  rcases t_cases t with rfl|rfl|rfl <;>
    norm_num [signedBlock,threeMatrix,mat2,unit,fold,h.symm,show (2:Sign) ≠ 0 by decide] at e f <;>
    linarith

theorem threeMatrix_spectrum :
    specP (mult₂ threeMatrix) =
      {unit, ray 0 4 (by norm_num), ray 0 5 (by norm_num)} := by
  ext z
  constructor
  · intro hz
    cases z with
    | O =>
      rw [zero_eigen_iff] at hz
      norm_num [detR_formula,threeMatrix,mat2,radius,unit] at hz
    | ray k u hu =>
      have h := six_quadratics threeMatrix k hu hz
      by_cases hk : k = 0
      · subst k
        norm_num [threeMatrix,mat2,fold,radius,unit] at h
        rw [← abs_mul] at h
        rcases (abs_eq (by norm_num : (0:ℝ) ≤ 6)).mp h with e|e
        · have g : (u-1)*(u-8) = 0 := by linarith
          rcases mul_eq_zero.mp g with a|a
          · have t : u = 1 := by linarith
            subst u; simp [unit]
          · have t : u = 8 := by linarith
            subst u; exact (threeMatrix_excludes_eight hz).elim
        · have g : (u-4)*(u-5) = 0 := by linarith
          rcases mul_eq_zero.mp g with a|a
          · have t : u = 4 := by linarith
            subst u; simp
          · have t : u = 5 := by linarith
            subst u; simp
      · norm_num [threeMatrix,mat2,fold,radius,unit,hk] at h
        rw [← abs_mul] at h
        nlinarith [le_abs_self ((u+7)*(u+2))]
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    have hx : unit ≠ O := by simp [unit]
    rintro (rfl|rfl|rfl)
    · exact ⟨_, col_ne_zero _ _ (Or.inl hx), threeMatrix_vectors.1⟩
    · exact ⟨_, col_ne_zero _ _ (Or.inl hx), threeMatrix_vectors.2.1⟩
    · exact ⟨_, col_ne_zero _ _ (Or.inl hx), threeMatrix_vectors.2.2⟩

end Tripod
