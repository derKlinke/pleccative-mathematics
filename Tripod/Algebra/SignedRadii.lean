module
public import Tripod.Algebra.SpectralReduction

/-! Every row evaluated at a fixed vector has the radius of a signed
real sum. The signs typically change with the input vector. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point Matrix

def polarity (b : Bool) : ℝ := if b then -1 else 1

theorem polarity_mul (a b : Bool) : polarity (a != b) = polarity a * polarity b := by
  cases a <;> cases b <;> norm_num [polarity]

theorem polarity_sq (a : Bool) : polarity a * polarity a = 1 := by
  cases a <;> norm_num [polarity]

theorem signed_radius_add (x y : Point) :
    ∃ p q, radius (x ⊕ₚ y) = polarity p * radius x + polarity q * radius y := by
  cases x with
  | O => exact ⟨false,false,by simp [polarity,radius]⟩
  | ray i a ha =>
    cases y with
    | O => exact ⟨false,false,by simp [polarity,radius]⟩
    | ray j b hb =>
      by_cases h : i = j
      · exact ⟨false,false,by simp [plus,h,radius,polarity]⟩
      rcases lt_trichotomy a b with e|e|e
      · exact ⟨true,false,by simp [plus,h,e,not_lt.mpr e.le,radius,polarity]; ring⟩
      · subst b; exact ⟨true,false,by simp [plus,h,radius,polarity]⟩
      · exact ⟨false,true,by simp [plus,h,e,radius,polarity]; ring⟩

variable {I J : Type} [DecidableEq J]

theorem signed_radius_reduce (v : Vec J) (l : List J) (hl : l.Nodup) :
    ∃ s : J → Bool, radius (reduce v l) = ∑ j ∈ l.toFinset, polarity (s j) * radius (v j) := by
  induction l with
  | nil => exact ⟨fun _ => false,by simp [reduce,radius]⟩
  | cons i l ih =>
    obtain ⟨s,hs⟩ := ih (List.nodup_cons.mp hl).2
    obtain ⟨p,q,e⟩ := signed_radius_add (v i) (reduce v l)
    refine ⟨fun j => if j = i then p else q != s j,?_⟩
    rw [reduce,e,hs,List.toFinset_cons,Finset.sum_insert (by simpa using hl.notMem),
      Finset.mul_sum]
    simp only
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := fun e => hl.notMem (e ▸ List.mem_toFinset.mp hj)
    simp [hji,polarity_mul,mul_assoc]

def signedRadii (A : Mat I J) (s : I → J → Bool) : Matrix I J ℝ :=
  Matrix.of fun i j => polarity (s i j) * radius (A i j)

variable [Fintype J]

theorem signed_action (A : Mat I J) (l : List J) (hl : l.Nodup) (hall : ∀ j, j ∈ l)
    (x : Vec J) :
    ∃ s : I → J → Bool, signedRadii A s *ᵥ (fun j => radius (x j)) =
      (fun i => radius (applyM l A x i)) := by
  have h (i : I) := signed_radius_reduce (fun j => A i j ⊗ₚ x j) l hl
  choose s hs using h
  have hset : l.toFinset = Finset.univ := Finset.eq_univ_of_forall fun j =>
    List.mem_toFinset.mpr (hall j)
  refine ⟨s,?_⟩
  funext i
  simp only [applyM,hs,hset,radius_product,signedRadii,mulVec,dotProduct,of_apply,mul_assoc]

theorem signed_eigenvector (A : Mat J J) (l : List J) (hl : l.Nodup) (hall : ∀ j, j ∈ l)
    {z : Point} (hz : z ∈ specP (applyM l A)) :
    ∃ (s : J → J → Bool) (v : J → ℝ), v ≠ 0 ∧ (∀ i, 0 ≤ v i) ∧
      signedRadii A s *ᵥ v = radius z • v := by
  obtain ⟨x,hx,he⟩ := hz
  obtain ⟨s,hs⟩ := signed_action A l hl hall x
  refine ⟨s,fun i => radius (x i),?_,fun i => radius_nonneg _,?_⟩
  · intro h
    apply hx
    exact funext fun i => (rad_zero _).mp (congrFun h i)
  · rw [hs,he]
    funext i
    simp [act,radius_product]

theorem signed_charpoly {M : Matrix J J ℝ} {v : J → ℝ} {u : ℝ}
    (hv : v ≠ 0) (he : M *ᵥ v = u • v) : M.charpoly.IsRoot u := by
  rw [Polynomial.IsRoot.def,eval_charpoly,← exists_mulVec_eq_zero_iff]
  refine ⟨v,hv,?_⟩
  rw [sub_mulVec,he,sub_eq_zero,scalar_apply]
  funext j
  rw [mulVec_diagonal]
  rfl

theorem signed_null_test (A : Mat J J) (l : List J) (hl : l.Nodup) (hall : ∀ j, j ∈ l)
    (h : O ∈ specP (applyM l A)) :
    ∃ s : J → J → Bool, (signedRadii A s).det = 0 := by
  obtain ⟨s,v,hv,_,he⟩ := signed_eigenvector A l hl hall h
  exact ⟨s,exists_mulVec_eq_zero_iff.mp ⟨v,hv,by simpa [radius] using he⟩⟩

/-- Fix the signs in a chosen column. The free signs are indexed by the
remaining columns. -/
abbrev columnSigns (k : J) := J → {j : J // j ≠ k} → Bool

def fillColumn (k : J) (p : columnSigns k) (i j : J) : Bool :=
  if h : j = k then false else p i ⟨j,h⟩

def normalizeSigns (k : J) (s : J → J → Bool) : columnSigns k :=
  fun i j => ((s k k != s i k) != s j.1 k) != s i j.1

omit [Fintype J] in
theorem column_polarity (k : J) (s : J → J → Bool) (i j : J) :
    polarity (fillColumn k (normalizeSigns k s) i j) =
      polarity (s k k) * polarity (s i k) * polarity (s j k) * polarity (s i j) := by
  by_cases he : j = k
  · subst j
    simp [fillColumn]
    cases s k k <;> cases s i k <;> norm_num [polarity]
  · simp only [fillColumn,he,dite_false,normalizeSigns,polarity_mul]

theorem normalized_eigenvector (k : J) (A : Mat J J) (s : J → J → Bool)
    {u : ℝ} {v : J → ℝ} (hv : v ≠ 0) (he : signedRadii A s *ᵥ v = u • v) :
    ∃ w : J → ℝ, w ≠ 0 ∧ signedRadii A (fillColumn k (normalizeSigns k s)) *ᵥ w =
      (polarity (s k k) * u) • w := by
  let w := fun i => polarity (s i k) * v i
  refine ⟨w,?_,?_⟩
  · intro h
    apply hv; funext i
    have hi : polarity (s i k) * v i = 0 := congrFun h i
    exact (mul_eq_zero.mp hi).resolve_left
      (by cases s i k <;> norm_num [polarity])
  funext i
  have hh := congrFun he i
  simp only [signedRadii,mulVec,dotProduct,of_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
  calc
    _ = (polarity (s k k) * polarity (s i k)) *
        ∑ j, polarity (s i j) * radius (A i j) * v j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [column_polarity]
      unfold w
      linear_combination (polarity (s k k) * polarity (s i k) * polarity (s i j) *
        radius (A i j) * v j) * polarity_sq (s j k)
    _ = _ := by rw [hh]; unfold w; ring

theorem normalized_root (k : J) (A : Mat J J) (l : List J) (hl : l.Nodup)
    (hall : ∀ j, j ∈ l) {z : Point} (hz : z ∈ specP (applyM l A)) :
    ∃ (p : columnSigns k) (u : ℝ),
      (signedRadii A (fillColumn k p)).charpoly.IsRoot u ∧ |u| = radius z := by
  obtain ⟨s,v,hv,_,he⟩ := signed_eigenvector A l hl hall hz
  obtain ⟨w,hw,he'⟩ := normalized_eigenvector k A s hv he
  refine ⟨normalizeSigns k s,_,signed_charpoly hw he',?_⟩
  cases s k k <;> simp [polarity,abs_of_nonneg (radius_nonneg z)]

theorem column_count (k : J) :
    Fintype.card (columnSigns k) = 2^(Fintype.card J * (Fintype.card J - 1)) := by
  have h : Fintype.card {j : J // j ≠ k} = Fintype.card J - 1 := by
    rw [Fintype.card_subtype_compl (fun j => j = k)]
    simp
  unfold columnSigns
  rw [Fintype.card_fun,Fintype.card_fun,h,Fintype.card_bool,← pow_mul,Nat.mul_comm]

open scoped Classical in
def signedTest (k : J) (A : Mat J J) (p : columnSigns k × Sign) : Finset Point :=
  (signedRadii A (fillColumn k p.1)).charpoly.roots.toFinset.image (fun u => branch p.2 |u|)

open scoped Classical in
def signedCandidates (k : J) (A : Mat J J) : Finset Point :=
  Finset.univ.biUnion (signedTest k A)

theorem signed_candidates_cover (k : J) (A : Mat J J) (l : List J) (hl : l.Nodup)
    (hall : ∀ j, j ∈ l) : specP (applyM l A) ⊆ ↑(signedCandidates k A) := by
  classical
  intro z hz
  obtain ⟨p,u,he,hu⟩ := normalized_root k A l hl hall hz
  apply Finset.mem_biUnion.mpr
  refine ⟨(p,label z),Finset.mem_univ _,Finset.mem_image.mpr ⟨u,?_,?_⟩⟩
  · exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (signedRadii A (fillColumn k p)).charpoly_monic.ne_zero).mpr he)
  · rw [hu]; exact point_rep z

theorem signed_test_bound (k : J) (A : Mat J J) (p : columnSigns k × Sign) :
    (signedTest k A p).card ≤ Fintype.card J := by
  classical
  let M := signedRadii A (fillColumn k p.1)
  calc
    _ ≤ M.charpoly.roots.toFinset.card := Finset.card_image_le
    _ ≤ M.charpoly.roots.card := Multiset.toFinset_card_le _
    _ ≤ M.charpoly.natDegree := Polynomial.card_roots' _
    _ = Fintype.card J := M.charpoly_natDegree_eq_dim

theorem signed_candidates_bound (k : J) (A : Mat J J) :
    (signedCandidates k A).card ≤ 3 * Fintype.card J * 2^(Fintype.card J * (Fintype.card J - 1)) := by
  classical
  calc
    _ ≤ ∑ p : columnSigns k × Sign, (signedTest k A p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : columnSigns k × Sign, Fintype.card J := Finset.sum_le_sum
      fun p _ => signed_test_bound k A p
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,column_count,sign_count,smul_eq_mul]
      ring

theorem finite_spectrum (A : Mat J J) (l : List J) (hl : l.Nodup) (hall : ∀ j, j ∈ l) :
    (specP (applyM l A)).Finite ∧
      (specP (applyM l A)).ncard ≤ 3 * Fintype.card J * 2^(Fintype.card J * (Fintype.card J - 1)) := by
  cases isEmpty_or_nonempty J with
  | inl h =>
    have he : specP (applyM l A) = ∅ := by
      ext z
      constructor
      · rintro ⟨v,hv,_⟩; exact (hv (funext fun i => isEmptyElim i)).elim
      · simp
    simp [he]
  | inr h =>
    obtain ⟨k⟩ := h
    have he := signed_candidates_cover k A l hl hall
    exact ⟨(signedCandidates k A).finite_toSet.subset he,(Set.ncard_le_ncard he).trans
      ((Set.ncard_coe_finset _).le.trans (signed_candidates_bound k A))⟩

end Tripod
