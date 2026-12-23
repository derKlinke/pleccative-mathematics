module
public import Tripod.Analysis.Itineraries

/-! Realization of admissible itineraries by zeros of the ordered exponential. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point Set Filter Topology

def incoming (k : ℕ) : Sign := ((k+2 : ℕ) : Sign)
def orderedPrefix (t : ℝ) (k : ℕ) := partials (term (branch 1 t)) (k+2)
def retains (t : ℝ) (k : ℕ) := decide (taylorSize t (k+2) < radius (orderedPrefix t k))

variable {t : ℝ} {c : Itinerary}

theorem incoming_step (k : ℕ) : incoming (k+1) = incoming k + 1 := by
  simp [incoming,Nat.add_right_comm k 1 2]

theorem initial_prefix (ht : t ∈ Ioo (0:ℝ) 1) :
    orderedPrefix t 0 = ray 0 (1-t) (sub_pos.mpr ht.2) := by
  have h := ht.1
  have e := ht.2
  norm_num [orderedPrefix,partials,branch_pos _ h,term,power_ray,times,plus,
    Nat.factorial,e]

theorem incoming_term (ht : 0 < t) (k : ℕ) :
    term (branch 1 t) (k+2) = ray (incoming k) (taylorSize t (k+2)) (taylor_pos ht _) := by
  simp [branch_pos _ ht,term,power_ray,times,incoming,taylorSize,div_eq_mul_inv,mul_comm]

theorem prefix_step (ht : 0 < t) (k : ℕ) :
    orderedPrefix t (k+1) = orderedPrefix t k ⊕ₚ
      ray (incoming k) (taylorSize t (k+2)) (taylor_pos ht _) := by
  rw [← incoming_term ht]
  exact partials.eq_2 _ _

theorem ordered_tail_bound (ht : 0 < t) (k : ℕ) :
    d (orderedPrefix t k) (expP (branch 1 t)) ≤ taylorTail t (k+2) := by
  have h := exp_error (branch 1 t) (k+2)
  simp_rw [term_size,radius_branch _ ht.le] at h
  change dist (orderedPrefix t k) (expP (branch 1 t)) +
    (∑ i ∈ Finset.range (k+2), taylorSize t i) ≤ Real.exp t at h
  rw [← taylor_tail_exp t (k+2)] at h
  exact (add_le_add_iff_left _).mp ((add_comm _ _).le.trans h)

theorem realized_prefix (hc : admissible c) (k : ℕ) :
    ∃ i, orderedPrefix (codeRoot c) k =
      ray i (codeRadius c (codeRoot c) k)
        (codeRadius_pos c ⟨(codeRoot_mem c).1,(codeRoot_mem c).2.le⟩ k) ∧
      i ≠ incoming k ∧ (c k = true → i+1 = incoming k) := by
  have ht := codeRoot_mem c
  have hpos := codeRadius_pos c (t := codeRoot c) ⟨ht.1,ht.2.le⟩
  induction k with
  | zero =>
    refine ⟨0,?_,by decide,by simp [hc.1]⟩
    rw [initial_prefix ht]
    simp [codeRoot_initial]
  | succ k ih =>
    obtain ⟨i,hi,he,hj⟩ := ih
    rw [prefix_step ht.1,hi,incoming_step]
    have e := codeRadius_succ c ht.1.le k
    cases h : c k with
    | false =>
      simp only [h,stepSign,Bool.false_eq_true,ite_false,neg_mul,one_mul] at e
      have hlt : codeRadius c (codeRoot c) k < taylorSize (codeRoot c) (k+2) := by
        linarith [hpos (k+1)]
      refine ⟨incoming k,?_,by simp,fun _ => rfl⟩
      simp only [plus,he,ite_false,not_lt.mpr hlt.le,dite_false,hlt,dite_true,ray.injEq]
      exact ⟨trivial,by linarith⟩
    | true =>
      simp only [h,stepSign,ite_true,one_mul] at e
      have hlt : taylorSize (codeRoot c) (k+2) < codeRadius c (codeRoot c) k := by
        linarith [hpos (k+1)]
      have hi' : i ≠ incoming k + 1 := by
        rw [← hj h]
        exact (show ∀ i : Sign, i ≠ i+1+1 by decide) i
      refine ⟨i,?_,hi',by simp [hc.2 k h]⟩
      simp only [plus,he,ite_false,hlt,dite_true,ray.injEq]
      exact ⟨trivial,by linarith⟩

theorem realized_radius (hc : admissible c) (k : ℕ) :
    radius (orderedPrefix (codeRoot c) k) = codeRadius c (codeRoot c) k := by
  obtain ⟨i,he,_⟩ := realized_prefix hc k
  rw [he]; rfl

theorem codeRoot_zero (hc : admissible c) : expP (branch 1 (codeRoot c)) = O := by
  have ht := (codeRoot_mem c).1
  have h := (taylor_tail_limit (codeRoot c)).comp (tendsto_add_atTop_nat 2)
  apply (rad_zero _).mp
  refine le_antisymm ?_ (radius_nonneg _)
  rw [radius_dist,← zero_add (0:ℝ)]
  apply ge_of_tendsto (h.add h)
  refine Eventually.of_forall fun k => ?_
  let x := orderedPrefix (codeRoot c) k
  refine (dist_triangle _ x _).trans (add_le_add ?_ ?_)
  · rw [dist_comm]; exact ordered_tail_bound ht k
  · rw [← radius_dist]
    unfold x
    rw [realized_radius hc k]
    exact (le_abs_self _).trans (codeRadius_abs c ht.le k)

theorem recover_code (hc : admissible c) : retains (codeRoot c) = c := by
  have ht := codeRoot_mem c
  funext k
  have e := codeRadius_succ c ht.1.le k
  have hp := codeRadius_pos c (t := codeRoot c) ⟨ht.1,ht.2.le⟩ (k+1)
  rw [retains,realized_radius hc k,e]
  cases c k <;> simp [stepSign,hp,hp.le]

theorem codeRoot_injective : InjOn codeRoot {c : Itinerary | admissible c} := by
  intro c hc d hd e
  exact (recover_code hc).symm.trans ((congrArg retains e).trans (recover_code hd))

/-- The zeros in the open unit interval of a ray. -/
def unitZeros (i : Sign) := {t : ℝ | t ∈ Ioo 0 1 ∧ expP (branch i t) = O}

theorem unitZeros_symmetry : unitZeros 2 = unitZeros 1 := by
  ext t
  simp only [unitZeros,mem_ofPred_eq]
  by_cases ht : t ∈ Ioo (0:ℝ) 1
  · have he : starP (branch 1 t) = branch 2 t := by
      simp [branch_pos _ ht.1,starP,show -(1:Sign) = 2 by decide]
    rw [← he,← star_exp]
    constructor
    · rintro ⟨_,h⟩
      exact ⟨ht,by simpa only [star_twice,show starP O = O from rfl] using congrArg starP h⟩
    · rintro ⟨_,h⟩; exact ⟨ht,by rw [h]; rfl⟩
  · simp [ht]

theorem unitZeros_positive : unitZeros 0 = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro t ⟨ht,h⟩
  rw [branch_pos 0 ht.1,pos_exp ht.1] at h
  contradiction

open scoped Classical in
def spacedCode (s : Set ℕ) : Itinerary :=
  fun k => if k % 2 = 1 then decide (k / 2 ∈ s) else false

theorem spaced_admissible (s : Set ℕ) : admissible (spacedCode s) := by
  refine ⟨by simp [spacedCode],?_⟩
  intro k h
  have hk : k % 2 = 1 := by
    by_contra he
    simp [spacedCode,he] at h
  simp [spacedCode,show (k+1)%2 ≠ 1 by omega]

theorem spaced_injective : Function.Injective spacedCode := by
  intro s t h
  ext k
  have e := congrFun h (2*k+1)
  simpa [spacedCode,show (2*k+1) % 2 = 1 by omega,show (2*k+1)/2 = k by omega] using e

def zeroEmbedding (s : Set ℕ) : unitZeros 1 :=
  ⟨codeRoot (spacedCode s),codeRoot_mem _,codeRoot_zero (spaced_admissible s)⟩

theorem zeroEmbedding_injective : Function.Injective zeroEmbedding := by
  intro s t e
  apply spaced_injective
  exact codeRoot_injective (spaced_admissible s) (spaced_admissible t) (congrArg Subtype.val e)

theorem unitZeros_uncountable : ¬(unitZeros 1).Countable := by
  intro h
  obtain ⟨f,hf⟩ := Set.countable_iff_exists_injective.mp h
  exact Function.cantor_injective (f ∘ zeroEmbedding) (hf.comp zeroEmbedding_injective)

end Tripod
