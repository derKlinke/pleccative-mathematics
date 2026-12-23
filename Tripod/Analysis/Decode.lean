module
public import Tripod.Analysis.ZeroSet
public import Mathlib.Analysis.Real.Cardinality

/-! Decoding a zero recovers an admissible itinerary, proving that the
coding describes the entire zero set on the open unit segment. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point Set Filter Topology

variable {t : ℝ}

theorem zero_radius_bound (h : t ∈ unitZeros 1) (k : ℕ) :
    radius (orderedPrefix t k) ≤ taylorTail t (k+2) := by
  have e := ordered_tail_bound h.1.1 k
  rw [h.2] at e
  rw [radius_dist]
  exact e

theorem zero_next_small (h : t ∈ unitZeros 1) (k : ℕ) :
    radius (orderedPrefix t (k+1)) < taylorSize t (k+2) := by
  have ht := h.1
  exact (zero_radius_bound h _).trans_lt
    ((taylor_tail_half (n := k+2) ⟨ht.1.le,ht.2.le⟩ (by omega)).trans_lt
      (half_lt_self (taylor_pos ht.1 _)))

theorem zero_off_ray (h : t ∈ unitZeros 1) (k : ℕ) :
    orderedPrefix t k ≠ O ∧ label (orderedPrefix t k) ≠ incoming k := by
  have e := zero_next_small h k
  rw [prefix_step h.1.1 k] at e
  cases p : orderedPrefix t k with
  | O => rw [p,O_plus] at e; exact (lt_irrefl _ e).elim
  | ray i r hr =>
    refine ⟨by simp,?_⟩
    intro hi
    change i = incoming k at hi
    rw [p,hi] at e
    simp [plus,radius] at e
    linarith

theorem zero_no_tie (h : t ∈ unitZeros 1) (k : ℕ) :
    radius (orderedPrefix t k) ≠ taylorSize t (k+2) := by
  intro ht
  obtain ⟨hn,he⟩ := zero_off_ray h k
  apply (zero_off_ray h (k+1)).1
  rw [prefix_step h.1.1 k]
  cases p : orderedPrefix t k with
  | O => contradiction
  | ray i r hr =>
    rw [p] at ht he
    change r = _ at ht
    change i ≠ _ at he
    subst r
    exact cancel _ he

theorem zero_recursion (h : t ∈ unitZeros 1) (k : ℕ) :
    radius (orderedPrefix t k) = taylorSize t (k+2) +
      stepSign (retains t k) * radius (orderedPrefix t (k+1)) ∧
    (retains t k = true → label (orderedPrefix t (k+1)) = label (orderedPrefix t k)) := by
  obtain ⟨hn,he⟩ := zero_off_ray h k
  have hne := zero_no_tie h k
  rw [prefix_step h.1.1 k]
  unfold retains
  cases p : orderedPrefix t k with
  | O => contradiction
  | ray i r hr =>
    rw [p] at he hne
    change i ≠ _ at he
    change r ≠ _ at hne
    rcases lt_or_gt_of_ne hne with e|e
    · simp [plus,label,radius,stepSign,he,e,not_lt.mpr e.le]
    · simp [plus,label,radius,stepSign,he,e]

theorem decoded_admissible (h : t ∈ unitZeros 1) : admissible (retains t) := by
  constructor
  · apply Bool.eq_false_of_not_eq_true
    intro e
    have he := (zero_recursion h 0).2 e
    rw [initial_prefix h.1] at he
    exact (zero_off_ray h 1).2 (he.trans (show (0 : Sign) = incoming 1 by decide))
  intro k e
  apply Bool.eq_false_of_not_eq_true
  intro f
  have he := (zero_recursion h k).2 e
  have hf := (zero_recursion h (k+1)).2 f
  have h0 := (zero_off_ray h k).2
  have h1 := (zero_off_ray h (k+1)).2
  have h2 := (zero_off_ray h (k+1+1)).2
  rw [he,incoming_step] at h1
  rw [hf,he,incoming_step,incoming_step] at h2
  exact (show ∀ i j : Sign, i ≠ j → i ≠ j+1 → i ≠ j+1+1 → False by decide) _ _ h0 h1 h2

theorem radius_difference (h : t ∈ unitZeros 1) (k : ℕ) :
    |radius (orderedPrefix t 0) - codeRadius (retains t) t 0| =
    |radius (orderedPrefix t k) - codeRadius (retains t) t k| := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ih,(zero_recursion h k).1,codeRadius_succ _ h.1.1.le k,add_sub_add_left_eq_sub,
      ← mul_sub,abs_mul,stepSign_abs,one_mul]

theorem decode_zero (h : t ∈ unitZeros 1) : codeRoot (retains t) = t := by
  have hl := (taylor_tail_limit t).comp (tendsto_add_atTop_nat 2)
  have he : |radius (orderedPrefix t 0) - codeRadius (retains t) t 0| ≤ 0+0 := by
    apply ge_of_tendsto (hl.add hl)
    refine Eventually.of_forall fun k => ?_
    rw [radius_difference h k]
    refine (abs_sub _ _).trans (add_le_add ?_ (codeRadius_abs _ h.1.1.le _))
    rw [abs_of_nonneg (radius_nonneg _)]
    exact zero_radius_bound h _
  rw [add_zero,abs_nonpos_iff,sub_eq_zero,initial_prefix h.1,codeRadius,codeSign,one_mul] at he
  apply Eq.symm
  apply codeRoot_unique _ h.1
  rw [codeValue,← he,radius]
  ring

theorem unitZeros_image :
    unitZeros 1 = codeRoot '' {c : Itinerary | admissible c} := by
  ext t
  constructor
  · intro h; exact ⟨retains t,decoded_admissible h,decode_zero h⟩
  · rintro ⟨c,hc,rfl⟩; exact ⟨codeRoot_mem _,codeRoot_zero hc⟩

theorem zero_bijection : BijOn codeRoot {c : Itinerary | admissible c} (unitZeros 1) :=
  ⟨fun c hc => ⟨codeRoot_mem c,codeRoot_zero hc⟩,codeRoot_injective,unitZeros_image.subset⟩

theorem zero_cardinality : Cardinal.mk (unitZeros 1) = Cardinal.mk ℝ := by
  refine le_antisymm (Cardinal.mk_subtype_le _) ?_
  have h := Cardinal.mk_le_of_injective zeroEmbedding_injective
  rw [Cardinal.mk_set,Cardinal.mk_nat] at h
  rw [Cardinal.mk_real]
  exact h

end Tripod
