module
public import Tripod.Algebra.SpectrumBound

/-! Exact sign tests and existence of an eigenvalue in dimension two. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point Set

variable {A : M₂} {z : Point}

theorem row_solve (a b y : Point) (hb : b ≠ O) : ∃ x, a ⊕ₚ (b ⊗ₚ x) = y := by
  have hs : (diff y a).Nonempty := by
    rcases one_or_two y a with ⟨w,hw⟩ | ⟨w,v,_,hw⟩
    · exact ⟨w,by simp [hw]⟩
    · exact ⟨w,by simp [hw]⟩
  obtain ⟨w,hw⟩ := hs
  obtain ⟨x,e,_⟩ := unique_division w b hb
  exact ⟨x,by rw [times_comm b,e]; exact hw⟩

theorem triangular_spectrum (hp : crossSize A = 0) :
    specP (mult₂ A) = {A false false,A true true} := by
  refine Subset.antisymm (spectrum_triangular hp) ?_
  simp only [crossSize,mul_eq_zero,rad_zero] at hp
  intro z hz
  rw [eigen_two_iff]
  rcases hz with e | e
  · have ez : z = A false false := e
    subst z
    by_cases hc : A true false = O
    · exact ⟨unit,O,Or.inl (by simp [unit]),by simp,by simp [hc]⟩
    obtain ⟨x,hx⟩ := row_solve (A true true) (A true false) (A false false) hc
    exact ⟨x,unit,Or.inr (by simp [unit]),by simp [hp.resolve_right hc],
      by simpa only [times_unit,plus_comm (A true true)] using hx⟩
  · have ez : z = A true true := e
    subst z
    by_cases hb : A false true = O
    · exact ⟨O,unit,Or.inr (by simp [unit]),by simp [hb],by simp⟩
    obtain ⟨y,hy⟩ := row_solve (A false false) (A false true) (A true true) hb
    exact ⟨unit,y,Or.inl (by simp [unit]),by simpa only [times_unit] using hy,
      by simp [hp.resolve_left hb]⟩

/-- The possible signs of both gaps as the relative input label varies. -/
theorem gap_labels (k b c : Sign) {x y : ℝ} (h : x*y ≠ 0)
    (hu : 0 < x → 0 < y → k+k = b+c) (hm : x*y < 0 → k+k ≠ b+c) :
    ∃ t : Sign, (0 < x ↔ k-t = b) ∧ (0 < y ↔ k+t = c) := by
  have f : ∀ k b c : Sign,
      (k+k = b+c → ∃ t, k-t = b ∧ k+t = c) ∧
      (k+k ≠ b+c → ∃ t, k-t = b ∧ k+t ≠ c) ∧
      (k+k ≠ b+c → ∃ t, k-t ≠ b ∧ k+t = c) ∧
      (∃ t, k-t ≠ b ∧ k+t ≠ c) := by decide
  obtain ⟨pp,pn,np,nn⟩ := f k b c
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul h) with hx|hx <;>
    rcases lt_or_gt_of_ne (right_ne_zero_of_mul h) with hy|hy
  · simpa [not_lt.mpr hx.le,not_lt.mpr hy.le] using nn
  · simpa [not_lt.mpr hx.le,hy] using np (hm (mul_neg_of_neg_of_pos hx hy))
  · simpa [hx,not_lt.mpr hy.le] using pn (hm (mul_neg_of_pos_of_neg hx hy))
  · simpa [hx,hy] using pp (hu hx hy)

theorem match_gap {x : ℝ} {b : Point} {i : Sign} (h : 0 < x ↔ i = label b) (hx : x ≠ 0) :
    fold i b = x / |x| * radius b := by
  rcases lt_or_gt_of_ne hx with e|e
  · rw [fold_off (mt h.mpr (not_lt.mpr e.le)),abs_of_neg e,div_neg,div_self hx]
    ring
  · rw [h.mp e,fold_label,abs_of_pos e,div_self hx,one_mul]

theorem gap_sufficient (A : M₂) (k : Sign) {u : ℝ} (hu : 0 < u)
    (hp : 0 < crossSize A)
    (he : |(u - fold k (A false false)) * (u - fold k (A true true))| = crossSize A)
    (ht : 0 < u - fold k (A false false) → 0 < u - fold k (A true true) → aligned A k)
    (hm : (u - fold k (A false false)) * (u - fold k (A true true)) < 0 → ¬ aligned A k) :
    ray k u hu ∈ specP (mult₂ A) := by
  let x := u - fold k (A false false)
  let y := u - fold k (A true true)
  have h : x*y ≠ 0 := abs_pos.mp (he.symm ▸ hp)
  obtain ⟨t,h₁,h₂⟩ := gap_labels k _ _ h ht hm
  have hx := left_ne_zero_of_mul h
  have hy := right_ne_zero_of_mul h
  have hb := match_gap h₁ hx
  have hc := match_gap h₂ hy
  rw [spectral_reduction]
  right
  refine ⟨t,(positive_test _ _).mpr ⟨(block_polynomial _ _).mpr ?_, Or.inl ?_⟩⟩
  · change x*y = fold (k-t) (A false true) * fold (k+t) (A true false)
    calc
      _ = x*y / |x*y| * |x*y| := (div_mul_cancel₀ _ (abs_ne_zero.mpr h)).symm
      _ = _ := by
        have he' : |x*y| = radius (A false true) * radius (A true false) := he
        rw [hb,hc,abs_mul]
        rw [abs_mul] at he'
        conv => lhs; rhs; rw [he']
        rw [← div_mul_div_comm]
        ring
  · change 0 < x * fold (k-t) (A false true)
    have hp' : 0 < radius (A false true) := by
      by_contra! hle
      have hz := le_antisymm hle (radius_nonneg _)
      simp [crossSize,hz] at hp
    rw [hb,← mul_assoc,← mul_div_assoc]
    exact mul_pos (div_pos (mul_self_pos.mpr hx) (abs_pos.mpr hx)) hp'

theorem gap_criterion (A : M₂) (hp : 0 < crossSize A) (z : Point) (hz : z ≠ O) :
    z ∈ specP (mult₂ A) ↔
      |leftGap A z * rightGap A z| = crossSize A ∧
      (0 < leftGap A z → 0 < rightGap A z → aligned A (label z)) ∧
      (leftGap A z * rightGap A z < 0 → ¬ aligned A (label z)) := by
  constructor
  · intro h
    exact ⟨spectral_product h,fun hx hy => upper_aligned hp ⟨h,hz,hx,hy⟩,
      fun he => mixed_unaligned hp ⟨h,hz,he⟩⟩
  · rintro ⟨he,ht,hm⟩
    cases z with
    | O => contradiction
    | ray k u hu => exact gap_sufficient A k hu hp he ht hm

/-- A root above both diagonal entries, found by bracketing. -/
theorem upper_quadratic {x y p : ℝ} (hp : 0 < p) (hd : x*y < p) :
    ∃ u, 0 < u ∧ x < u ∧ y < u ∧ (u-x)*(u-y) = p := by
  let l := max 0 (max x y)
  let r := l + p + 1
  let f := fun u => (u-x)*(u-y)
  have hl0 : 0 ≤ l := le_max_left _ _
  have hlx : x ≤ l := (le_max_left x y).trans (le_max_right _ _)
  have hly : y ≤ l := (le_max_right x y).trans (le_max_right _ _)
  have hfl : f l < p := by
    unfold f l
    simp only [max_def]
    split_ifs <;> linarith
  have hfr : p ≤ f r := by
    have hrx : p < r - x := by unfold r; linarith
    have hry : 1 < r - y := by unfold r; linarith
    unfold f
    nlinarith
  have hc : Continuous f :=
    (continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)
  have hle : l ≤ r := by unfold r; linarith
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc hle hc.continuousOn
    (show p ∈ Icc (f l) (f r) from ⟨hfl.le,hfr⟩)
  have hlu : l < u := lt_of_le_of_ne hu.1 (by intro h; rw [h,e] at hfl; exact lt_irrefl _ hfl)
  exact ⟨u,hl0.trans_lt hlu,hlx.trans_lt hlu,hly.trans_lt hlu,e⟩

theorem lower_quadratic {x y p : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : 0 < p)
    (hd : p < x*y) :
    ∃ u, 0 < u ∧ u < x ∧ u < y ∧ (u-x)*(u-y) = p := by
  let f := fun u => (u-x)*(u-y)
  have h : f (min x y) = 0 := by unfold f; simp only [min_def]; split <;> ring
  have h0 : p < f 0 := by unfold f; linarith
  have hc : Continuous f :=
    (continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc' (le_min hx.le hy.le) hc.continuousOn
    (show p ∈ Icc (f (min x y)) (f 0) from ⟨h.trans_le hp.le,h0.le⟩)
  have hu' := lt_of_le_of_ne hu.1 (fun he => h0.ne (he ▸ e.symm))
  have hl : u < min x y := lt_of_le_of_ne hu.2 (fun he => by rw [he,h] at e; exact hp.ne e)
  exact ⟨u,hu',(lt_min_iff.mp hl).1,(lt_min_iff.mp hl).2,e⟩

theorem mixed_quadratic {x y p : ℝ} (hp : 0 < p) (hd : x*y < -p) (hs : 0 < x ∨ 0 < y) :
    ∃ u, 0 < u ∧ (u-x)*(u-y) = -p := by
  let f := fun u => (u-x)*(u-y)
  have h : f (max x y) = 0 := by unfold f; simp only [max_def]; split <;> ring
  have h0 : f 0 < -p := by unfold f; linarith
  have hc : Continuous f :=
    (continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc (lt_max_iff.mpr hs).le hc.continuousOn
    (show -p ∈ Icc (f 0) (f (max x y)) from ⟨h0.le,by rw [h]; linarith⟩)
  exact ⟨u,lt_of_le_of_ne hu.1 (fun he => h0.ne (he ▸ e)),e⟩

theorem upper_exists (hp : 0 < crossSize A) (hd : detR A < 0) :
    (upperSpectrum A).Nonempty := by
  obtain ⟨k,hk⟩ : ∃ k, aligned A k := by
    have e : ∀ a : Sign, ∃ k, k+k = a := by decide
    exact e _
  have ht : fold k (A false false) * fold k (A true true) < crossSize A := by
    apply lt_of_le_of_lt (le_abs_self _)
    rw [abs_mul,fold_abs,fold_abs]
    rw [detR_formula] at hd
    exact sub_neg.mp hd
  obtain ⟨u,hu,hx,hy,e⟩ := upper_quadratic hp ht
  refine ⟨ray k u hu,gap_sufficient A k hu hp ?_ (fun _ _ => hk) ?_,by simp,
    sub_pos.mpr hx,sub_pos.mpr hy⟩
  · rw [e,abs_of_pos hp]
  · rw [e]; intro h; exact (not_lt.mpr hp.le h).elim

theorem lower_exists (hp : 0 < crossSize A) (hd : 0 < detR A)
    (he : label (A false false) = label (A true true)) :
    (lowerSpectrum A).Nonempty := by
  let k := label (A false false)
  have hx : fold k (A false false) = radius (A false false) := fold_label _
  have hy : fold k (A true true) = radius (A true true) := by unfold k; rw [he,fold_label]
  have ht : crossSize A < fold k (A false false) * fold k (A true true) := by
    rw [hx,hy]
    rw [detR_formula] at hd
    exact sub_pos.mp hd
  have hl : 0 < fold k (A false false) := by
    by_contra! h
    nlinarith [radius_nonneg (A true true)]
  have hr : 0 < fold k (A true true) := by
    by_contra! h
    nlinarith
  obtain ⟨u,hu,ha,hb,e⟩ := lower_quadratic hl hr hp ht
  refine ⟨ray k u hu,gap_sufficient A k hu hp ?_ ?_ ?_,Or.inr
    ⟨sub_neg.mpr ha,sub_neg.mpr hb⟩⟩
  · rw [e,abs_of_pos hp]
  · intro h; linarith
  · rw [e]; intro h; exact (not_lt.mpr hp.le h).elim

theorem mixed_exists (hp : 0 < crossSize A) (hd : 0 < detR A)
    (he : label (A false false) ≠ label (A true true)) :
    (mixedSpectrum A).Nonempty := by
  have hs : ∃ k : Sign, (k = label (A false false) ∨ k = label (A true true)) ∧ ¬ aligned A k := by
    by_cases h : aligned A (label (A false false))
    · refine ⟨label (A true true),Or.inr rfl,fun h' => he ?_⟩
      exact (show ∀ i j : Sign, i+i = j+j → i = j by decide) _ _ (h.trans h'.symm)
    · exact ⟨label (A false false),Or.inl rfl,h⟩
  obtain ⟨k,hk,hka⟩ := hs
  have ht : fold k (A false false) * fold k (A true true) < -crossSize A := by
    rw [detR_formula] at hd
    unfold crossSize
    rcases hk with e|e
    · rw [e,fold_label,fold_off he]; linarith
    · rw [e,fold_label,fold_off he.symm]; linarith
  have hpos : 0 < fold k (A false false) ∨ 0 < fold k (A true true) := by
    by_contra! h; nlinarith [mul_nonneg_of_nonpos_of_nonpos h.1 h.2]
  obtain ⟨u,hu,e⟩ := mixed_quadratic hp ht hpos
  refine ⟨ray k u hu,gap_sufficient A k hu hp ?_ ?_ (fun _ => hka),by simp,?_⟩
  · rw [e,abs_neg,abs_of_pos hp]
  · intro h₁ h₂
    linarith [mul_pos h₁ h₂]
  · exact e.trans_lt (neg_neg_of_pos hp)

theorem spectrum_nonempty (A : M₂) : (specP (mult₂ A)).Nonempty := by
  have hn : 0 ≤ crossSize A := mul_nonneg (radius_nonneg _) (radius_nonneg _)
  rcases hn.eq_or_lt with h|hp
  · rw [triangular_spectrum h.symm]; exact ⟨_,Or.inl rfl⟩
  rcases lt_trichotomy (detR A) 0 with hd|hd|hd
  · obtain ⟨z,hz⟩ := upper_exists hp hd; exact ⟨z,hz.1⟩
  · exact ⟨O,(zero_eigen_iff A).mpr hd⟩
  by_cases he : label (A false false) = label (A true true)
  · obtain ⟨z,hz⟩ := lower_exists hp hd he; exact ⟨z,hz.1⟩
  obtain ⟨z,hz⟩ := mixed_exists hp hd he
  exact ⟨z,hz.1⟩

theorem spectrum_size (A : M₂) :
    1 ≤ (specP (mult₂ A)).ncard ∧ (specP (mult₂ A)).ncard ≤ 3 :=
  ⟨(ncard_pos (spectrum_finite A)).mpr (spectrum_nonempty A),spectrum_bound_three A⟩

theorem spectrum_all_sizes (n : ℕ) :
    (∃ A : M₂, (specP (mult₂ A)).ncard = n) ↔ 1 ≤ n ∧ n ≤ 3 := by
  constructor
  · rintro ⟨A,rfl⟩; exact spectrum_size A
  rintro ⟨lo,hi⟩
  have h : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl|rfl|rfl
  · exact ⟨mat2 O unit unit O,by rw [swap_unique,ncard_singleton]⟩
  · exact ⟨mat2 unit O O (U 1),by rw [diag_spectrum,ncard_pair (by simp [U,unit])]⟩
  · exact ⟨threeMatrix,spectrum_bound_sharp⟩

end Tripod
