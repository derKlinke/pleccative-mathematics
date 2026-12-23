module
public import Tripod.Algebra.SpectralGaps

/-! Each outer region contains at most one eigenvalue. The mixed region
gives at most two, with a compatibility condition when both outer
regions are occupied. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point Set

variable {A : M₂} {z w : Point}

theorem gap_equation_unique (he : label z = label w)
    (hp : leftGap A z * rightGap A z = leftGap A w * rightGap A w)
    (hq : leftGap A z + rightGap A w ≠ 0) : z = w := by
  have h : (radius z - radius w) * (leftGap A z + rightGap A w) = 0 := by
    unfold leftGap rightGap at hp ⊢
    rw [he] at hp ⊢
    linarith
  have hr := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hq)
  calc
    z = branch (label z) (radius z) := (point_rep _).symm
    _ = w := by rw [he,hr,point_rep]

theorem upper_product (hz : z ∈ upperSpectrum A) :
    leftGap A z * rightGap A z = crossSize A := by
  rw [← spectral_product hz.1,abs_of_pos (mul_pos hz.2.2.1 hz.2.2.2)]

theorem upper_bound (hp : 0 < crossSize A) : (upperSpectrum A).ncard ≤ 1 := by
  apply (ncard_le_one_iff (s := upperSpectrum A) ((spectrum_finite A).subset fun _ h => h.1)).mpr
  intro z w hz hw
  have e : ∀ i j : Sign, i+i = j+j → i = j := by decide
  have he := e _ _ ((upper_aligned hp hz).trans (upper_aligned hp hw).symm)
  exact gap_equation_unique he ((upper_product hz).trans (upper_product hw).symm)
    (add_pos hz.2.2.1 hw.2.2.2).ne'

theorem lower_nonzero (hz : z ∈ lowerSpectrum A) (h : z ≠ O) :
    label z = label (A false false) ∧ label z = label (A true true) ∧
    0 < detR A ∧ leftGap A z * rightGap A z = crossSize A := by
  obtain ⟨hx,hy⟩ := hz.2.resolve_left h
  have e := spectral_product hz.1
  rw [abs_of_pos (mul_pos_of_neg_of_neg hx hy)] at e
  unfold leftGap at hx
  unfold rightGap at hy
  have h0 := rad_pos h
  have hl := fold_pos_label (show 0 < fold (label z) (A false false) by linarith)
  have hr := fold_pos_label (show 0 < fold (label z) (A true true) by linarith)
  refine ⟨hl,hr,?_,e⟩
  have h1 : fold (label z) (A false false) = radius (A false false) := by rw [hl,fold_label]
  have h2 : fold (label z) (A true true) = radius (A true true) := by rw [hr,fold_label]
  rw [detR_formula,← h1,← h2]
  unfold leftGap rightGap crossSize at e
  nlinarith

theorem lower_bound (A : M₂) : (lowerSpectrum A).ncard ≤ 1 := by
  apply (ncard_le_one_iff (s := lowerSpectrum A) ((spectrum_finite A).subset fun _ h => h.1)).mpr
  intro z w hz hw
  by_cases ez : z = O
  · subst z
    by_contra e
    exact (lower_nonzero hw (Ne.symm e)).2.2.1.ne' ((zero_eigen_iff A).mp hz.1)
  by_cases ew : w = O
  · subst w
    exact ((lower_nonzero hz ez).2.2.1.ne' ((zero_eigen_iff A).mp hw.1)).elim
  obtain ⟨hzl,_,_,p⟩ := lower_nonzero hz ez
  obtain ⟨hwl,_,_,q⟩ := lower_nonzero hw ew
  exact gap_equation_unique (hzl.trans hwl.symm) (p.trans q.symm)
    (add_neg (hz.2.resolve_left ez).1 (hw.2.resolve_left ew).2).ne

theorem lower_det (hz : z ∈ lowerSpectrum A) : 0 ≤ detR A := by
  by_cases e : z = O
  · subst z; exact ((zero_eigen_iff A).mp hz.1).ge
  exact (lower_nonzero hz e).2.2.1.le

theorem mixed_product (hz : z ∈ mixedSpectrum A) :
    leftGap A z * rightGap A z = -crossSize A := by
  rw [← spectral_product hz.1,abs_of_neg hz.2.2,neg_neg]

theorem mixed_label (hz : z ∈ mixedSpectrum A) :
    label z = label (A false false) ∨ label z = label (A true true) := by
  have h := rad_pos hz.2.1
  rcases mul_neg_iff.mp hz.2.2 with h'|h'
  · right; apply fold_pos_label
    unfold rightGap at h'; linarith
  · left; apply fold_pos_label
    unfold leftGap at h'; linarith

theorem upper_label (hd : 0 ≤ detR A) (hz : z ∈ upperSpectrum A) :
    label z = label (A false false) ∨ label z = label (A true true) := by
  by_contra! h
  have e := upper_product hz
  rw [leftGap,rightGap,fold_off h.1,fold_off h.2,crossSize] at e
  rw [detR_formula] at hd
  nlinarith [rad_pos hz.2.1,radius_nonneg (A false false),radius_nonneg (A true true)]

theorem mixed_trace_pos (hd : detR A ≤ 0) (hz : z ∈ mixedSpectrum A) :
    0 < fold (label z) (A false false) + fold (label z) (A true true) := by
  have e := mixed_product hz
  have t := neg_le_abs (fold (label z) (A false false) * fold (label z) (A true true))
  rw [abs_mul,fold_abs,fold_abs] at t
  rw [detR_formula] at hd
  unfold leftGap rightGap crossSize at e
  by_contra! h
  nlinarith [rad_pos hz.2.1]

theorem mixed_single_label (hd : detR A ≤ 0) (hz : z ∈ mixedSpectrum A)
    (hw : w ∈ mixedSpectrum A) : label z = label w := by
  by_contra e
  linarith [mixed_trace_pos hd hz,mixed_trace_pos hd hw,
    fold_pair (A false false) e,fold_pair (A true true) e]

theorem mixed_unique (hd : 0 ≤ detR A) (hdiff : label (A false false) ≠ label (A true true))
    (hz : z ∈ mixedSpectrum A) (hw : w ∈ mixedSpectrum A)
    (he : label z = label w) : z = w := by
  have hf : fold (label z) (A false false) * fold (label z) (A true true) =
      -(radius (A false false) * radius (A true true)) := by
    rcases mixed_label hz with h|h
    · rw [h,fold_label,fold_off hdiff]; ring
    · rw [h,fold_label,fold_off hdiff.symm]; ring
  apply gap_equation_unique he ((mixed_product hz).trans (mixed_product hw).symm)
  intro h
  have e := mixed_product hz
  rw [detR_formula] at hd
  unfold leftGap rightGap crossSize at e
  unfold leftGap rightGap at h
  rw [← he] at h
  nlinarith [congrArg (fun u => u * radius z) h,mul_pos (rad_pos hz.2.1) (rad_pos hw.2.1)]

theorem mixed_ray_bound {k : Sign} (h : ∀ z ∈ mixedSpectrum A, label z = k) :
    (mixedSpectrum A).ncard ≤ 2 := by
  classical
  have he : mixedSpectrum A ⊆ ↑(testValues A (k,true)) := by
    intro z hz
    obtain rfl := (h z hz).symm
    have hp : (testBlock A (label z,true)).charpoly.IsRoot (radius z) := by
      rw [block_polynomial]
      simpa [leftGap,rightGap,crossSize,testBlock] using mixed_product hz
    exact Finset.mem_image.mpr ⟨radius z,Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (testBlock A (label z,true)).charpoly_monic.ne_zero).mpr hp),
      point_rep z⟩
  exact (ncard_le_ncard he).trans ((ncard_coe_finset _).le.trans (testValues_bound _ _))

theorem mixed_bound (A : M₂) : (mixedSpectrum A).ncard ≤ 2 := by
  by_cases hs : label (A false false) = label (A true true)
  · apply mixed_ray_bound (k := label (A true true))
    intro z hz
    exact (mixed_label hz).elim (fun e => e.trans hs) id
  rcases le_total 0 (detR A) with hd|hd
  · let t : Set Sign := {label (A false false),label (A true true)}
    have h : (mixedSpectrum A).ncard ≤ t.ncard :=
      ncard_le_ncard_of_injOn label (fun _ hz => mixed_label hz)
        (fun _ hz _ hw => mixed_unique hd hs hz hw) (by unfold t; exact Set.toFinite _)
    exact h.trans (by unfold t; exact (ncard_insert_le _ _).trans (by simp))
  rcases (mixedSpectrum A).eq_empty_or_nonempty with e|⟨z,hz⟩
  · simp [e]
  exact mixed_ray_bound (fun _ hw => mixed_single_label hd hw hz)

theorem mixed_outer_bound (hp : 0 < crossSize A) (hz : z ∈ upperSpectrum A)
    (hw : w ∈ lowerSpectrum A) : (mixedSpectrum A).ncard ≤ 1 := by
  have hd := lower_det hw
  apply (ncard_le_one_iff (s := mixedSpectrum A)
    ((spectrum_finite A).subset fun _ h => h.1)).mpr
  intro a b ha hb
  by_cases hs : label (A false false) = label (A true true)
  · have ez := (upper_label hd hz).elim (fun e => e.trans hs) id
    have ea := (mixed_label ha).elim (fun e => e.trans hs) id
    have h := upper_aligned hp hz
    rw [ez,← ea] at h
    exact (mixed_unaligned hp ha h).elim
  have e : w = O := by
    by_contra h
    obtain ⟨hl,hr,_⟩ := lower_nonzero hw h
    exact hs (hl.symm.trans hr)
  subst w
  have hd0 := (zero_eigen_iff A).mp hw.1
  exact mixed_unique hd hs ha hb (mixed_single_label hd0.le ha hb)

theorem spectrum_bound_three (A : M₂) : (specP (mult₂ A)).ncard ≤ 3 := by
  rcases (mul_nonneg (radius_nonneg (A false true))
      (radius_nonneg (A true false))).eq_or_lt with h|hp
  · have he := spectrum_triangular (A := A) h.symm
    apply (ncard_le_ncard he).trans
    exact (ncard_insert_le _ _).trans (by simp)
  rw [spectral_partition hp]
  apply (ncard_union_le _ _).trans
  have hu := upper_bound (A := A) hp
  have hl := lower_bound A
  have hm := mixed_bound A
  have u := ncard_union_le (upperSpectrum A) (lowerSpectrum A)
  rcases (upperSpectrum A).eq_empty_or_nonempty with e|⟨z,hz⟩
  · simp only [e,empty_union]; omega
  rcases (lowerSpectrum A).eq_empty_or_nonempty with e|⟨w,hw⟩
  · simp only [e,union_empty]; omega
  have := mixed_outer_bound hp hz hw
  omega

theorem spectrum_bound_sharp : (specP (mult₂ threeMatrix)).ncard = 3 := by
  rw [threeMatrix_spectrum,ncard_eq_three]
  exact ⟨unit,ray 0 4 (by norm_num),ray 0 5 (by norm_num),by norm_num [unit],
    by norm_num [unit],by norm_num,rfl⟩

end Tripod
