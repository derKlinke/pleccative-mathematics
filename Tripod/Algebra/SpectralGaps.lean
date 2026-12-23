module
public import Tripod.Algebra.SpectralReduction

/-! The two folded diagonal gaps separate three types of spectral points.
A candidate with both gaps positive fixes the sum of the off-diagonal
labels. A candidate with gaps of opposite signs excludes that sum. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point Set

def crossSize (A : M₂) := radius (A false true) * radius (A true false)

def leftGap (A : M₂) (z : Point) := radius z - fold (label z) (A false false)
def rightGap (A : M₂) (z : Point) := radius z - fold (label z) (A true true)

def aligned (A : M₂) (k : Sign) :=
  k+k = label (A false true) + label (A true false)

def upperSpectrum (A : M₂) := {z ∈ specP (mult₂ A) | z ≠ O ∧
  0 < leftGap A z ∧ 0 < rightGap A z}

def lowerSpectrum (A : M₂) := {z ∈ specP (mult₂ A) | z = O ∨
  (leftGap A z < 0 ∧ rightGap A z < 0)}

def mixedSpectrum (A : M₂) :=
  {z ∈ specP (mult₂ A) | z ≠ O ∧ leftGap A z * rightGap A z < 0}

variable {A : M₂} {z w : Point}

theorem spectral_product (hz : z ∈ specP (mult₂ A)) :
    |leftGap A z * rightGap A z| = crossSize A := by
  cases z with
  | O =>
    rw [zero_eigen_iff,detR_formula,sub_eq_zero] at hz
    simpa [leftGap,rightGap,crossSize,radius,abs_mul,fold_abs] using hz
  | ray k u hu => exact six_quadratics A k hu hz

theorem spectral_partition (hp : 0 < crossSize A) :
    specP (mult₂ A) = upperSpectrum A ∪ lowerSpectrum A ∪ mixedSpectrum A := by
  ext z
  simp only [upperSpectrum,lowerSpectrum,mixedSpectrum,mem_union,mem_ofPred_eq]
  constructor
  · intro hz
    by_cases e : z = O
    · exact Or.inl (Or.inr ⟨hz,Or.inl e⟩)
    have he : leftGap A z * rightGap A z ≠ 0 :=
      abs_pos.mp ((spectral_product hz).symm ▸ hp)
    rcases lt_or_gt_of_ne he with h | h
    · exact Or.inr ⟨hz,e,h⟩
    rcases mul_pos_iff.mp h with h|h
    · exact Or.inl (Or.inl ⟨hz,e,h⟩)
    · exact Or.inl (Or.inr ⟨hz,Or.inr h⟩)
  · tauto

theorem spectral_signs (hp : 0 < crossSize A) (hz : z ∈ specP (mult₂ A)) (he : z ≠ O) :
    ∃ t : Sign,
      (0 < leftGap A z ↔ label z - t = label (A false true)) ∧
      (0 < rightGap A z ↔ label z + t = label (A true false)) := by
  have hb : A false true ≠ O := by
    intro h; simp [crossSize,h,radius] at hp
  have hc : A true false ≠ O := by
    intro h; simp [crossSize,h,radius] at hp
  cases z with
  | O => contradiction
  | ray k u hu =>
    rcases (spectral_reduction A k hu).mp hz with (⟨h,_⟩ | ⟨h,_⟩) | ⟨t,ht⟩
    · exact (hc h).elim
    · exact (hb h).elim
    obtain ⟨s,hs,e,f⟩ := (positivePair_iff _ _).mp ht
    simp [signedBlock] at e f
    refine ⟨t,?_,?_⟩
    · change 0 < u - fold k (A false false) ↔ k - t = label (A false true)
      rw [show u - fold k (A false false) = fold (k-t) (A false true) * s by linarith,
        mul_pos_iff_of_pos_right hs]
      exact ⟨fold_pos_label,fun h => by rw [h,fold_label]; exact rad_pos hb⟩
    · change 0 < u - fold k (A true true) ↔ k + t = label (A true false)
      rw [← mul_pos_iff_of_pos_right hs,
        show (u - fold k (A true true)) * s = fold (k+t) (A true false) by linarith]
      exact ⟨fold_pos_label,fun h => by rw [h,fold_label]; exact rad_pos hc⟩

theorem upper_aligned (hp : 0 < crossSize A) (hz : z ∈ upperSpectrum A) :
    aligned A (label z) := by
  obtain ⟨t,hl,hr⟩ := spectral_signs hp hz.1 hz.2.1
  rw [aligned,← hl.mp hz.2.2.1,← hr.mp hz.2.2.2]
  abel

theorem mixed_unaligned (hp : 0 < crossSize A) (hz : z ∈ mixedSpectrum A) :
    ¬ aligned A (label z) := by
  obtain ⟨t,hl,hr⟩ := spectral_signs hp hz.1 hz.2.1
  intro ha
  have e : ∀ k t b c : Sign, k+k = b+c → (k-t = b ↔ k+t = c) := by decide
  have h := hl.trans ((e _ t _ _ ha).trans hr.symm)
  rcases mul_neg_iff.mp hz.2.2 with h'|h' <;> grind

theorem spectrum_triangular (hp : crossSize A = 0) :
    specP (mult₂ A) ⊆ {A false false,A true true} := by
  intro z hz
  have h := spectral_product hz
  rw [hp,abs_eq_zero,mul_eq_zero,leftGap,rightGap,sub_eq_zero,sub_eq_zero] at h
  have g (p : Point) (e : radius z = fold (label z) p) : z = p := by
    by_cases he : z = O
    · subst z; exact ((rad_zero p).mp (by rw [← fold_abs (label O),← e]; simp [radius])).symm
    have hl := fold_pos_label (show 0 < fold (label z) p by rw [← e]; exact rad_pos he)
    rw [hl,fold_label] at e
    calc
      z = branch (label z) (radius z) := (point_rep _).symm
      _ = p := by rw [hl,e,point_rep]
  exact h.imp (g _) (g _)

end Tripod
