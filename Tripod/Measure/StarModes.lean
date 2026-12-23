module
public import Tripod.Measure.StarSpectrum

/-! The multiplicity counts the independent edge functions, never the
extensions of those functions beyond the endpoints. -/
@[expose] public section
noncomputable section
namespace Tripod
open Real Set

abbrev EdgeFunctions (R : ℝ) := Sign → uIcc (0 : ℝ) R → ℝ

def starSolutions (R u : ℝ) : Set (EdgeFunctions R) :=
  {v | ∃ f : StarField R, f.boundary ∧ f.equation u ∧ ∀ i t, v i t = f.val i t}

def cosineModes (R w : ℝ) : ℝ →ₗ[ℝ] EdgeFunctions R where
  toFun a _ t := a * cos (w * t)
  map_add' _ _ := by funext; simp [add_mul]
  map_smul' _ _ := by funext; simp [mul_assoc]

def sineModes (R w : ℝ) : balanced →ₗ[ℝ] EdgeFunctions R where
  toFun b i t := b.val i * sin (w * t)
  map_add' _ _ := by funext; simp [add_mul]
  map_smul' _ _ := by funext; simp [mul_assoc]

theorem balanced_dimension : Module.finrank ℝ balanced = 2 := by
  have hs : Function.Surjective flux := by
    intro x
    refine ⟨fun _ => x/3,?_⟩
    change x/3+x/3+x/3=x
    ring
  have h := flux.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,
    Module.finrank_pi,ZMod.card] at h
  unfold balanced
  omega

variable {R w : ℝ}

theorem cosine_dimension (R w : ℝ) :
    Module.finrank ℝ (cosineModes R w).range = 1 := by
  have h : Function.Injective (cosineModes R w) := by
    intro a b e
    have he := congrFun (congrFun e 0) ⟨0,left_mem_uIcc⟩
    simpa [cosineModes] using he
  rw [LinearMap.finrank_range_of_inj h,Module.finrank_self]

theorem sine_dimension (hR : 0 < R) (hw : 0 < w) :
    Module.finrank ℝ (sineModes R w).range = 2 := by
  have h : Function.Injective (sineModes R w) := by
    intro b d e
    apply Subtype.ext
    have he : ∀ i t, t ∈ uIcc 0 R →
        profile 0 (b.val i) (w*t) = profile 0 (d.val i) (w*t) := by
      intro i t ht
      simpa [sineModes,profile] using congrFun (congrFun e i) ⟨t,ht⟩
    exact (star_coefficients_unique hR hw he).2
  rw [LinearMap.finrank_range_of_inj h,balanced_dimension]

theorem cosine_solutions (hR : 0 < R) (hw : 0 < w) (hc : cos (w*R) = 0) :
    starSolutions R (w^2) = (cosineModes R w).range := by
  have hs : sin (w*R) ≠ 0 := by
    intro h
    simpa [h,hc] using sin_sq_add_cos_sq (w*R)
  ext v
  constructor
  · rintro ⟨f,hb,he,hv⟩
    obtain ⟨b,hb',h⟩ := star_solution hR hw hb he
    have hz := ((wave_boundary hw _ _).mp hb').2.2.resolve_right hs
    refine ⟨f.centre,?_⟩
    funext i t
    rw [hv i t,h i t t.property,hz]
    simp [profile,cosineModes]
  · rintro ⟨a,rfl⟩
    exact ⟨oscillation R a w 0,
      (wave_boundary hw _ _).mpr ⟨balanced.zero_mem,.inr hc,.inl rfl⟩,
      oscillation_equation _ _ _ _, by intros; simp [cosineModes,oscillation,profile]⟩

theorem sine_solutions (hR : 0 < R) (hw : 0 < w) (hs : sin (w*R) = 0) :
    starSolutions R (w^2) = (sineModes R w).range := by
  have hc : cos (w*R) ≠ 0 := by
    intro h
    simpa [h,hs] using sin_sq_add_cos_sq (w*R)
  ext v
  constructor
  · rintro ⟨f,hb,he,hv⟩
    obtain ⟨b,hb',h⟩ := star_solution hR hw hb he
    have hm := (wave_boundary hw _ _).mp hb'
    refine ⟨⟨b,hm.1⟩,?_⟩
    funext i t
    rw [hv i t,h i t t.property]
    simp [profile,sineModes,hm.2.1.resolve_right hc]
  · rintro ⟨b,rfl⟩
    exact ⟨oscillation R 0 w b.val,balanced_mode b.property hs,
      oscillation_equation _ _ _ _, by intros; simp [sineModes,oscillation,profile]⟩

/-- For a positive index the eigenspace is the image of the cosine
or sine coefficient map, with dimension one or two respectively. -/
theorem star_multiplicity (hR : 0 < R) {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (Submodule.span ℝ (starSolutions R ((n * π / (2 * R))^2))) =
      if Even n then 2 else 1 := by
  have hw : 0 < (n:ℝ) * π / (2 * R) := by positivity
  split
  · next h =>
      have hs : sin (n * π / (2 * R) * R) = 0 := by
        obtain ⟨k,hk⟩ := h
        rw [hk,show (↑(k+k) : ℝ) * π / (2 * R) * R = k * π by
          push_cast; field_simp; ring,Real.sin_nat_mul_pi]
      rw [sine_solutions hR hw hs,Submodule.span_eq,sine_dimension hR hw]
  · next h =>
      have hc : cos (n * π / (2 * R) * R) = 0 := by
        obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp h
        rw [hk,show (↑(2*k+1) : ℝ) * π / (2 * R) * R = k * π + π/2 by
          push_cast; field_simp,cos_add_pi_div_two,Real.sin_nat_mul_pi,neg_zero]
      rw [cosine_solutions hR hw hc,Submodule.span_eq,cosine_dimension]

end Tripod
