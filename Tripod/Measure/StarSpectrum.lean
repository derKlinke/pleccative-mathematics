module
public import Tripod.Measure.Green

/-! The complete classical eigenvalue problem on a finite tripod with
Kirchhoff matching at the centre and Dirichlet conditions at the tips. -/
@[expose] public section
noncomputable section
namespace Tripod
open Real Set MeasureTheory

variable {R u w : ℝ} {f : StarField R}

/-- Functions on the closed edges count only through their restrictions.
A value outside the metric star cannot witness nontriviality. -/
def StarField.nontrivial (f : StarField R) : Prop :=
  ∃ i t, t ∈ uIcc 0 R ∧ f.val i t ≠ 0

def starEigenvalue (R u : ℝ) : Prop :=
  ∃ f : StarField R, f.nontrivial ∧ f.boundary ∧ f.equation u

theorem starPair_pos (hR : 0 < R) (hn : f.nontrivial) : 0 < starPair f f := by
  obtain ⟨i,t,ht,hx⟩ := hn
  rw [uIcc_of_le hR.le] at ht
  refine Finset.sum_pos' (fun j _ => intervalIntegral.integral_nonneg hR.le
    (fun _ _ => mul_self_nonneg _)) ⟨i,Finset.mem_univ i,?_⟩
  have hc : ContinuousOn (f.val i) (Icc 0 R) := by
    rw [← uIcc_of_le hR.le]
    exact fun s hs => (f.dval i s hs).continuousWithinAt
  exact intervalIntegral.integral_pos hR (hc.mul hc) (fun _ _ => mul_self_nonneg _)
    ⟨t,ht,mul_self_pos.mpr hx⟩

theorem edge_constant (hR : 0 < R) {g : ℝ → ℝ}
    (h : ∀ t ∈ uIcc 0 R, HasDerivWithinAt g 0 (uIcc 0 R) t)
    {t : ℝ} (ht : t ∈ uIcc 0 R) : g t = g 0 := by
  rw [uIcc_of_le hR.le] at h ht
  refine (convex_Icc (𝕜 := ℝ) 0 R).is_const_of_fderivWithin_eq_zero
    (fun s hs => (h s hs).differentiableWithinAt) ?_ ht (left_mem_Icc.mpr hR.le)
  intro s hs
  rw [(h s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hR s hs)]
  ext; simp

/-- A zero-frequency solution is affine on each closed edge. -/
theorem star_affine (hR : 0 < R) (he : f.equation 0)
    (i : Sign) {t : ℝ} (ht : t ∈ uIcc 0 R) :
    f.val i t = f.centre + f.first i 0 * t := by
  have hfirst : ∀ s ∈ uIcc 0 R, HasDerivWithinAt (f.first i) 0 (uIcc 0 R) s := by
    intro s hs
    have d := f.dfirst i s hs
    rwa [show f.second i s = 0 by simpa using he i s hs] at d
  have h : ∀ s ∈ uIcc 0 R, HasDerivWithinAt
      (fun x => f.val i x - f.first i 0 * x) 0 (uIcc 0 R) s := by
    intro s hs
    have d := (f.dval i s hs).sub (((hasDerivAt_id' s).const_mul
      (f.first i 0)).hasDerivWithinAt (s := uIcc 0 R))
    rw [edge_constant hR hfirst hs, mul_one, sub_self] at d
    exact d
  have e := edge_constant hR h ht
  simp only [mul_zero,sub_zero,f.common] at e
  linarith

theorem star_zero_trivial (hR : 0 < R) (hb : f.boundary) (he : f.equation 0) :
    ¬ f.nontrivial := by
  have h (i : Sign) : f.centre + f.first i 0 * R = 0 :=
    (star_affine hR he i right_mem_uIcc).symm.trans (hb.2 i)
  have hsum := hb.1
  rw [StarField.netFlux, sum_amplitudes, total] at hsum
  have hc : f.centre = 0 := by
    have hmul := congrArg (· * R) hsum
    linarith [h 0, h 1, h 2]
  rintro ⟨i,t,ht,hn⟩
  have hi := h i
  rw [hc,zero_add] at hi
  apply hn
  rw [star_affine hR he i ht,hc,(mul_eq_zero.mp hi).resolve_right hR.ne',zero_mul,add_zero]

theorem star_eigen_pos (hR : 0 < R) (hn : f.nontrivial)
    (hb : f.boundary) (he : f.equation u) : 0 < u := by
  refine lt_of_le_of_ne (laplace_nonneg hR.le hb he (starPair_pos hR hn)) ?_
  rintro rfl
  exact star_zero_trivial hR hb he hn

/-- Conservation of the energy of the difference of two solutions. -/
theorem edge_uniqueness (hR : 0 < R) (hu : 0 < u) {g : StarField R}
    (hf : f.equation u) (hg : g.equation u) (i : Sign)
    (h₀ : f.val i 0 = g.val i 0) (h₁ : f.first i 0 = g.first i 0)
    {t : ℝ} (ht : t ∈ uIcc 0 R) : f.val i t = g.val i t := by
  let E (s : ℝ) := (f.first i s - g.first i s)^2 + u * (f.val i s - g.val i s)^2
  have d (s : ℝ) (hs : s ∈ uIcc 0 R) : HasDerivWithinAt E 0 (uIcc 0 R) s := by
    have h := (((f.dfirst i s hs).sub (g.dfirst i s hs)).pow 2).add
      ((((f.dval i s hs).sub (g.dval i s hs)).pow 2).const_mul u)
    have hf' : f.second i s = -(u * f.val i s) := by linarith [hf i s hs]
    have hg' : g.second i s = -(u * g.val i s) := by linarith [hg i s hs]
    convert h using 1
    dsimp
    rw [hf',hg']
    ring
  have e := edge_constant hR d ht
  simp [E,h₀,h₁] at e
  by_contra h
  have hp := mul_pos hu (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  linarith [sq_nonneg (f.first i t - g.first i t)]

/-- The initial value is common to all rays. The sine coefficient on
an edge is its initial derivative divided by the positive frequency. -/
theorem star_profiles (hR : 0 < R) (hw : 0 < w) (hb : f.boundary)
    (he : f.equation (w^2)) :
    ∃ b ∈ balanced, ∀ i t, t ∈ uIcc 0 R →
      f.val i t = profile f.centre (b i) (w*t) := by
  let b : Amplitude := fun i => f.first i 0 / w
  refine ⟨b,?_,?_⟩
  · rw [balanced_iff, ← sum_amplitudes]
    unfold b
    rw [← Finset.sum_div,show ∑ i, f.first i 0 = 0 from hb.1,zero_div]
  · intro i t ht
    apply edge_uniqueness hR (sq_pos_of_pos hw) he
      (oscillation_equation R f.centre w b) i _ _ ht
    · rw [f.common,StarField.common]; rfl
    · simp [oscillation,b,profile,mul_div_cancel₀ _ hw.ne']

/-- A positive edge length and frequency make the coefficient map
injective, even if the edge is shorter than a quarter period. -/
theorem star_coefficients_unique (hR : 0 < R) (hw : 0 < w)
    {a c : ℝ} {b d : Amplitude} (he : ∀ i t, t ∈ uIcc 0 R →
       profile a (b i) (w*t) = profile c (d i) (w*t)) : a = c ∧ b = d := by
  refine ⟨by simpa [profile] using he 0 0 left_mem_uIcc, ?_⟩
  funext i
  have ud : UniqueDiffWithinAt ℝ (uIcc 0 R) 0 := by
    rw [uIcc_of_le hR.le]
    exact uniqueDiffOn_Icc hR 0 (left_mem_Icc.mpr hR.le)
  have h := ud.eq_deriv (uIcc 0 R)
    ((harmonic_first a (b i) w 0).hasDerivWithinAt)
    (((harmonic_first c (d i) w 0).hasDerivWithinAt (s := uIcc 0 R)).congr
      (he i) (he i 0 left_mem_uIcc))
  exact mul_left_cancel₀ hw.ne' (by simpa [profile] using h :
    w * b i = w * d i)

theorem wave_nontrivial (hR : 0 < R) (hw : 0 < w) {a : ℝ} {b : Amplitude} :
    (oscillation R a w b).nontrivial ↔ a ≠ 0 ∨ b ≠ 0 := by
  constructor
  · rintro ⟨i,t,_,hne⟩
    by_contra! h
    simp [oscillation,profile,h] at hne
  · intro hn
    by_contra hc
    have hz : ∀ i t, t ∈ uIcc 0 R →
        profile a (b i) (w*t) = profile 0 ((0 : Amplitude) i) (w*t) := by
      intro i t ht
      have e : profile a (b i) (w*t) = 0 := by
        by_contra he
        exact hc ⟨i,t,ht,he⟩
      rw [e]
      simp [profile]
    exact hn.elim (fun h => h (star_coefficients_unique hR hw hz).1)
      (fun h => h (star_coefficients_unique hR hw hz).2)

theorem balanced_parameters (b : Amplitude) :
    b ∈ balanced ↔ b 2 = -(b 0 + b 1) := by
  rw [balanced_iff,total]
  constructor <;> intro h <;> linarith

/-- At a fixed frequency, the boundary condition decouples the common
cosine coefficient and the balanced sine coefficients. -/
theorem wave_boundary (hw : 0 < w) (a : ℝ) (b : Amplitude) :
    (oscillation R a w b).boundary ↔
      b ∈ balanced ∧ (a = 0 ∨ cos (w*R) = 0) ∧ (b = 0 ∨ sin (w*R) = 0) := by
  rw [StarField.boundary,oscillation_flux,mul_eq_zero,or_iff_right hw.ne',
    ← balanced_iff]
  apply and_congr_right
  intro hb
  change (∀ i, a * cos (w*R) + b i * sin (w*R) = 0) ↔ _
  constructor
  · intro h
    have hb' := (balanced_iff b).mp hb
    unfold total at hb'
    have hz : a * cos (w*R) = 0 := by
      linarith [congrArg (· * sin (w*R)) hb',h 0,h 1,h 2]
    refine ⟨mul_eq_zero.mp hz,?_⟩
    by_cases hs : sin (w*R) = 0
    · exact Or.inr hs
    left
    funext i
    have hi := h i
    rw [hz,zero_add] at hi
    exact (mul_eq_zero.mp hi).resolve_right hs
  · rintro ⟨ha,hb'⟩ i
    rw [mul_eq_zero.mpr ha,zero_add]
    rcases hb' with rfl|hs
    · simp
    · rw [hs,mul_zero]

/-- All classical solutions at positive frequency are captured by the
trigonometric construction of the preceding module. -/
theorem star_solution (hR : 0 < R) (hw : 0 < w) (hb : f.boundary)
    (he : f.equation (w^2)) :
    ∃ b : Amplitude, (oscillation R f.centre w b).boundary ∧
      ∀ i t, t ∈ uIcc 0 R → f.val i t = profile f.centre (b i) (w*t) := by
  obtain ⟨b,hb',h⟩ := star_profiles hR hw hb he
  refine ⟨b,⟨?_,fun i => (h i R right_mem_uIcc).symm.trans (hb.2 i)⟩,h⟩
  rw [oscillation_flux,(balanced_iff b).mp hb',mul_zero]

theorem star_frequency (hR : 0 < R) (hw : 0 < w) :
    starEigenvalue R (w^2) ↔ cos (w*R) = 0 ∨ sin (w*R) = 0 := by
  constructor
  · rintro ⟨g,hn,hb,he⟩
    obtain ⟨b,hb',h⟩ := star_solution hR hw hb he
    obtain ⟨i,t,ht,hne⟩ := hn
    have hv : (oscillation R g.centre w b).nontrivial :=
      ⟨i,t,ht,fun e => hne ((h i t ht).trans e)⟩
    obtain ⟨_,ha,hb''⟩ := (wave_boundary hw _ _).mp hb'
    exact ((wave_nontrivial hR hw).mp hv).imp ha.resolve_left hb''.resolve_left
  · rintro (hc|hs)
    · exact ⟨oscillation R 1 w 0,(wave_nontrivial hR hw).mpr (.inl one_ne_zero),
        symmetric_mode hc,oscillation_equation _ _ _ _⟩
    · let b : Amplitude := fun i => if i = 0 then 1 else if i = 1 then -1 else 0
      have hb : b ∈ balanced := by
        rw [balanced_parameters]
        simp [b,show (2:Sign) ≠ 0 by decide,show (2:Sign) ≠ 1 by decide]
      have hn : b ≠ 0 := fun h => by simpa [b] using congrFun h 0
      exact ⟨oscillation R 0 w b,(wave_nontrivial hR hw).mpr (.inr hn),
        balanced_mode hb hs,oscillation_equation _ _ _ _⟩

theorem star_frequency_iff (hR : 0 < R) (hw : 0 < w) :
    starEigenvalue R (w^2) ↔ sin (2 * (w*R)) = 0 := by
  rw [star_frequency hR hw,sin_two_mul,mul_eq_zero,mul_eq_zero]
  simp [or_comm]

/-- All eigenvalues of the equal-length Dirichlet tripod. -/
theorem star_spectrum (hR : 0 < R) :
    starEigenvalue R u ↔ ∃ n : ℕ, 0 < n ∧ u = (n * π / (2 * R))^2 := by
  constructor
  · intro he
    have hu : 0 < u := by
      obtain ⟨g,hn,hb,heq⟩ := he
      exact star_eigen_pos hR hn hb heq
    have hw := Real.sqrt_pos.2 hu
    have ht := (star_frequency_iff hR hw).mp (by rwa [Real.sq_sqrt hu.le])
    obtain ⟨n,hen⟩ := Real.sin_eq_zero_iff.mp ht
    have hn : 0 < n := by
      apply (Int.cast_pos (R := ℝ)).mp
      exact pos_of_mul_pos_left (hen.symm ▸ (by positivity : 0 < 2 * (√u * R))) pi_pos.le
    have hcast : (n.toNat : ℝ) = n := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hn.le]
    have hroot : (n:ℝ) * π / (2*R) = √u := by
      rw [div_eq_iff (by positivity : 2*R ≠ 0),hen]; ring
    exact ⟨n.toNat,by omega,by rw [hcast,hroot,Real.sq_sqrt hu.le]⟩
  · rintro ⟨n,hn,rfl⟩
    have h : 0 < (n:ℝ) * π / (2*R) := by positivity
    rw [star_frequency_iff hR h,show 2 * ((n:ℝ)*π / (2*R) * R) = n * π by
      field_simp,Real.sin_nat_mul_pi]

end Tripod
