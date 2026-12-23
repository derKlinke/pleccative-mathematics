module
public import Tripod.Measure.Integral
public import Tripod.Analysis.Junction

/-! Green's identity on a three-edge star. The outer endpoints and the
central vertex carry different boundary conditions. -/
@[expose] public section
noncomputable section
namespace Tripod
open Real Set MeasureTheory

/-- A common vertex value and two edge derivatives with integrable
first and second derivatives on each compact edge. -/
structure StarField (R : ℝ) where
  val : Sign → ℝ → ℝ
  first : Sign → ℝ → ℝ
  second : Sign → ℝ → ℝ
  centre : ℝ
  common : ∀ i, val i 0 = centre
  dval : ∀ i, ∀ t ∈ uIcc 0 R, HasDerivWithinAt (val i) (first i t) (uIcc 0 R) t
  dfirst : ∀ i, ∀ t ∈ uIcc 0 R, HasDerivWithinAt (first i) (second i t) (uIcc 0 R) t
  intFirst : ∀ i, IntervalIntegrable (first i) volume 0 R
  intSecond : ∀ i, IntervalIntegrable (second i) volume 0 R

variable {R : ℝ}

def StarField.netFlux (g : StarField R) := ∑ i, g.first i 0

def StarField.boundary (f : StarField R) : Prop :=
  f.netFlux = 0 ∧ ∀ i, f.val i R = 0

def StarField.equation (f : StarField R) (u : ℝ) : Prop :=
  ∀ i, ∀ t ∈ uIcc 0 R, -f.second i t = u * f.val i t

def starPair (f g : StarField R) := ∑ i, ∫ t in (0:ℝ)..R, f.val i t * g.val i t
def energyPair (f g : StarField R) := ∑ i, ∫ t in (0:ℝ)..R, f.first i t * g.first i t
def laplacePair (f g : StarField R) := ∑ i, ∫ t in (0:ℝ)..R, f.val i t * (-g.second i t)
def outerTerm (f g : StarField R) := ∑ i, f.val i R * g.first i R

theorem green_identity (f g : StarField R) :
    laplacePair f g = energyPair f g - outerTerm f g + f.centre * g.netFlux := by
  have h (i : Sign) : (∫ t in (0:ℝ)..R, f.val i t * (-g.second i t)) =
      (∫ t in (0:ℝ)..R, f.first i t * g.first i t) -
      f.val i R * g.first i R + f.centre * g.first i 0 := by
    simp only [mul_neg,intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (f.dval i) (g.dfirst i) (f.intFirst i) (g.intSecond i), f.common]
    ring
  simp only [laplacePair,h,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    energyPair,outerTerm,StarField.netFlux,Finset.mul_sum]

theorem green_boundary {f g : StarField R} (hf : f.boundary) (hg : g.boundary) :
    laplacePair f g = energyPair f g := by
  rw [green_identity,hg.1]
  simp [outerTerm,hf.2]

theorem energyPair_symm (f g : StarField R) : energyPair f g = energyPair g f := by
  unfold energyPair
  simp only [mul_comm]

theorem starPair_symm (f g : StarField R) : starPair f g = starPair g f := by
  unfold starPair
  simp only [mul_comm]

theorem laplace_symmetric {f g : StarField R} (hf : f.boundary) (hg : g.boundary) :
    laplacePair f g = laplacePair g f := by
  rw [green_boundary hf hg,green_boundary hg hf,energyPair_symm]

theorem energyPair_nonneg (hR : 0 ≤ R) (f : StarField R) : 0 ≤ energyPair f f := by
  exact Finset.sum_nonneg fun _ _ =>
    intervalIntegral.integral_nonneg hR fun _ _ => mul_self_nonneg _

theorem starPair_nonneg (hR : 0 ≤ R) (f : StarField R) : 0 ≤ starPair f f := by
  exact Finset.sum_nonneg fun _ _ =>
    intervalIntegral.integral_nonneg hR fun _ _ => mul_self_nonneg _

theorem laplace_eigen_pair (f : StarField R) {g : StarField R} {u : ℝ}
    (hg : g.equation u) : laplacePair f g = u * starPair f g := by
  unfold laplacePair starPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  change f.val i t * (-g.second i t) = u * (f.val i t * g.val i t)
  rw [hg i t ht]; ring

theorem laplace_orthogonal {f g : StarField R} {u v : ℝ}
    (hf : f.boundary) (hg : g.boundary) (he : f.equation u) (he' : g.equation v)
    (hne : u ≠ v) : starPair f g = 0 := by
  have h := laplace_symmetric hf hg
  rw [laplace_eigen_pair f he',laplace_eigen_pair g he,starPair_symm g f] at h
  exact (mul_eq_zero.mp (show (u-v) * starPair f g = 0 by linarith)).resolve_left (sub_ne_zero.mpr hne)

theorem rayleigh_quotient {f : StarField R} {u : ℝ} (hb : f.boundary)
    (he : f.equation u) (hn : 0 < starPair f f) :
    u = energyPair f f / starPair f f := by
  rw [eq_div_iff hn.ne',← laplace_eigen_pair f he,green_boundary hb hb]

theorem laplace_nonneg (hR : 0 ≤ R) {f : StarField R} {u : ℝ} (hb : f.boundary)
    (he : f.equation u) (hn : 0 < starPair f f) : 0 ≤ u := by
  rw [rayleigh_quotient hb he hn]
  exact div_nonneg (energyPair_nonneg hR f) hn.le

theorem starPair_integral (hR : 0 ≤ R) (f g : StarField R) {F G : Point → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hf : ∀ i, ∀ t ∈ Icc 0 R, F (branch i t) = f.val i t)
    (hg : ∀ i, ∀ t ∈ Icc 0 R, G (branch i t) = g.val i t) :
    (∫ x in Metric.ball Point.O R, F x * G x ∂lengthMeasure) = starPair f g := by
  rw [length_integral_ball (f := fun x => F x * G x) hR (continuous_integrable_ball (hF.mul hG) _ _)]
  apply Finset.sum_congr rfl
  intro i _
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hR]
  exact fun t ht => congrArg₂ (· * ·) (hf i t ht) (hg i t ht)

theorem sum_amplitudes (b : Amplitude) : ∑ i, b i = total b := by
  have e : (Finset.univ : Finset Sign) = {0,1,2} := by decide
  rw [e]
  simp [total,show (1:Sign) ≠ 2 by decide,show (0:Sign) ≠ 2 by decide,add_assoc]

theorem harmonic_first (a b w t : ℝ) :
    HasDerivAt (fun s => profile a b (w*s)) (w * profile b (-a) (w*t)) t := by
  simpa [Function.comp_def,mul_comm w] using
    (profile_deriv a b (w*t)).comp t ((hasDerivAt_id' t).const_mul w)

theorem harmonic_second (a b w t : ℝ) :
    HasDerivAt (fun s => w * profile b (-a) (w*s)) (-(w^2) * profile a b (w*t)) t := by
  convert (harmonic_first b (-a) w t).const_mul w using 1
  unfold profile; ring

def oscillation (R a w : ℝ) (b : Amplitude) : StarField R where
  val i t := profile a (b i) (w*t)
  first i t := w * profile (b i) (-a) (w*t)
  second i t := -(w^2) * profile a (b i) (w*t)
  centre := a
  common := by simp [profile]
  dval i t _ := (harmonic_first a (b i) w t).hasDerivWithinAt
  dfirst i t _ := (harmonic_second a (b i) w t).hasDerivWithinAt
  intFirst i := Continuous.intervalIntegrable (by unfold profile; fun_prop) _ _
  intSecond i := Continuous.intervalIntegrable (by unfold profile; fun_prop) _ _

theorem oscillation_equation (R a w : ℝ) (b : Amplitude) :
    (oscillation R a w b).equation (w^2) := by
  intro i t _
  simp [oscillation]

theorem oscillation_flux (R a w : ℝ) (b : Amplitude) :
    (oscillation R a w b).netFlux = w * total b := by
  simp [StarField.netFlux,oscillation,profile,← Finset.mul_sum,sum_amplitudes]

theorem symmetric_mode {w : ℝ} (h : cos (w*R) = 0) :
    (oscillation R 1 w 0).boundary := by
  constructor
  · rw [oscillation_flux]; simp [total]
  · intro i; simp [oscillation,profile,h]

theorem balanced_mode {w : ℝ} {b : Amplitude} (hb : b ∈ balanced) (h : sin (w*R) = 0) :
    (oscillation R 0 w b).boundary := by
  constructor
  · rw [oscillation_flux,(balanced_iff b).mp hb,mul_zero]
  · intro i; simp [oscillation,profile,h]

theorem distinct_modes {b : Amplitude} (hb : b ∈ balanced) :
    starPair (oscillation (π/2) 1 1 0) (oscillation (π/2) 0 2 b) = 0 := by
  exact laplace_orthogonal (symmetric_mode (R := π/2) (w := 1) (by simp))
    (balanced_mode (R := π/2) (w := 2) hb (by rw [show 2 * (π / 2) = π by ring,sin_pi]))
    (oscillation_equation _ _ _ _) (oscillation_equation _ _ _ _) (by norm_num)

end Tripod
