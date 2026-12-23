module
public import Tripod.Probability.Samples

/-! Comparison with two real observables. For a strictly sticky law the
radial first moments are the lengths of the sides of a triangle. Closing
the triangle centers the two observables without changing radial energy. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point MeasureTheory

def unitDirections (u v : Sign → ℝ) := ∀ i, u i ^ 2 + v i ^ 2 = 1

def directional (u : Sign → ℝ) (x : Point) := radius x * u (label x)

def rayShare (i : Sign) (x : Point) : ℝ := max (fold i x) 0

theorem rayShare_cont (i : Sign) : Continuous (rayShare i) :=
  (fold_cont i).max continuous_const

theorem directional_linear (u : Sign → ℝ) (x : Point) :
    directional u x = u 0 * rayShare 0 x + u 1 * rayShare 1 x + u 2 * rayShare 2 x := by
  cases x with
  | O => simp [directional,radius,rayShare,fold]
  | ray i r hr =>
    rcases (show ∀ i : Sign, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with h | h | h <;>
      subst i <;> simp [directional,radius,label,rayShare,fold,max_eq_left hr.le,
        max_eq_right (neg_nonpos.mpr hr.le), show (0:Sign) ≠ 1 by decide,
        show (0:Sign) ≠ 2 by decide, show (1:Sign) ≠ 0 by decide, show (1:Sign) ≠ 2 by decide,
        show (2:Sign) ≠ 0 by decide, show (2:Sign) ≠ 1 by decide,mul_comm]

theorem directional_cont (u : Sign → ℝ) : Continuous (directional u) := by
  simp_rw [funext (directional_linear u)]
  exact ((continuous_const.mul (rayShare_cont _)).add
    (continuous_const.mul (rayShare_cont _))).add (continuous_const.mul (rayShare_cont _))

theorem directional_energy {u v : Sign → ℝ} (h : unitDirections u v) (x : Point) :
    directional u x ^ 2 + directional v x ^ 2 = radius x ^ 2 := by
  simp only [directional,mul_pow,← mul_add,h _,mul_one]

theorem directional_lower {u v : Sign → ℝ} (h : unitDirections u v) (i : Sign) (x : Point) :
    fold i x ≤ u i * directional u x + v i * directional v x := by
  cases x with
  | O => simp [fold,directional,radius]
  | ray j r hr =>
    simp only [directional,radius,label,fold]
    have e : (if i = j then 1 else -1 : ℝ) ≤ u i * u j + v i * v j := by
      split
      · subst j; nlinarith [h i]
      · nlinarith [h i,h j,sq_nonneg (u i + u j),sq_nonneg (v i + v j)]
    have he := mul_le_mul_of_nonneg_left e hr.le
    split_ifs at he ⊢ <;> linarith

theorem triangle_directions {a b c : ℝ} (ha : a < b+c) (hb : b < a+c) (hc : c < a+b) :
    ∃ u v : Sign → ℝ, unitDirections u v ∧
      u 0 * a + u 1 * b + u 2 * c = 0 ∧ v 0 * a + v 1 * b + v 2 * c = 0 := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hc' : 0 < c := by linarith
  let t := (c^2-a^2-b^2)/(2*a*b)
  let s := Real.sqrt (1-t^2)
  have ht : 2*a*b*t = c^2-a^2-b^2 := by
    dsimp [t]
    field_simp
  have h₁ : -1 < t := by
    apply (mul_lt_mul_iff_right₀ (show 0 < 2*a*b by positivity)).mp
    nlinarith [mul_pos (show 0 < b+c-a by linarith) (show 0 < a+c-b by linarith)]
  have h₂ : t < 1 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < 2*a*b by positivity)).mp
    nlinarith [mul_pos (show 0 < a+b-c by linarith) (show 0 < a+b+c by linarith)]
  have hs : s^2 = 1-t^2 := Real.sq_sqrt (by nlinarith)
  let u : Sign → ℝ := fun i => if i = 0 then 1 else if i = 1 then t else -(a+b*t)/c
  let v : Sign → ℝ := fun i => if i = 0 then 0 else if i = 1 then s else -(b*s)/c
  refine ⟨u,v,?_,?_,?_⟩
  · intro i
    rcases (show ∀ i : Sign, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with e | e | e
    · subst i; simp [u,v]
    · subst i; simp [u,v,hs]
    · subst i
      simp [u,v,show (2:Sign) ≠ 0 by decide,show (2:Sign) ≠ 1 by decide]
      field_simp
      nlinarith [congrArg (fun x => b^2*x) hs]
  · simp [u,show (2:Sign) ≠ 0 by decide,show (2:Sign) ≠ 1 by decide,
      div_mul_cancel₀ _ hc'.ne']
    ring
  · simp [v,show (2:Sign) ≠ 0 by decide,show (2:Sign) ≠ 1 by decide,
      div_mul_cancel₀ _ hc'.ne',mul_comm]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Point}

def firstOnRay (μ : Measure Ω) (X : Ω → Point) (i : Sign) :=
  ∫ ω, rayShare i (X ω) ∂μ

theorem finiteFirst.share (h : finiteFirst μ X) (i : Sign) :
    Integrable (fun ω => rayShare i (X ω)) μ := by
  apply h.2.mono' ((rayShare_cont i).measurable.comp_aemeasurable h.1).aestronglyMeasurable
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_eq_abs,Function.comp_apply,rayShare,abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (fold_abs _ _).le) (radius_nonneg _)

theorem directional_mean (h : finiteFirst μ X) (u : Sign → ℝ) :
    (∫ ω, directional u (X ω) ∂μ) =
    u 0 * firstOnRay μ X 0 + u 1 * firstOnRay μ X 1 + u 2 * firstOnRay μ X 2 := by
  have hu (i : Sign) := (h.share i).const_mul (u i)
  simp_rw [directional_linear]
  have ha : Integrable (fun ω => u 0 * rayShare 0 (X ω) + u 1 * rayShare 1 (X ω)) μ :=
    (hu 0).add (hu 1)
  rw [integral_add ha (hu 2),integral_add (hu 0) (hu 1)]
  simp only [integral_const_mul,firstOnRay]

theorem moments_from_rays (h : finiteFirst μ X) (i : Sign) :
    moments μ X i =
      (if i = 0 then firstOnRay μ X 0 else -firstOnRay μ X 0) +
      (if i = 1 then firstOnRay μ X 1 else -firstOnRay μ X 1) +
      (if i = 2 then firstOnRay μ X 2 else -firstOnRay μ X 2) := by
  let u := fun j : Sign => if i = j then (1:ℝ) else -1
  have e : fold i = directional u := by
    funext x
    cases x <;> simp [directional,u,radius,label,fold,mul_ite]
  rw [moments,e,directional_mean h]
  simp [u,ite_mul]

theorem centered_directions (h : finiteFirst μ X) (hm : ∀ i, moments μ X i < 0) :
    ∃ u v : Sign → ℝ, unitDirections u v ∧ (∫ ω, directional u (X ω) ∂μ) = 0 ∧
      (∫ ω, directional v (X ω) ∂μ) = 0 := by
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  simp only [moments_from_rays h] at h0 h1 h2
  simp [show (0:Sign) ≠ 2 by decide,show (1:Sign) ≠ 2 by decide,
    show (2:Sign) ≠ 0 by decide,show (2:Sign) ≠ 1 by decide] at h0 h1 h2
  obtain ⟨u,v,huv,hu,hv⟩ := triangle_directions
    (a := firstOnRay μ X 0) (b := firstOnRay μ X 1) (c := firstOnRay μ X 2)
    (by linarith) (by linarith) (by linarith)
  exact ⟨u,v,huv,(directional_mean h u).trans hu,(directional_mean h v).trans hv⟩

def realAverage (f : Point → ℝ) (x : ℕ → Point) (n : ℕ) :=
  (∑ j ∈ Finset.range n, f (x j)) / n

theorem directional_average {u v : Sign → ℝ} (h : unitDirections u v)
    (x : ℕ → Point) (n : ℕ) (i : Sign) :
    sampleFolds x n i ≤ u i * realAverage (directional u) x n +
      v i * realAverage (directional v) x n := by
  unfold sampleFolds realAverage
  simp only [← mul_div_assoc,← add_div,Finset.mul_sum,← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => directional_lower h _ _)
    (Nat.cast_nonneg _)

theorem planar_sample_bound {u v : Sign → ℝ} (h : unitDirections u v)
    (x : ℕ → Point) (n : ℕ) :
    radius (sampleMean x n)^2 ≤
      realAverage (directional u) x n ^ 2 + realAverage (directional v) x n ^ 2 := by
  by_cases he : ∀ i, sampleFolds x n i ≤ 0
  · rw [sampleMean,bary_origin.mpr he]
    simp only [radius,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    positivity
  push Not at he
  obtain ⟨i,hi⟩ := he
  rw [sampleMean,bary_active (sample_feasible x n) hi]
  let a := realAverage (directional u) x n
  let b := realAverage (directional v) x n
  change sampleFolds x n i ^ 2 ≤ a^2 + b^2
  calc
    _ ≤ (u i * a + v i * b)^2 :=
      pow_le_pow_left₀ hi.le (directional_average h x n i) 2
    _ ≤ a^2+b^2 := by
      nlinarith [congrArg (fun z => z*(a^2+b^2)) (h i),sq_nonneg (u i * b - v i * a)]

theorem single_fold_comparison {m w : Sign → ℝ} (hm : feasible m) (hw : feasible w)
    {k : Sign} (hk : 0 ≤ m k) :
    d (baryPoint w) (baryPoint m)^2 ≤ (w k - m k)^2 := by
  have he : ∀ i, i ≠ k → m i ≤ 0 := fun i hi => by linarith [hm i k hi]
  rw [bary_clipped hm he,square_fold _ _ hk,bary_fold hw,max_def]
  split
  · rename_i h
    have := radius_nonneg (baryPoint w)
    nlinarith
  · nlinarith

/-- Two continuous real observables suffice. Their choice depends on the
population law, while the distance comparison holds for every sample. -/
theorem comparison_observables (h : finiteFirst μ X) :
    ∃ f g : Point → ℝ, Continuous f ∧ Continuous g ∧
      (∀ x, f x ^ 2 + g x ^ 2 = radius x ^ 2) ∧
      (∫ ω, f (X ω) ∂μ)^2 + (∫ ω, g (X ω) ∂μ)^2 = radius (meanP μ X)^2 ∧
      ∀ (x : ℕ → Point) (n : ℕ), d (sampleMean x n) (meanP μ X)^2 ≤
        (realAverage f x n - ∫ ω, f (X ω) ∂μ)^2 +
        (realAverage g x n - ∫ ω, g (X ω) ∂μ)^2 := by
  by_cases hm : ∀ i, moments μ X i < 0
  · obtain ⟨u,v,huv,hu,hv⟩ := centered_directions h hm
    have e := (mean_origin μ X).mpr (fun i => (hm i).le)
    refine ⟨directional u,directional v,directional_cont _,directional_cont _,
      directional_energy huv,?_,?_⟩
    · simp [hu,hv,e,radius]
    · intro x n
      rw [hu,hv,e,sub_zero,sub_zero]
      change dist (sampleMean x n) O ^ 2 ≤ _
      rw [← radius_dist]
      exact planar_sample_bound huv _ _
  push Not at hm
  obtain ⟨k,hk⟩ := hm
  have hf := moments_feasible h
  have he : ∀ i, i ≠ k → moments μ X i ≤ 0 := fun i hi => by linarith [hf i k hi]
  refine ⟨fold k,fun _ => 0,fold_cont _,continuous_const,?_,?_,?_⟩
  · intro x; simp [fold_square]
  · rw [meanP,bary_clipped hf he,radius_branch _ hk,integral_zero]
    simp [moments]
  · intro x n
    simp only [realAverage,integral_zero,Finset.sum_const_zero,zero_div,sub_zero,
      zero_pow (by decide : 2 ≠ 0),add_zero]
    exact single_fold_comparison hf (sample_feasible x n) hk

end Tripod
