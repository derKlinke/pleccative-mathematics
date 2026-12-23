module
public import Tripod.Probability.Comparison
public import Tripod.Probability.StrongLaw
public import Mathlib.Probability.Moments.Variance

/-! A finite-sample risk bound with constant one. The two real observables
reduce the estimate to ordinary sample variance. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point MeasureTheory ProbabilityTheory Filter

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def avgReal (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  (∑ j ∈ Finset.range n, Z j ω) / n

theorem avgReal_mean [IsFiniteMeasure μ] {Z : ℕ → Ω → ℝ} (hz : MemLp (Z 0) 2 μ)
    (hd : ∀ j, IdentDistrib (Z j) (Z 0) μ μ) {n : ℕ} (hn : 0 < n) :
    (∫ ω, avgReal Z n ω ∂μ) = ∫ ω, Z 0 ω ∂μ := by
  have h (j) : Integrable (Z j) μ :=
    (hd j).integrable_iff.mpr (hz.integrable (by norm_num))
  unfold avgReal
  rw [integral_div,integral_finsetSum _ (fun j _ => h j)]
  simp_rw [fun j => (hd j).integral_eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem avgReal_memLp {Z : ℕ → Ω → ℝ} (hz : MemLp (Z 0) 2 μ)
    (hd : ∀ j, IdentDistrib (Z j) (Z 0) μ μ) (n : ℕ) : MemLp (avgReal Z n) 2 μ := by
  have h := memLp_finsetSum (Finset.range n) (fun j _ => (hd j).memLp_iff.mpr hz)
  unfold avgReal
  simpa only [div_eq_mul_inv] using h.mul_const (n:ℝ)⁻¹

theorem avgReal_variance {Z : ℕ → Ω → ℝ} (hz : MemLp (Z 0) 2 μ)
    (hi : Pairwise fun j k => IndepFun (Z j) (Z k) μ)
    (hd : ∀ j, IdentDistrib (Z j) (Z 0) μ μ) {n : ℕ} (hn : 0 < n) :
    variance (avgReal Z n) μ = variance (Z 0) μ / n := by
  have e : avgReal Z n = fun ω => (∑ j ∈ Finset.range n, Z j) ω * (n:ℝ)⁻¹ := by
    funext ω
    rw [avgReal,div_eq_mul_inv,Finset.sum_apply]
  rw [e,variance_mul_const,IndepFun.variance_sum
    (fun j _ => (hd j).memLp_iff.mpr hz) (fun _ _ _ _ h => hi h)]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp_rw [fun j => (hd j).variance_eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp

variable {X : ℕ → Ω → Point}

theorem observable_memLp (h : finiteSecond μ (X 0)) {f : Point → ℝ} (hf : Continuous f)
    (hs : ∀ x, f x ^ 2 ≤ radius x ^ 2) : MemLp (f ∘ X 0) 2 μ := by
  have hm := (hf.measurable.comp_aemeasurable h.1).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  refine h.2.mono' (hm.pow (2:ℕ)) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact hs _

def errorSq (μ : Measure Ω) (X : ℕ → Ω → Point) (n : ℕ) (f : Point → ℝ) (ω : Ω) :=
  (realAverage f (fun j => X j ω) n - ∫ w, f (X 0 w) ∂μ)^2

theorem observable_error [IsFiniteMeasure μ] {f : Point → ℝ} (hf : Continuous f) (hz : MemLp (f ∘ X 0) 2 μ)
    (hi : Pairwise fun j k => IndepFun (X j) (X k) μ)
    (hd : ∀ j, IdentDistrib (X j) (X 0) μ μ) {n : ℕ} (hn : 0 < n) :
    Integrable (errorSq μ X n f) μ ∧
    (∫ ω, errorSq μ X n f ω ∂μ) = variance (f ∘ X 0) μ / n := by
  let Z := fun j => f ∘ X j
  have hd' : ∀ j, IdentDistrib (Z j) (Z 0) μ μ := fun j => (hd j).comp hf.measurable
  have hi' : Pairwise fun j k => IndepFun (Z j) (Z k) μ :=
    fun _ _ hjk => (hi hjk).comp hf.measurable hf.measurable
  have hl := avgReal_memLp hz hd' n
  constructor
  · exact (hl.sub (memLp_const (∫ ω, Z 0 ω ∂μ))).integrable_sq
  · rw [← avgReal_variance hz hi' hd' hn,variance_eq_integral hl.aemeasurable,
      avgReal_mean hz hd' hn]
    rfl

section
variable [IsProbabilityMeasure μ]

theorem comparison_variances {Y : Ω → Point} {f g : Point → ℝ}
    (hy : finiteSecond μ Y) (hf : MemLp (f ∘ Y) 2 μ) (hg : MemLp (g ∘ Y) 2 μ)
    (hs : ∀ x, f x ^ 2 + g x ^ 2 = radius x ^ 2)
    (hm : (∫ ω, f (Y ω) ∂μ)^2 + (∫ ω, g (Y ω) ∂μ)^2 = radius (meanP μ Y)^2) :
    variance (f ∘ Y) μ + variance (g ∘ Y) μ = varianceP μ Y := by
  rw [variance_eq_sub hf,variance_eq_sub hg,variance_identity hy,← hm]
  have e : (∫ ω, radius (Y ω)^2 ∂μ) =
      (∫ ω, (f ∘ Y) ω ^ 2 ∂μ) + (∫ ω, (g ∘ Y) ω ^ 2 ∂μ) := by
    rw [← integral_add hf.integrable_sq hg.integrable_sq]
    simp only [Function.comp_apply,hs]
  rw [e]
  simp only [Pi.pow_apply,Function.comp_apply]
  ring

variable (hX : finiteSecond μ (X 0))
    (hi : Pairwise fun j k => IndepFun (X j) (X k) μ)
    (hd : ∀ j, IdentDistrib (X j) (X 0) μ μ)
include hX hi hd

theorem empirical_risk_bound {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω => d (empiricalMean X n ω) (meanP μ (X 0)) ^ 2) μ ∧
    (∫ ω, d (empiricalMean X n ω) (meanP μ (X 0)) ^ 2 ∂μ) ≤ varianceP μ (X 0) / n := by
  obtain ⟨f,g,cf,cg,hs,hm,hb⟩ := comparison_observables hX.first
  have hf := observable_memLp hX cf (fun x => by nlinarith [hs x,sq_nonneg (g x)])
  have hg := observable_memLp hX cg (fun x => by nlinarith [hs x,sq_nonneg (f x)])
  obtain ⟨if',ef⟩ := observable_error cf hf hi hd hn
  obtain ⟨ig,eg⟩ := observable_error cg hg hi hd hn
  have hall (ω) : d (empiricalMean X n ω) (meanP μ (X 0)) ^ 2 ≤
      errorSq μ X n f ω + errorSq μ X n g ω := hb (fun j => X j ω) n
  have hij : Integrable (fun ω => errorSq μ X n f ω + errorSq μ X n g ω) μ := if'.add ig
  have he : Integrable (fun ω => d (empiricalMean X n ω) (meanP μ (X 0)) ^ 2) μ := by
    have h := empirical_measurable (fun j => (hd j).aemeasurable_fst) n
    apply hij.mono' ((h.dist aemeasurable_const).pow_const (2:ℕ)).aestronglyMeasurable
    exact ae_of_all _ fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hall ω
  refine ⟨he,(integral_mono he hij hall).trans_eq ?_⟩
  rw [integral_add if' ig,ef,eg,← add_div,comparison_variances hX hf hg hs hm]

theorem empirical_chebyshev {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ d (empiricalMean X n ω) (meanP μ (X 0))} ≤
      varianceP μ (X 0) / (n*t^2) := by
  obtain ⟨he,hb⟩ := empirical_risk_bound hX hi hd hn
  have e : {ω | t ≤ d (empiricalMean X n ω) (meanP μ (X 0))} =
      {ω | t^2 ≤ d (empiricalMean X n ω) (meanP μ (X 0))^2} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro <;> nlinarith [d_nonneg (empiricalMean X n ω) (meanP μ (X 0))]
  rw [e,← div_div,le_div_iff₀ (sq_pos_of_pos ht),mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) he _).trans hb

end

theorem fold_pair_zero {i j : Sign} (hij : i ≠ j) (x : Point) :
    fold i x + fold j x = 0 ↔ x = O ∨ label x = i ∨ label x = j := by
  cases x with
  | O => simp [fold]
  | ray k r hr =>
    simp only [fold,label]
    split_ifs <;> simp_all
    grind

theorem bary_on_line {v : Sign → ℝ} (hv : feasible v) {i j : Sign}
    (hij : i ≠ j) (h : v i + v j = 0) : fold i (baryPoint v) = v i := by
  linarith [bary_majorizes hv i,bary_majorizes hv j,fold_pair (baryPoint v) hij]

theorem sample_on_line {x : ℕ → Point} {i j : Sign} (hij : i ≠ j)
    (h : ∀ l, x l = O ∨ label (x l) = i ∨ label (x l) = j) (n : ℕ) :
    sampleFolds x n i + sampleFolds x n j = 0 := by
  rw [sampleFolds,sampleFolds,← add_div,← Finset.sum_add_distrib,
    Finset.sum_eq_zero (fun l _ => (fold_pair_zero hij _).mpr (h l)),zero_div]

theorem moments_on_line {Y : Ω → Point} (hy : finiteFirst μ Y) {i j : Sign} (hij : i ≠ j)
    (h : ∀ᵐ ω ∂μ, Y ω = O ∨ label (Y ω) = i ∨ label (Y ω) = j) :
    moments μ Y i + moments μ Y j = 0 := by
  rw [moments,moments,← integral_add (hy.fold i) (hy.fold j)]
  refine (integral_congr_ae ?_).trans (integral_zero Ω ℝ)
  filter_upwards [h] with ω hω
  exact (fold_pair_zero hij _).mpr hω

variable [IsProbabilityMeasure μ]

theorem line_variance {Y : Ω → Point} (hy : finiteSecond μ Y) {i j : Sign} (hij : i ≠ j)
    (h : moments μ Y i + moments μ Y j = 0) :
    variance (fold i ∘ Y) μ = varianceP μ Y := by
  have hf : MemLp (fold i ∘ Y) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hy.first.fold i).aestronglyMeasurable).mpr
    simp_rw [fold_square]
    exact hy.2
  have he := bary_on_line (moments_feasible hy.first) hij h
  have e : radius (meanP μ Y)^2 = moments μ Y i ^ 2 :=
    (fold_square i (meanP μ Y)).symm.trans (congrArg (fun a : ℝ => a^2) he)
  rw [variance_eq_sub hf,variance_identity hy,e]
  simp [Pi.pow_apply,fold_square,moments]

theorem empirical_risk_line {X : ℕ → Ω → Point} (hX : finiteSecond μ (X 0))
    (hi : Pairwise fun j k => IndepFun (X j) (X k) μ)
    (hd : ∀ j, IdentDistrib (X j) (X 0) μ μ) {n : ℕ} (hn : 0 < n)
    {i j : Sign} (hij : i ≠ j)
    (h : ∀ᵐ ω ∂μ, ∀ l, X l ω = O ∨ label (X l ω) = i ∨ label (X l ω) = j) :
    (∫ ω, d (empiricalMean X n ω) (meanP μ (X 0)) ^ 2 ∂μ) = varianceP μ (X 0) / n := by
  have he := moments_on_line hX.first hij (h.mono fun _ hω => hω 0)
  have hz := observable_memLp hX (fold_cont i) (fun x => (fold_square i x).le)
  obtain ⟨hf,ef⟩ := observable_error (fold_cont i) hz hi hd hn
  obtain ⟨he',hl⟩ := empirical_risk_bound hX hi hd hn
  refine hl.antisymm ?_
  rw [← line_variance hX hij he,← ef]
  apply integral_mono_ae hf he'
  filter_upwards [h] with ω hω
  have a : fold i (empiricalMean X n ω) = empiricalFold X n ω i :=
    bary_on_line (sample_feasible _ _) hij
      (sample_on_line (x := fun l => X l ω) hij hω n)
  have b : fold i (meanP μ (X 0)) = moments μ (X 0) i :=
    bary_on_line (moments_feasible hX.first) hij he
  change (empiricalFold X n ω i - moments μ (X 0) i)^2 ≤ _
  rw [← a,← b,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (fold_short _ _ _) 2

end Tripod
