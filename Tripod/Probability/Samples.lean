module
public import Tripod.Probability.Expectation

/-! Means of finite samples and deterministic continuity in folded coordinates. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point Filter Topology

def sampleFolds (x : ℕ → Point) (n : ℕ) (i : Sign) : ℝ :=
  (∑ j ∈ Finset.range n, fold i (x j)) / n

def sampleMean (x : ℕ → Point) (n : ℕ) := baryPoint (sampleFolds x n)

def sampleRisk (x : ℕ → Point) (n : ℕ) (y : Point) : ℝ :=
  (∑ j ∈ Finset.range n, d (x j) y ^ 2) / n

theorem sample_feasible (x : ℕ → Point) (n : ℕ) : feasible (sampleFolds x n) := by
  intro i j hij
  rw [sampleFolds,sampleFolds,← add_div,← Finset.sum_add_distrib]
  exact div_nonpos_of_nonpos_of_nonneg
    (Finset.sum_nonpos fun _ _ => fold_pair _ hij) (Nat.cast_nonneg _)

theorem sample_risk_formula (x : ℕ → Point) {n : ℕ} (hn : 0 < n) (y : Point) :
    sampleRisk x n y = ((∑ j ∈ Finset.range n, radius (x j)^2) / n) +
    score (sampleFolds x n) y := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [sampleRisk,score,sampleFolds,square_expansion,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum]
  field_simp
  ring

theorem sample_variance_gap (x : ℕ → Point) {n : ℕ} (hn : 0 < n) (y : Point) :
    sampleRisk x n (sampleMean x n) + d (sampleMean x n) y ^ 2 ≤ sampleRisk x n y := by
  rw [sample_risk_formula x hn,sample_risk_formula x hn,add_assoc]
  exact add_le_add_right (score_gap (sample_feasible x n) y) _

theorem sample_minimizer (x : ℕ → Point) {n : ℕ} (hn : 0 < n) (y : Point) :
    sampleRisk x n y ≤ sampleRisk x n (sampleMean x n) ↔ y = sampleMean x n := by
  rw [sample_risk_formula x hn,sample_risk_formula x hn,add_le_add_iff_left]
  exact score_minimizer (sample_feasible x n) y

theorem sample_contraction (x y : ℕ → Point) (n : ℕ) :
    d (sampleMean x n) (sampleMean y n) ≤ (∑ j ∈ Finset.range n, d (x j) (y j)) / n := by
  apply bary_lipschitz (sample_feasible x n) (sample_feasible y n)
    (div_nonneg (Finset.sum_nonneg fun _ _ => d_nonneg _ _) (Nat.cast_nonneg _))
  intro i
  rw [sampleFolds,sampleFolds,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    ← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => fold_short _ _ _)) (Nat.cast_nonneg _)

theorem bary_tendsto {α : Type} {l : Filter α} {f : α → Sign → ℝ} {v : Sign → ℝ}
    (hf : ∀ a, feasible (f a)) (hv : feasible v)
    (h : ∀ i, Tendsto (fun a => f a i) l (𝓝 (v i))) :
    Tendsto (fun a => baryPoint (f a)) l (𝓝 (baryPoint v)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : ∀ᶠ a in l, ∀ i, |f a i - v i| < ε/2 := by
    apply eventually_all.mpr
    exact fun i => by simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp (h i) (ε/2) (half_pos hε))
  filter_upwards [he] with a ha
  exact lt_of_le_of_lt (bary_lipschitz (hf a) hv (half_pos hε).le (fun i => (ha i).le))
    (half_lt_self hε)

theorem sample_continuous (n : ℕ) : Continuous (fun x : ℕ → Point => sampleMean x n) := by
  refine continuous_iff_continuousAt.mpr fun x =>
    bary_tendsto (fun y => sample_feasible y n) (sample_feasible x n) ?_
  intro i
  have h : Continuous (fun y : ℕ → Point => sampleFolds y n i) := by
    unfold sampleFolds
    exact (continuous_finsetSum _ (fun j _ => (fold_cont i).comp (continuous_apply j))).div_const _
  exact h.continuousAt

theorem bary_clipped {v : Sign → ℝ} (hv : feasible v) {k : Sign}
    (h : ∀ i, i ≠ k → v i ≤ 0) : baryPoint v = branch k (v k) := by
  by_cases e : 0 < v k
  · rw [bary_active hv e,branch_pos k e]
  have hf : ∀ i, v i ≤ 0 := by
    intro i; by_cases hi : i = k
    · subst i; exact le_of_not_gt e
    · exact h i hi
  rw [bary_origin.mpr hf]
  simp [branch,e]

end Tripod
