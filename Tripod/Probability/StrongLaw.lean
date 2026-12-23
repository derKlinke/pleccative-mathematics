module
public import Tripod.Probability.Samples
public import Mathlib.Probability.StrongLaw

/-! The real strong law applied to the three folds, with pairwise independence.
An open ray with negative population moment is eventually avoided. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → Point}

def empiricalMean (X : ℕ → Ω → Point) (n : ℕ) (ω : Ω) :=
  sampleMean (fun j => X j ω) n

def empiricalFold (X : ℕ → Ω → Point) (n : ℕ) (ω : Ω) (i : Sign) :=
  sampleFolds (fun j => X j ω) n i

theorem empirical_measurable (h : ∀ j, AEMeasurable (X j) μ) (n : ℕ) :
    AEMeasurable (empiricalMean X n) μ := by
  have h' : AEMeasurable (fun ω j => X j ω) μ := AEMeasurable.of_eval h
  exact (sample_continuous n).measurable.comp_aemeasurable h'

variable (hX : finiteFirst μ (X 0))
    (hi : Pairwise fun j k => IndepFun (X j) (X k) μ)
    (hd : ∀ j, IdentDistrib (X j) (X 0) μ μ)
include hX hi hd

theorem fold_strong_law :
    ∀ᵐ ω ∂μ, ∀ i : Sign,
      Tendsto (fun n => empiricalFold X n ω i) atTop (𝓝 (moments μ (X 0) i)) := by
  apply ae_all_iff.mpr
  intro i
  have hf := (fold_cont i).measurable
  exact strong_law_ae_real (fun j => fold i ∘ X j) (hX.fold i)
    (fun _ _ hjk => (hi hjk).comp hf hf) (fun j => (hd j).comp hf)

theorem tripod_strong_law :
    ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalMean X n ω) atTop (𝓝 (meanP μ (X 0))) := by
  filter_upwards [fold_strong_law hX hi hd] with ω hω
  exact bary_tendsto (fun n => sample_feasible (fun j => X j ω) n) (moments_feasible hX) hω

theorem sticky_strong_law (h : ∀ i, moments μ (X 0) i < 0) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, empiricalMean X n ω = O := by
  filter_upwards [fold_strong_law hX hi hd] with ω hω
  have he : ∀ᶠ n in atTop, ∀ i, empiricalFold X n ω i < 0 :=
    eventually_all.mpr fun i => (hω i).eventually_lt_const (h i)
  filter_upwards [he] with n hn
  exact bary_origin.mpr fun i => (hn i).le

theorem active_strong_law {k : Sign} (h : 0 < moments μ (X 0) k) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, 0 < empiricalFold X n ω k ∧
      empiricalMean X n ω = branch k (empiricalFold X n ω k) := by
  filter_upwards [fold_strong_law hX hi hd] with ω hω
  filter_upwards [(hω k).eventually_const_lt h] with n hn
  exact ⟨hn,(bary_active (sample_feasible (fun j => X j ω) n) hn).trans (branch_pos k hn).symm⟩

/-- The formula includes the partially sticky case in which the remaining
fold has expectation zero. Its observed sign can still change. -/
theorem clipped_strong_law {k : Sign} (h : ∀ i, i ≠ k → moments μ (X 0) i < 0) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, empiricalMean X n ω = branch k (empiricalFold X n ω k) := by
  filter_upwards [fold_strong_law hX hi hd] with ω hω
  have he : ∀ᶠ n in atTop, ∀ i, i ≠ k → empiricalFold X n ω i ≤ 0 := by
    apply eventually_all.mpr
    intro i
    by_cases e : i = k
    · exact Eventually.of_forall fun _ hne => (hne e).elim
    filter_upwards [(hω i).eventually_lt_const (h i e)] with _ hneg
    exact fun _ => hneg.le
  filter_upwards [he] with n hn
  exact bary_clipped (sample_feasible (fun j => X j ω) n) hn

end Tripod
