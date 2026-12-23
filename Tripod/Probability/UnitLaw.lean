module
public import Tripod.Probability.Expectation

/-! Probability measures supported on the three points of the unit sphere. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point MeasureTheory Set
open scoped ENNReal

def unitLaw (p : Sign → ℝ) : Measure Point :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac (U i)

def probWeights (p : Sign → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

variable {p : Sign → ℝ}

theorem unitLaw_probability (h : probWeights p) : IsProbabilityMeasure (unitLaw p) := by
  constructor
  simp only [unitLaw,sum_apply,smul_apply,smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ _),mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => h.1 i),h.2,ENNReal.ofReal_one]

theorem integrable_unitLaw (p : Sign → ℝ) (f : Point → ℝ) : Integrable f (unitLaw p) := by
  apply integrable_finsetSum_measure.mpr
  exact fun _ _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem integral_unitLaw (h : probWeights p) (f : Point → ℝ) :
    ∫ x, f x ∂unitLaw p = ∑ i, p i * f (U i) := by
  rw [unitLaw,integral_finsetSum_measure (integrable_finsetSum_measure.mp
    (integrable_unitLaw p f))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (h.1 i),smul_eq_mul]

theorem unitLaw_second (p : Sign → ℝ) : finiteSecond (unitLaw p) id :=
  ⟨aemeasurable_id,integrable_unitLaw p _⟩

theorem unitLaw_moments (h : probWeights p) (i : Sign) :
    moments (unitLaw p) id i = 2*p i - 1 := by
  rw [moments,integral_unitLaw h]
  have e (j : Sign) : p j * fold i (id (U j)) =
      (if i = j then 2*p j else 0) - p j := by
    by_cases he : i = j <;> simp [fold,U,he]
    ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _),h.2]

theorem unitLaw_origin (h : probWeights p) :
    meanP (unitLaw p) id = O ↔ ∀ i, p i ≤ 1/2 := by
  rw [mean_origin]
  apply forall_congr'
  intro i
  rw [unitLaw_moments h]
  constructor <;> intro <;> linarith

theorem unitLaw_active (h : probWeights p) {i : Sign} (hi : 1/2 < p i) :
    meanP (unitLaw p) id = branch i (2*p i - 1) := by
  let := unitLaw_probability h
  have hp : 0 < moments (unitLaw p) id i := by rw [unitLaw_moments h]; linarith
  rw [mean_active (unitLaw_second p).first hp,← unitLaw_moments h,branch_pos i hp]

theorem unitLaw_variance (h : probWeights p) :
    varianceP (unitLaw p) id = 1 - radius (meanP (unitLaw p) id)^2 := by
  let := unitLaw_probability h
  rw [variance_identity (unitLaw_second p),integral_unitLaw h]
  simp [U,radius,h.2]

theorem uniform_weights : probWeights (fun _ => 1/3) := by
  constructor
  · intro i; norm_num
  · simp [Sign,ZMod.card]

theorem uniform_unit_mean : meanP (unitLaw fun _ => 1/3) id = O :=
  (unitLaw_origin uniform_weights).mpr (by intro i; norm_num)

theorem uniform_unit_variance : varianceP (unitLaw fun _ => 1/3) id = 1 := by
  rw [unitLaw_variance uniform_weights,uniform_unit_mean]
  simp [radius]

/-- Half the mean squared distance of two independent draws, written as
an iterated integral. This can exceed the minimum expected squared loss. -/
def pairVariance (μ : Measure Point) :=
  (∫ x, (∫ y, d y x ^ 2 ∂μ) ∂μ) / 2

theorem unitLaw_risk (h : probWeights p) (i : Sign) :
    risk (unitLaw p) id (U i) = 4*(1-p i) := by
  let := unitLaw_probability h
  rw [risk_formula (unitLaw_second p),integral_unitLaw h,score]
  simp only [id_eq,U,radius,label,one_pow,mul_one,h.2,unitLaw_moments h]
  ring

theorem unitLaw_pair (h : probWeights p) :
    pairVariance (unitLaw p) = 2 * (1 - ∑ i, p i ^ 2) := by
  change (∫ x, risk (unitLaw p) id x ∂unitLaw p) / 2 = _
  rw [integral_unitLaw h]
  simp_rw [unitLaw_risk h]
  have e (i : Sign) : p i * (4 * (1 - p i)) = 4 * (p i - p i ^ 2) := by ring
  simp_rw [e]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,h.2]
  ring

theorem uniform_unit_pair : pairVariance (unitLaw fun _ => 1/3) = 4/3 := by
  rw [unitLaw_pair uniform_weights]
  norm_num [Sign,ZMod.card]

end Tripod
