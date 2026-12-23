module
public import Tripod.Analysis.Decode

/-! The alternating itinerary 0101... has a zero at the exact radius π/4.
The real coding equation is obtained by taking a real part of exp(it). -/
@[expose] public section
noncomputable section
namespace Tripod
open Point Real Set
open Complex (I)

def alternatingCode : Itinerary := fun k => decide (k % 2 = 1)

theorem alternating_admissible : admissible alternatingCode := by
  refine ⟨rfl,?_⟩
  intro k
  simp only [alternatingCode,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem alternating_pair (k : ℕ) :
    stepSign (alternatingCode k) * stepSign (alternatingCode (k+1)) = -1 := by
  simp only [alternatingCode,stepSign,decide_eq_true_eq]
  split_ifs <;> norm_num <;> omega

theorem alternating_sign (k : ℕ) : codeSign alternatingCode k = ((1+I) * I^k).re := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [codeSign]
  | one => norm_num [codeSign,stepSign,alternatingCode,Complex.mul_re]
  | more k ih _ =>
    rw [codeSign,codeSign,mul_assoc,alternating_pair,ih,pow_add,Complex.I_sq,← mul_assoc]
    simp

def trigTerm (t : ℝ) (n : ℕ) : ℝ := ((1+I) * I^n).re * (t ^ n / n.factorial)

theorem trig_sum (t : ℝ) : HasSum (trigTerm t) (cos t - sin t) := by
  have h : HasSum (fun n => ((t:ℂ) * I) ^ n / n.factorial) (Complex.exp (t * I)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have e (n : ℕ) : ((1+I) * ((t * I) ^ n / n.factorial)).re = trigTerm t n := by
    rw [← mul_div_assoc,Complex.div_natCast_re,mul_comm (t : ℂ),mul_pow,← mul_assoc,
      ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,trigTerm]
    ring
  have v : ((1+I) * Complex.exp (t * I)).re = cos t - sin t := by
    rw [Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    simp
  simpa only [Complex.reCLM_apply,e,v] using Complex.reCLM.hasSum (h.mul_left (1+I))

theorem alternating_term (t : ℝ) (k : ℕ) :
    trigTerm t (k+2) = -codeTerm alternatingCode t k := by
  rw [trigTerm,codeTerm,alternating_sign,taylorSize,pow_add,Complex.I_sq,← mul_assoc]
  simp
  ring

theorem alternating_value (t : ℝ) :
    codeValue alternatingCode t = 1 - cos t + sin t := by
  have h := trig_sum t
  have e := (h.summable.sum_add_tsum_nat_add 2).trans h.tsum_eq
  simp only [alternating_term,tsum_neg,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at e
  norm_num [trigTerm,Complex.mul_re] at e
  simp only [codeValue,codeTail,add_zero]
  linarith

theorem pi_over_four_root : codeRoot alternatingCode = π/4 := by
  apply Eq.symm
  apply codeRoot_unique alternatingCode
  · exact ⟨by positivity, by linarith [pi_lt_four]⟩
  · rw [alternating_value,cos_pi_div_four,sin_pi_div_four]
    ring

theorem pi_over_four_zero : expP (branch 1 (π/4)) = O ∧ expP (branch 2 (π/4)) = O := by
  have he : π / 4 ∈ unitZeros 1 := by
    rw [← pi_over_four_root]
    exact ⟨codeRoot_mem _,codeRoot_zero alternating_admissible⟩
  have he' : π / 4 ∈ unitZeros 2 := by rwa [unitZeros_symmetry]
  exact ⟨he.2,he'.2⟩

theorem pi_over_four_code : retains (π/4) = alternatingCode := by
  rw [← pi_over_four_root, recover_code alternating_admissible]

end Tripod
