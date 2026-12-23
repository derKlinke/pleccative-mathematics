module
public import Tripod.Analysis.Functions

/-! Evaluation of the ordered Taylor series at the two nonidentity units.
Complex numbers enter only through the real third-root-of-unity filter. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point Filter Topology

theorem star_isometry : Isometry starP := by
  apply Isometry.of_dist_eq
  intro x y
  change d _ _ = d _ _
  cases x <;> cases y <;> simp [starP,d,radius]

theorem star_power (x : Point) (n : ℕ) : starP (power x n) = power (starP x) n := by
  induction n with
  | zero => simp [power,starP,unit]
  | succ n ih => rw [power,power,star_product,ih]

theorem star_term (x : Point) (n : ℕ) : starP (term x n) = term (starP x) n := by
  rw [term,star_product,star_power,term]
  simp [starP]

theorem star_prefix (x : Point) (n : ℕ) :
    starP (partials (term x) n) = partials (term (starP x)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [partials,star_sum,ih,star_term,partials]

theorem star_exp (x : Point) : starP (expP x) = expP (starP x) := by
  have h := star_isometry.continuous.continuousAt.tendsto.comp (expP_limit x)
  simp only [Function.comp_def,star_prefix] at h
  exact tendsto_nhds_unique h (expP_limit _)

theorem partial_distance_three (n : ℕ) (hn : 3 ≤ n) :
    dist (partials (term (U 1)) 3) (partials (term (U 1)) n) < 0.22 := by
  have h := prefix_bound (term (U 1)) 3 n hn
  have e := exp_error (U 1) n
  have f : (∑ j ∈ Finset.range 3, radius (term (U 1) j)) = 5/2 := by
    simp_rw [term_size]
    norm_num [Finset.sum_range_succ,radius,U,Nat.factorial]
  rw [f] at h
  have r : radius (U 1) = 1 := rfl
  rw [r] at e
  linarith [Real.exp_one_lt_d9,dist_nonneg (x := partials (term (U 1)) n) (y := expP (U 1))]

theorem unit_prefix_ray {n : ℕ} (hn : 3 ≤ n) :
    label (partials (term (U 1)) n) = 2 := by
  have he := partial_distance_three n hn
  rw [negative_prefix] at he
  have h := fold_short 2 (ray 2 (1/2) (by norm_num)) (partials (term (U 1)) n)
  apply Eq.symm
  apply fold_pos_label
  have f : fold 2 (ray 2 (1/2) (by norm_num)) = 1/2 := by simp [fold]
  rw [f] at h
  have hm : d (ray 2 (1/2) (by norm_num)) (partials (term (U 1)) n) < 0.22 := he
  linarith [(abs_le.mp h).2]

def phaseTerm (n : ℕ) : ℝ := (if n % 3 = 2 then 1 else -1) / n.factorial

theorem unit_term_fold (n : ℕ) : fold 2 (term (U 1) n) = phaseTerm n := by
  have e : (2:Sign) = n ↔ n % 3 = 2 := by
    rw [← ZMod.val_natCast,← show (2:Sign).val = 2 by decide]
    exact ⟨fun h => congrArg ZMod.val h.symm,
      fun h => by simpa only [ZMod.natCast_zmod_val] using congrArg (fun m : ℕ => (m:Sign)) h.symm⟩
  simp [term,U,power_ray,times,fold,phaseTerm,e,ite_div,neg_div]

theorem unit_prefix_fold (n : ℕ) (hn : 2 ≤ n) :
    fold 2 (partials (term (U 1)) n) =
    2 + ∑ j ∈ Finset.range n, phaseTerm j := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [partials,term,U,power_ray,times,plus,fold,Finset.sum_range_succ,phaseTerm,
      Nat.factorial]
  | succ n hn ih =>
    have a : onPair 2 (label (term (U 1) n)) (partials (term (U 1)) n) := by
      rcases hn.eq_or_lt with e|e
      · subst n
        norm_num [partials,term,U,power_ray,times,plus,onPair,Nat.factorial]
      · have f := unit_prefix_ray (n := n) e
        cases h : partials (term (U 1)) n with
        | O => trivial
        | ray i r hr => rw [h] at f; exact Or.inl f
    have b : onPair 2 (label (term (U 1) n)) (term (U 1) n) := by
      cases term (U 1) n <;> simp [label,onPair]
    rw [partials,fold_linear a b,ih,unit_term_fold,Finset.sum_range_succ,add_assoc]

def cubicPhase : ℂ := ⟨-1/2,Real.sqrt 3/2⟩

theorem cubicPhase_cube : cubicPhase ^ 3 = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [cubicPhase,pow_succ,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [congrArg (fun x => x * Real.sqrt 3) hs]

theorem cubicPhase_coeff (n : ℕ) :
    (4 * (cubicPhase * cubicPhase ^ n).re - 1) / 3 = if n % 3 = 2 then 1 else -1 := by
  have e : cubicPhase ^ n = cubicPhase ^ (n % 3) := by
    calc
      _ = cubicPhase ^ (n % 3 + 3 * (n/3)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,cubicPhase_cube,one_pow,mul_one]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [e]
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h|h|h
  · norm_num [h,cubicPhase]
  · norm_num [h,cubicPhase,Complex.mul_re]; nlinarith
  · rw [h,← pow_succ',cubicPhase_cube]; norm_num

def unitRadius : ℝ := 2 + (4 * (cubicPhase * Complex.exp cubicPhase).re - Real.exp 1) / 3

/-- Real exponential filter for a sequence of period three. -/
def cubicFilter (z : ℂ) (t : ℝ) :=
  (4 * (z * Complex.exp (cubicPhase * t)).re - Real.exp t) / 3

def filterTerm (z : ℂ) (t : ℝ) (n : ℕ) : ℝ :=
  (4 * (z * cubicPhase ^ n).re - 1) / 3 * (t ^ n / n.factorial)

theorem cubicFilter_sum (z : ℂ) (t : ℝ) :
    HasSum (filterTerm z t) (cubicFilter z t) := by
  have h : HasSum (fun n => (cubicPhase * t) ^ n / n.factorial)
      (Complex.exp (cubicPhase * t)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h' : HasSum (fun n => t ^ n / n.factorial) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hs := (((Complex.reCLM.hasSum (h.mul_left z)).mul_left 4).sub h').div_const 3
  have e (n : ℕ) : (4 * (z * ((cubicPhase * t) ^ n / n.factorial)).re -
      t ^ n / n.factorial) / 3 = filterTerm z t n := by
    rw [filterTerm,← mul_div_assoc,Complex.div_natCast_re,mul_pow,← mul_assoc,
      ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  simpa only [Complex.reCLM_apply,e,cubicFilter] using hs

theorem phase_hasSum : HasSum phaseTerm (unitRadius - 2) := by
  have h : filterTerm cubicPhase 1 = phaseTerm := by
    funext n
    rw [filterTerm,phaseTerm,cubicPhase_coeff,one_pow]
    ring
  simpa [h,cubicFilter,unitRadius] using cubicFilter_sum cubicPhase 1

theorem unitRadius_trig :
    unitRadius = 2 - Real.exp 1/3 -
      2/3 * Real.exp (-1/2) * (Real.cos (Real.sqrt 3/2) +
      Real.sqrt 3 * Real.sin (Real.sqrt 3/2)) := by
  simp only [unitRadius,Complex.mul_re,Complex.exp_re,Complex.exp_im,cubicPhase]
  ring

theorem unitRadius_fold : fold 2 (expP (U 1)) = unitRadius := by
  have h := (fold_cont 2).continuousAt.tendsto.comp (expP_limit (U 1))
  have e := phase_hasSum.tendsto_sum_nat.const_add (2:ℝ)
  rw [add_sub_cancel] at e
  apply tendsto_nhds_unique_of_eventuallyEq h e
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact unit_prefix_fold n hn

theorem unitRadius_approx (n : ℕ) (hn : 2 ≤ n) :
    |(2 + ∑ j ∈ Finset.range n, phaseTerm j) - unitRadius| +
      (∑ j ∈ Finset.range n, (1:ℝ) / j.factorial) ≤ Real.exp 1 := by
  rw [← unit_prefix_fold n hn,← unitRadius_fold]
  have e := exp_error (U 1) n
  simp_rw [term_size] at e
  simp only [show radius (U 1) = 1 from rfl,one_pow] at e
  exact (add_le_add_left (fold_short 2 _ _) _).trans e

theorem unitRadius_bounds :
    0.298434491 < unitRadius ∧ unitRadius < 0.298434492 := by
  have h := unitRadius_approx 13 (by decide)
  norm_num [phaseTerm,Finset.sum_range_succ,Nat.factorial] at h
  have e := abs_le.mp (le_sub_iff_add_le.mpr h)
  constructor <;> linarith [Real.exp_one_lt_d9]

theorem unitRadius_pos : 0 < unitRadius := by linarith [unitRadius_bounds.1]

theorem exp_second_unit : expP (U 1) = ray 2 unitRadius unitRadius_pos := by
  obtain ⟨r,hr,he,_,_⟩ := negative_exp
  have hf := unitRadius_fold
  rw [he] at hf
  simp [fold] at hf
  rw [he]
  exact by simp [hf]

theorem exp_third_unit : expP (U 2) = ray 1 unitRadius unitRadius_pos := by
  have h := star_exp (U 1)
  rw [exp_second_unit] at h
  simpa [starP,U,show -(2:Sign) = 1 by decide,show -(1:Sign) = 2 by decide] using h.symm

end Tripod
