module
import Tripod

open Tripod Tripod.Point

-- Section 2. Reading two distances on three rulers.
example :
    let a := ray 0 7 (by norm_num)
    let p := ray 2 3 (by norm_num)
    |fold 0 a - fold 0 p| = 10 ∧ |fold 1 a - fold 1 p| = 4 ∧
      |fold 2 a - fold 2 p| = 10 ∧ d a p = 10 := by
  norm_num [fold, d, show (0 : Sign) ≠ 2 by decide,
    show (2 : Sign) ≠ 0 by decide, show (1 : Sign) ≠ 2 by decide]

-- Section 2. Solving (z times B₂) plus A₇ = A₃, including exhaustiveness.
example :
    {z : Point | (z ⊗ₚ ray 1 2 (by norm_num)) ⊕ₚ ray 0 7 (by norm_num) =
      ray 0 3 (by norm_num)} = {ray 0 2 (by norm_num), ray 1 2 (by norm_num)} := by
  rw [mixed (by simp), diff_in _ _ _ (by norm_num), (others_two _ _).1,
      Set.image_insert_eq, Set.image_singleton, division_formula, division_formula]
  norm_num [show (2 : Sign) - 1 = 1 by decide]

example : diff (ray 0 3 (by norm_num)) (ray 0 7 (by norm_num)) =
    {ray 1 4 (by norm_num), ray 2 4 (by norm_num)} := by
  rw [diff_in _ _ _ (by norm_num), (others_two _ _).1]
  norm_num

example : diff (ray 2 3 (by norm_num)) (ray 0 7 (by norm_num)) =
    {ray 2 10 (by norm_num)} := by
  rw [diff_across _ _ (by decide)]
  norm_num

example : divide (ray 0 12 (by norm_num)) (ray 1 3 (by norm_num)) (by simp) =
    ray 2 4 (by norm_num) := by
  rw [division_formula]
  have h : (0 : Sign) - 1 = 2 := by decide
  rw [h]; norm_num

example : roots 2 (ray 1 9 (by norm_num)) = {ray 2 3 (by norm_num)} := by
  have h : (2 : Sign) = -1 := by decide
  have r : (9 : ℝ) ^ (↑(2 : ℕ) : ℝ)⁻¹ = 3 := by
    norm_num
  rw [square_roots, h]
  simp only [rootAt, r]

example : roots 3 (ray 2 8 (by norm_num)) = ∅ :=
  roots_none _ (by decide) (by decide) (by decide)

example : power (ray 1 2 (by norm_num)) 3 = ray 0 8 (by norm_num) := by
  rw [cube]; norm_num

-- Section 3. The (3,4) example, with a change of ray.
example :
    let a := ray 0 3 (by norm_num)
    let p := ray 2 4 (by norm_num)
    let b := ray 1 4 (by norm_num)
    lengthV (col a p) = 5 ∧ lengthV (col a b) = 5 ∧ D (col a p) (col a b) = 8 ∧
      dot [false,true] (col a p) (col a p) = ray 0 25 (by norm_num) := by
  norm_num [lengthV, D, Fintype.sum_bool, col, radius, d, dot, reduce, starP, times,
    plus, show (2 : Sign) ≠ 1 by decide]
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num, show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
  exact ⟨rfl, rfl⟩

-- Section 4. The diagonal products have equal radii and different labels.
example : detRel paradoxA = {ray 0 2 (by norm_num)} := by
  change diff (unit ⊗ₚ unit) (unit ⊗ₚ U 1) = _
  rw [unit_times, unit_times]
  unfold unit U
  rw [diff_across _ _ (by decide)]
  norm_num

-- The two solutions of the opening equation give two preimages under a shear.
example :
    let x := ray 0 7 (by norm_num)
    let y := ray 0 3 (by norm_num)
    mult₂ shear (col (ray 1 4 (by norm_num)) x) = col y x ∧
    mult₂ shear (col (ray 2 4 (by norm_num)) x) = col y x := by
  constructor <;> funext i <;> rw [mult₂_apply] <;> cases i <;>
    norm_num [shear, mat2, col, plus, show (2 : Sign) ≠ 0 by decide]

-- The additive coordinate swap with multipliers B₂ and P₃.
example : detR (mat2 O (ray 1 2 (by norm_num)) (ray 2 3 (by norm_num)) O) = -6 := by
  norm_num [detR_formula, mat2, radius]

-- A matrix with a two-sided inverse can still kill a nonzero column.
example : mm paradoxA invA = eye ∧ mm invA paradoxA = eye ∧
    hasNull paradoxA ∧ O ∉ detRel paradoxA :=
  ⟨inverse_paradox.1, inverse_paradox.2, paradox_null, paradox_det⟩

example : ¬ hasNull shear ∧ Function.Surjective (mult₂ shear) ∧
    ¬ Function.Injective (mult₂ shear) :=
  ⟨by rw [kernel_criterion, shear_regular]; norm_num, shear_surjective, shear_not_injective⟩

example : specP (mult₂ (mat2 O unit unit O)) = {unit} := swap_unique

example : specP (applyM (List.finRange 3) (shiftMatrix 2 (U 1))) = ∅ := by
  rw [shift_action, spectrum_empty]

example : specP (mult₂ threeMatrix) =
    {unit, ray 0 4 (by norm_num), ray 0 5 (by norm_num)} := threeMatrix_spectrum

-- Section 6. Three quadrants meet at (A₂,o). Their tangential
-- derivatives agree, although their inward derivatives can differ.
example :
    let p : Vec (Fin 2) := ![ray 0 3 (by norm_num), ray 2 4 (by norm_num)]
    let r : RPair := ![2,0]
    squareGradient p ![0,0] r = ![-2,8] ∧ squareGradient p ![0,1] r = ![-2,8] ∧
    squareGradient p ![0,2] r = ![-2,-8] ∧ project ![0,0] p = ![p 0,O] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [squareGradient_apply, project, projectR, chart, fold, branch,
      show (0 : Sign) ≠ 2 by decide, show (1 : Sign) ≠ 2 by decide]

-- Section 6. The entire illustrated square lies in the same Jacobian region.
example {a b : ℝ} (ha : a ∈ Set.Icc (1:ℝ) 2) (hb : b ∈ Set.Icc (3:ℝ) 4) :
    actionR paradoxA ![0,0] ![a,b] = ![a+b,b-a] ∧
      (fderiv ℝ (actionR paradoxA ![0,0]) ![a,b]).det = 2 := by
  obtain ⟨a₁, a₂⟩ := ha
  obtain ⟨b₁, b₂⟩ := hb
  have h : ![a,b] ∈ cell (jacBlock paradoxA ![0,0] ![0,0]) := by
    rw [paradox_block]
    constructor <;> intro i <;> fin_cases i <;> simp [asLinear_mul] <;> linarith
  refine ⟨?_, paradox_jacobian (by simp; linarith) (by simp; linarith)⟩
  rw [cell_radii _ _ _ h, paradox_block]
  funext i
  fin_cases i <;> simp [asLinear_mul]
  ring

-- On this region the ordinary Jacobian is nonzero, even though the
-- determinant of radii vanishes and there is a nonzero null vector.
example : detR paradoxA = 0 ∧
    (fderiv ℝ (actionR paradoxA ![0,0]) ![1,2]).det = 2 :=
  ⟨(kernel_criterion _).mp paradox_null,
    paradox_jacobian (r := ![1,2]) (by norm_num) (by norm_num)⟩

example : ¬ DifferentiableAt ℝ (actionR shear ![0,1]) ![1,1] := shear_cusp

-- Section 9. Normalize (A₃,P₄) to put it on the arc X₀Y₂.
open Real in
example : arc 0 2 (arccos (3/5)) =
    (ray 0 (3/5) (by norm_num), ray 2 (4/5) (by norm_num)) := by
  unfold arc
  rw [cos_arccos (by norm_num) (by norm_num), sin_arccos,
    show 1 - (3/5 : ℝ)^2 = (4/5)^2 by norm_num,
    sqrt_sq (by norm_num : (0:ℝ) ≤ 4/5), branch_pos _ (by norm_num), branch_pos _ (by norm_num)]

-- At time 3π/4 the first coordinate depends on which way we left Y₀.
open Real in
example (j : Sign) :
    (via 0 0 j).f (3*π/4) = (branch j (√2/2),branch 0 (√2/2)) := by
  have h : ¬ 3*π/4 ≤ Q := by unfold Q; linarith [pi_pos]
  simp only [via, Route.join, Route.reverse, forward, ite_eq_right h,
    show Q - (3*π/4 - Q) = π/4 by unfold Q; ring, arc, cos_pi_div_four, sin_pi_div_four]

-- Section 10. A single incoming pulse has total intensity one.
example :
    let v : Amplitude := fun i => if i = 0 then 1 else 0
    scatter v 0 = -1/3 ∧ scatter v 1 = 2/3 ∧ scatter v 2 = 2/3 ∧
      intensity (scatter v) = 1 := by
  norm_num [scatter_formula, total, intensity, show (2:Sign) ≠ 0 by decide]

-- Section 11. The ball starts on A, then reaches both other rays.
open MeasureTheory in
example :
    let x := ray 0 3 (by norm_num)
    lengthMeasure.real (Metric.ball x 2) = 4 ∧ lengthMeasure.real (Metric.ball x 5) = 12 := by
  simp only [Measure.real, length_ball _ (by norm_num : (0:ℝ) ≤ 2),
    length_ball _ (by norm_num : (0:ℝ) ≤ 5), radius]
  norm_num

-- Section 12. The Jacobian pictured in Section 6 doubles the area of E.
open MeasureTheory in
example :
    let E : Set RPair := Set.Icc ![1,3] ![2,4]
    volume E = 1 ∧ volume (actionR paradoxA ![0,0] '' E) = 2 := by
  intro E
  have h : E ⊆ cell (jacBlock paradoxA ![0,0] ![0,0]) := by
    intro r hr
    have bounds := And.intro (And.intro (hr.1 0) (hr.1 1)) (And.intro (hr.2 0) (hr.2 1))
    norm_num at bounds
    rw [paradox_block]
    constructor <;> intro i <;> fin_cases i <;> simp [asLinear_mul] <;> linarith
  have e : volume E = 1 := by
    norm_num [E, Real.volume_Icc_pi, Fin.prod_univ_two]
  rw [cell_image_volume _ _ _ h, paradox_block, e]
  norm_num [Matrix.det_fin_two]

open MeasureTheory in
example : (∫ x in Metric.ball O 1, radius x ^ 2 ∂lengthMeasure) = 1 := by
  rw [radial_moment 2 zero_le_one]
  norm_num

example {b : Amplitude} (hb : b ∈ balanced) :
    starPair (oscillation (Real.pi/2) 1 1 0) (oscillation (Real.pi/2) 0 2 b) = 0 :=
  distinct_modes hb

example : areaMeasure.real (disc 1) = 9 * Real.pi / 4 := by
  rw [disc_area_real zero_le_one]
  ring

example : deriv (fun r => areaMeasure.real (disc r)) 1 =
    9 * ∫ t in (0:ℝ)..Q, speed t := area_derivative_unit

-- Section 13. Three observations Aₐ, B₄, P₄. All three folded
-- averages and the exact location of the mean hold for any positive a.
example {a : ℝ} (ha : 0 < a) :
    let x : ℕ → Point := fun j => if j = 0 then ray 0 a ha
      else if j = 1 then ray 1 4 (by norm_num) else ray 2 4 (by norm_num)
    sampleFolds x 3 0 = (a-8)/3 ∧ sampleFolds x 3 1 = -a/3 ∧
      sampleFolds x 3 2 = -a/3 ∧ sampleMean x 3 = branch 0 ((a-8)/3) := by
  intro x
  have m : ∀ i, sampleFolds x 3 i = if i = 0 then (a-8)/3 else -a/3 := by
    intro i
    have h : ∀ j : Sign, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases h i with rfl | rfl | rfl <;>
      norm_num [sampleFolds, Finset.sum_range_succ, x, fold,
        show (0 : Sign) ≠ 2 by decide, show (2 : Sign) ≠ 0 by decide,
        show (1 : Sign) ≠ 2 by decide, show (2 : Sign) ≠ 1 by decide]
    ring
  have h : ∀ i, i ≠ 0 → sampleFolds x 3 i ≤ 0 := by
    intro i hi
    rw [m, ite_eq_right hi]
    linarith
  rw [sampleMean, bary_clipped (sample_feasible _ _) h]
  norm_num [m, show (2:Sign) ≠ 0 by decide]

example :
    let a := ray 0 7 (by norm_num)
    let b := ray 1 4 (by norm_num)
    let p := ray 2 4 (by norm_num)
    ((a ⊕ₚ b) ⊕ₚ p) = U 2 ∧ a ⊕ₚ (b ⊕ₚ p) = a ∧
      sampleRisk (fun j => if j = 0 then a else if j = 1 then b else p) 3 O = 27 := by
  norm_num [sampleRisk, Finset.sum_range_succ, d, radius, U, plus,
    show (0 : Sign) ≠ 2 by decide, show (1 : Sign) ≠ 2 by decide]

-- Standardized variance, one hundred observations and error at least one half.
open MeasureTheory ProbabilityTheory in
example {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Point} (hx : finiteSecond μ (X 0))
    (hi : Pairwise fun j k => IndepFun (X j) (X k) μ)
    (hd : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hv : varianceP μ (X 0) = 1) :
    μ.real {ω | 1/2 ≤ d (empiricalMean X 100 ω) (meanP μ (X 0))} ≤ 1/25 := by
  have h := empirical_chebyshev hx hi hd (n := 100) (t := 1/2) (by decide) (by norm_num)
  norm_num [hv] at h
  exact h

-- The closing triangle has sides 7, 4, 4. Both oblique directions have
-- squared length one, and the weighted sum vanishes in each coordinate.
example :
    let x : ℝ := -7/8
    let y : ℝ := Real.sqrt 15 / 8
    x^2 + y^2 = 1 ∧ x^2 + (-y)^2 = 1 ∧ 7 + 4*x + 4*x = 0 ∧ 4*y + 4*(-y) = 0 := by
  dsimp
  rw [neg_sq, div_pow (Real.sqrt 15), Real.sq_sqrt (by norm_num)]
  norm_num

example : meanP (unitLaw fun _ => 1/3) id = O ∧ varianceP (unitLaw fun _ => 1/3) id = 1 :=
  ⟨uniform_unit_mean,uniform_unit_variance⟩

example {p : Sign → ℝ} (h : probWeights p) (hp : p 2 = 3/4) :
    meanP (unitLaw p) id = ray 2 (1/2) (by norm_num) ∧ varianceP (unitLaw p) id = 3/4 := by
  have hm : meanP (unitLaw p) id = ray 2 (1/2) (by norm_num) := by
    rw [unitLaw_active h (show 1/2 < p 2 by linarith),hp]
    norm_num [branch]
  refine ⟨hm,?_⟩
  rw [unitLaw_variance h,hm]
  norm_num [radius]

open MeasureTheory ProbabilityTheory Filter in
example {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Point} (hd : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hi : Pairwise fun j k => IndepFun (X j) (X k) μ)
    (h : IdentDistrib (X 0) id μ (unitLaw fun _ => 1/3)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, empiricalMean X n ω = O := by
  have hf : finiteFirst μ (X 0) := ⟨h.aemeasurable_fst,
    (h.comp radius_cont.measurable).integrable_iff.mpr (integrable_unitLaw _ _)⟩
  refine sticky_strong_law hf hi hd fun i => ?_
  have e : moments μ (X 0) i = moments (unitLaw fun _ => 1/3) id i :=
    (h.comp (fold_cont i).measurable).integral_eq
  rw [e,unitLaw_moments uniform_weights]
  norm_num

open MeasureTheory ProbabilityTheory in
example {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Point} (hd : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hi : Pairwise fun j k => IndepFun (X j) (X k) μ)
    (h : IdentDistrib (X 0) id μ (unitLaw fun _ => 1/3)) :
    (∫ ω, d (empiricalMean X 100 ω) O ^ 2 ∂μ) ≤ 1/100 := by
  have hx : finiteSecond μ (X 0) := ⟨h.aemeasurable_fst,
    (h.comp (radius_cont.pow 2).measurable).integrable_iff.mpr (integrable_unitLaw _ _)⟩
  have e : meanP μ (X 0) = O := by
    apply (mean_origin _ _).mpr
    intro i
    have m : moments μ (X 0) i = moments (unitLaw fun _ => 1/3) id i :=
      (h.comp (fold_cont i).measurable).integral_eq
    rw [m,unitLaw_moments uniform_weights]
    norm_num
  have v : varianceP μ (X 0) = 1 := by
    rw [variance_identity hx,e]
    have u := (h.comp (radius_cont.pow 2).measurable).integral_eq
    simp only [Function.comp_apply,Pi.pow_apply,id_eq] at u
    rw [u,integral_unitLaw uniform_weights]
    simp [U,radius]
  have b := (empirical_risk_bound hx hi hd (n := 100) (by decide)).2
  simpa [e,v] using b

example : varianceP (unitLaw fun _ => 1/3) id < pairVariance (unitLaw fun _ => 1/3) := by
  rw [uniform_unit_variance,uniform_unit_pair]
  norm_num

example : (specP (mult₂ threeMatrix)).ncard = 3 := spectrum_bound_sharp

example (A : M₂) : (specP (mult₂ A)).ncard ≤ (specP (mult₂ threeMatrix)).ncard := by
  rw [spectrum_bound_sharp]
  exact spectrum_bound_three A

example : ¬ ∃ A : M₂, specP (mult₂ A) = ∅ := by
  rintro ⟨A,hA⟩
  exact (spectrum_nonempty A).ne_empty hA

example : ∃ A : M₂, (specP (mult₂ A)).ncard = 2 :=
  (spectrum_all_sizes 2).mpr (by decide)

example (A : Mat (Fin 3) (Fin 3)) :
    (specP (applyM [0,1,2] A)).Finite ∧ (specP (applyM [0,1,2] A)).ncard ≤ 576 := by
  simpa using finite_spectrum A [0,1,2] (by decide) (by decide)

example : specP (applyM [0,1,2] (orderMatrix unit)) ≠
    specP (applyM [1,0,2] (orderMatrix unit)) := by
  intro e
  exact ordered_kernel_trivial (e.symm ▸ reordered_zero_eigen)

-- Section 7. Six successive terms leave a radius of 3/10 on ray P.
example :
    let p := partials (term (U 1))
    p 1 = unit ∧ p 2 = O ∧ p 3 = ray 2 (1/2) (by norm_num) ∧
      p 4 = ray 2 (1/3) (by norm_num) ∧ p 5 = ray 2 (7/24) (by norm_num) ∧
      p 6 = ray 2 (3/10) (by norm_num) := by
  norm_num [partials, term, U, power_ray, times, plus, Nat.factorial, unit,
    show (0 : Sign) ≠ 1 by decide, show (2 : Sign) ≠ 0 by decide,
    show (2 : Sign) ≠ 1 by decide]
  norm_num [plus, show (2:Sign) ≠ 3 by decide, show (2:Sign) ≠ 4 by decide,
    show (2:Sign) = 5 by decide]
  decide

-- Section 8. The first four comparisons at π/4 alternate. The general
-- coding theorem also describes every subsequent comparison.
example : List.map (retains (Real.pi/4)) [0,1,2,3] = [false,true,false,true] := by
  rw [pi_over_four_code]
  decide

-- Bound all nine displayed lengths by half a unit in the fifth decimal.
open Real in
example :
    let close := fun a b : ℝ => |a - b| < 0.000005
    let r := fun k => radius (orderedPrefix (π/4) k)
    let a := taylorSize (π/4)
    close (r 0) 0.21460 ∧ close (a 2) 0.30843 ∧ close (r 1) 0.09382 ∧
    close (a 3) 0.08075 ∧ close (r 2) 0.01308 ∧ close (a 4) 0.01585 ∧
    close (r 3) 0.00278 ∧ close (a 5) 0.00249 ∧ close (r 4) 0.00029 := by
  have ht : π/4 ∈ unitZeros 1 :=
    ⟨⟨by positivity, by linarith [pi_lt_four]⟩, pi_over_four_zero.1⟩
  have hr : radius (orderedPrefix (π/4) 0) = 1 - π/4 := by
    rw [initial_prefix ht.1]; rfl
  have step (k : ℕ) := (zero_recursion ht k).1
  have e₀ := step 0
  have e₁ := step 1
  have e₂ := step 2
  have e₃ := step 3
  norm_num [pi_over_four_code, stepSign, alternatingCode] at e₀ e₁ e₂ e₃
  have lo : 0.78539816 ≤ π/4 := by linarith [pi_gt_d20]
  have hi : π/4 ≤ 0.78539817 := by linarith [pi_lt_d20]
  have bound (n : ℕ) := And.intro (taylor_mono (by norm_num) lo n)
    (taylor_mono (by positivity) hi n)
  have hb := And.intro (bound 2) (And.intro (bound 3) (And.intro (bound 4) (bound 5)))
  norm_num [taylorSize, Nat.factorial] at hb e₀ e₁ e₂ e₃ ⊢
  simp only [abs_lt]
  constructor <;> repeat' first | constructor | linarith

-- The length bound from ten bits, before discarding inadmissible codes.
example : (2:ℝ)^10 * (12 / (Nat.factorial (10+2) : ℝ)) < 0.000026 := by
  norm_num [Nat.factorial]

example : 0.298434491 < radius (expP (U 2)) ∧ radius (expP (U 2)) < 0.298434492 := by
  rw [exp_third_unit]
  exact unitRadius_bounds

example : expP (U 1) ⊕ₚ expP (U 2) = O := by
  rw [exp_second_unit,exp_third_unit]
  exact cancel unitRadius_pos (by decide)

-- The all-switch sequence is a valid itinerary.
example : expP (branch 1 (codeRoot fun _ => false)) = O :=
  codeRoot_zero (by simp [admissible])

example : Cardinal.mk (unitZeros 2) = Cardinal.mk ℝ :=
  unitZeros_symmetry ▸ zero_cardinality

example : ¬(unitZeros 1).Countable := unitZeros_uncountable

example : Nonempty (cantorSet ≃ₜ unitZeros 2) := by
  rw [unitZeros_symmetry]
  exact zero_cantor

example : IsClosed (unitZeros 1) := zero_compact.isClosed

example : dimH (unitZeros 2) = 0 := by
  rw [unitZeros_symmetry, zero_dimension]

example : MeasureTheory.volume (unitZeros 2) = 0 := by
  rw [unitZeros_symmetry, unitZeros_null]

example : IsLeast (unitZeros 2) (codeRoot leftCode) := by
  rw [unitZeros_symmetry]
  exact first_zero

example {t : ℝ} (ht : t ∈ unitZeros 1) : 0.765509925 < t ∧ t < 0.785856178 :=
  zero_interval ht

example {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (he : 2*t + Real.exp (-t) = 2) :
    t ∈ unitZeros 2 := by
  rw [unitZeros_symmetry]
  exact ⟨ht, switch_zero ht he⟩

example : AdditiveP starP := star_sum

example {f : Point → Point} (h : AdditiveP f) (hu : f unit = unit) :
    f = id ∨ f = starP := additive_unital h hu

example {f : Point → Point} (h : AdditiveP f) : Continuous f :=
  additive_continuous h

example {f : Point → Point} (h : AdditiveP f) (hu : f unit ≠ O) :
    Function.Bijective f := additive_bijective h hu

example : AdditiveMap (applyM [false,true] eye) := by
  apply (matrix_additive_iff _ (by decide) (by decide) _).mpr
  intro i j k
  cases i <;> cases j <;> cases k <;> simp [eye,mat2]

example : ¬ AdditiveMap (applyM [false,true] (mat2 unit unit O O)) := by
  intro h
  have hs := (matrix_additive_iff _ (by decide) (by decide) _).mp h
  have e : false = true := hs false false true (by simp [mat2,unit]) (by simp [mat2,unit])
  contradiction

example (f : Vec Bool → Vec Bool) (hf : LinearP f) :
    ∃! A, RowSparse A ∧ applyM [false,true] A = f :=
  (linear_representation [false,true] (by decide) (by decide) f).mp hf

example (F : Vec (Fin 5) → Vec (Fin 5)) (h : AdditiveMap F) :
    Function.Injective F ↔ Function.Surjective F := by
  rw [← mapDet_injective_iff h, ← mapDet_surjective_iff h]

example {A : M₂} (h : RowSparse A) : detR A ≠ 0 ↔ Function.Bijective (mult₂ A) := by
  rw [← mapDet_two]
  exact mapDet_ne_iff (sparse_additive [false,true] (by decide) (by decide) h)

example {A : M₂} (h : RowSparse A) (B : M₂) :
    detR (mm A B) = detR A * detR B := by
  rw [← mapDet_two, ← mapDet_two, ← mapDet_two]
  exact mapDet_product [false,true] (by decide) (by decide) h B

example : Nonempty (UnitGraph ≃ₜ UnitCircle) := unitGraph_homeomorphism

example : Nat.card CircleIso = 2 * (3 * 2) ^ 2 := circle_symmetry_count

example (e : ℝ → CircleIso) (h : ∀ x, Continuous fun t => (e t).val x) :
    e Real.pi = e 0 := circle_isometric_family e h _ _

-- A uniform gap on both nonidentity rays.
example (t : ℝ) (ht : t ∈ Set.Icc (0.768374256:ℝ) 0.785393117) : t ∉ unitZeros 2 := by
  rw [unitZeros_symmetry]
  intro h
  exact (zero_gap h).elim (not_lt_of_ge ht.1) (not_lt_of_ge ht.2)

example : expP (branch 1 (Real.pi / 4)) = O := pi_over_four_zero.1

example : expP (branch 2 (Real.pi / 4)) = O := pi_over_four_zero.2

example (n : ℕ) : retains (Real.pi / 4) (2*n + 1) = true := by
  rw [pi_over_four_code]
  simp only [alternatingCode, decide_eq_true_eq]
  omega

-- Associativity and commutativity of the product follow from the axioms.
example {A B : Point → Point → Point} (h : ScalarAxioms A B) (x y : Point) :
    B x y = B y x := by
  rw [((scalar_characterization A B).mp h).2]
  exact times_comm _ _

example {A B : Point → Point → Point} (h : ScalarAxioms A B) (x y z : Point) :
    B (B x y) z = B x (B y z) := by
  rw [((scalar_characterization A B).mp h).2]
  exact times_assoc _ _ _

-- For edge length π/2 the eigenvalues are the positive integer squares.
example (u : ℝ) : starEigenvalue (Real.pi/2) u ↔
    ∃ n : ℕ, 0 < n ∧ u = (n:ℝ)^2 := by
  have hR : 0 < Real.pi / 2 := by positivity
  rw [star_spectrum hR]
  simp [show 2 * (Real.pi/2) = Real.pi by ring, Real.pi_ne_zero]

example : Module.finrank ℝ (Submodule.span ℝ (starSolutions (Real.pi/2) 1)) = 1 := by
  let m (u : ℝ) := Module.finrank ℝ (Submodule.span ℝ (starSolutions (Real.pi/2) u))
  have h := star_multiplicity (R := Real.pi/2) (by positivity) (n := 1) (by decide)
  change m ((↑(1:ℕ) * Real.pi / (2 * (Real.pi/2)))^2) = _ at h
  change m 1 = 1
  simpa [show 2 * (Real.pi/2) = Real.pi by ring, Real.pi_ne_zero] using h

example : Module.finrank ℝ (Submodule.span ℝ (starSolutions (Real.pi/2) 4)) = 2 := by
  let m (u : ℝ) := Module.finrank ℝ (Submodule.span ℝ (starSolutions (Real.pi/2) u))
  have h := star_multiplicity (R := Real.pi/2) (by positivity) (n := 2) (by decide)
  change m ((↑(2:ℕ) * Real.pi / (2 * (Real.pi/2)))^2) = _ at h
  change m 4 = 2
  norm_num [show 2 * (Real.pi/2) = Real.pi by ring, Real.pi_ne_zero] at h
  exact h

-- No restriction on the input radius. The zero fibre is uncountable on
-- a unit segment, yet even the full fibre has dimension and length zero.
example : dimH {x : Point | expP x = O} = 0 := exp_fibre_dimension O
example : lengthMeasure {x : Point | expP x = O} = 0 := exp_fibre_length O
example : IsNowhereDense {x : Point | radius (expP x) = 1} := exp_level_nowhere_dense 1
example (z : ℝ) : dimH {x : ℝ | ∃ c, signedSeries c x = z} = 0 := signed_dimension z
