module
public import Tripod.Analysis.Metric
@[expose] public section
noncomputable section
namespace Tripod
open Point Real Filter Topology

instance : CompleteSpace Point := completeSpace_iff_isComplete_univ.mpr complete_tripod

theorem step_distance (x z : Point) : dist x (x ⊕ₚ z) = radius z :=
  (diff_radius (x := x) (z := z) (y := x ⊕ₚ z) rfl).symm

def partials (a : ℕ → Point) : ℕ → Point
  | 0 => O
  | n+1 => partials a n ⊕ₚ a n

theorem series_limit {a : ℕ → Point} (h : Summable fun n => radius (a n)) :
    ∃! x, Tendsto (partials a) atTop (𝓝 x) := by
  have c : CauchySeq (partials a) := by
    apply cauchySeq_of_summable_dist
    simpa only [partials, step_distance] using h
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete c
  exact ⟨x,hx,fun _ hy => tendsto_nhds_unique hy hx⟩

theorem prefix_bound (a : ℕ → Point) (m n : ℕ) (hm : m ≤ n) :
    dist (partials a m) (partials a n) + (∑ i ∈ Finset.range m, radius (a i)) ≤
      ∑ i ∈ Finset.range n, radius (a i) := by
  induction n, hm using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [Finset.sum_range_succ]
    have h := dist_triangle (partials a m) (partials a n) (partials a (n+1))
    rw [partials, step_distance] at h
    rw [partials]
    linarith

def term (x : Point) (n : ℕ) :=
  ray 0 ((n.factorial : ℝ)⁻¹) (by positivity) ⊗ₚ power x n

theorem radius_power (x : Point) (n : ℕ) : radius (power x n) = radius x ^ n := by
  cases x with
  | O => cases n <;> simp [power, radius, unit]
  | ray i a ha => rw [power_ray]; rfl

theorem radius_product (x y : Point) : radius (x ⊗ₚ y) = radius x * radius y := by
  cases x <;> cases y <;> simp [times, radius]

theorem term_size (x : Point) (n : ℕ) : radius (term x n) = (radius x)^n / n.factorial := by
  rw [term, radius_product, radius_power]
  simp [radius,div_eq_mul_inv,mul_comm]

theorem exp_exists (x : Point) : ∃! y, Tendsto (partials (term x)) atTop (𝓝 y) := by
  apply series_limit
  simp_rw [term_size]
  exact summable_pow_div_factorial _

def expP (x : Point) := (exp_exists x).exists.choose
theorem expP_limit (x : Point) : Tendsto (partials (term x)) atTop (𝓝 (expP x)) :=
  (exp_exists x).exists.choose_spec

theorem size_limit (x : Point) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, radius (term x i)) atTop (𝓝 (exp (radius x))) := by
  simp_rw [term_size]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (summable_pow_div_factorial _).hasSum.tendsto_sum_nat

theorem exp_error (x : Point) (m : ℕ) :
    dist (partials (term x) m) (expP x) + (∑ i ∈ Finset.range m, radius (term x i))
      ≤ exp (radius x) := by
  apply le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.dist (expP_limit x)).add tendsto_const_nhds) (size_limit x)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact prefix_bound _ _ _ hn

theorem origin_exp : expP O = unit := by
  have h := exp_error O 1
  have e : term O 0 = unit := by simp [term, power, unit, times]
  simp [partials, e, radius, unit, Real.exp_zero] at h
  exact h.symm

theorem pos_exp {a : ℝ} (ha : 0 < a) :
    expP (ray 0 a ha) = ray 0 (exp a) (exp_pos _) := by
  let x := ray 0 a ha
  have g (n : ℕ) : posAxis (term x n) := by
    simp [x, term, power_ray, times, posAxis]
  have h (n : ℕ) : posAxis (partials (term x) n) ∧
      radius (partials (term x) n) = ∑ i ∈ Finset.range n, radius (term x i) := by
    induction n with
    | zero => simp [partials, posAxis, radius]
    | succ n ih =>
      rw [partials, Finset.sum_range_succ, ← ih.2]
      exact pos_add ih.1 (g n)
  have e : partials (term x) = fun n => branch 0 (∑ i ∈ Finset.range n, radius (term x i)) := by
    funext n
    rw [← (h n).2]
    have p := (h n).1
    generalize partials (term x) n = w at p ⊢
    cases w with
    | O => simp [radius]
    | ray s r hr => change s = 0 at p; subst s; exact (branch_pos 0 hr).symm
  have l := expP_limit x
  rw [e] at l
  exact (tendsto_nhds_unique l ((branch_cont 0).continuousAt.tendsto.comp (size_limit x))).trans
    (branch_pos 0 (exp_pos a))

theorem e_value : expP unit = ray 0 euler (exp_pos 1) := pos_exp one_pos

theorem negative_prefix : partials (term (U 1)) 3 = ray 2 (1/2) (by norm_num) := by
  have h : (0 : Sign) ≠ 1 := by decide
  have e : (↑(2 : ℕ) : Sign) * 1 = 2 := by decide
  norm_num [partials,term,U,power_ray,times,plus,Nat.factorial,h,e]

theorem negative_exp :
    ∃ r : ℝ, ∃ h : 0 < r, expP (U 1) = ray 2 r h ∧ 0.28 < r ∧ r < 0.72 := by
  have e := exp_error (U 1) 3
  rw [negative_prefix] at e
  have b : dist (ray 2 (1/2) (by norm_num)) (expP (U 1)) < 0.22 := by
    simp_rw [term_size] at e
    norm_num [Finset.sum_range_succ,U,radius,Nat.factorial] at e ⊢
    linarith [exp_one_lt_d9]
  change d _ _ < _ at b
  cases q : expP (U 1) with
  | O => rw [q] at b; norm_num [d,radius] at b
  | ray j r hr =>
    rw [q] at b
    by_cases hj : (2 : Sign) = j
    · subst j
      simp [d,abs_lt] at b
      exact ⟨r,hr,rfl,by linarith,by linarith⟩
    · simp [d,hj] at b; linarith

theorem series_not_exp_law : ¬ ∀ x y, expP (x ⊕ₚ y) = expP x ⊗ₚ expP y := by
  intro law
  have h := exp_obstruction expP origin_exp law unit
  rw [e_value] at h
  have q := congrArg radius h
  change exp 1 = 1 at q
  linarith [exp_one_gt_two]
end Tripod
