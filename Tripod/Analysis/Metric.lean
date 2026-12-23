module
public import Tripod.Algebra.Coordinates
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section
noncomputable section
namespace Tripod
open Point Real Filter Topology

instance : MetricSpace Point where
  dist := d
  dist_self x := (d_zero x x).mpr rfl
  dist_comm := d_symm
  dist_triangle := d_triangle
  eq_of_dist_eq_zero := (d_zero _ _).mp

theorem radius_dist (x : Point) : radius x = dist x O := by cases x <;> rfl
theorem radius_cont : Continuous radius := by
  simp_rw [funext radius_dist]
  exact continuous_id.dist continuous_const

/-- Continuous parametrisation of one closed branch, clamped at the root. -/
def branch (i : Sign) (t : ℝ) := if h : 0 < t then ray i t h else O
@[simp] theorem branch_zero (i : Sign) : branch i 0 = O := by simp [branch]
@[simp] theorem branch_pos (i : Sign) {t : ℝ} (ht : 0 < t) : branch i t = ray i t ht :=
  dite_eq_left ht
theorem radius_branch (i : Sign) {t : ℝ} (ht : 0 ≤ t) : radius (branch i t) = t := by
  rcases ht.eq_or_lt with h|h
  · subst t; simp [radius]
  · rw [branch_pos i h]; rfl

theorem rad_branch (s : Sign) (r : ℝ) : radius (branch s r) = max r 0 := by
  unfold branch; split <;> simp [radius,max_def] <;> intro <;> linarith

theorem point_rep (x : Point) : branch (label x) (radius x) = x := by
  cases x with
  | O => exact branch_zero _
  | ray _ _ ha => exact branch_pos _ ha

theorem product_branch (x : Point) (s : Sign) {r : ℝ} (hr : 0 ≤ r) :
    x ⊗ₚ branch s r = branch (label x + s) (radius x * r) := by
  rcases hr.eq_or_lt with e|e
  · subst r; simp
  cases x with
  | O => simp [radius]
  | ray i a ha => simp [branch_pos _ e, times, label, radius, branch_pos _ (mul_pos ha e)]

theorem cancel_branch {i j : Sign} (hne : i ≠ j) (r : ℝ) :
    branch i r ⊕ₚ branch j r = O := by
  unfold branch
  split <;> first | exact cancel _ hne | rfl

theorem branch_dist (i : Sign) (a b : ℝ) :
    dist (branch i a) (branch i b) = |max a 0 - max b 0| := by
  change d _ _ = _
  unfold branch
  split_ifs <;> simp [d, radius, abs_eq_max_neg, max_def] <;> split_ifs <;> linarith

theorem branch_cont (i : Sign) : Continuous (branch i) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuous_iff.mp
    (continuous_id.max (continuous_const (y := (0 : ℝ)))) x ε hε
  refine ⟨δ,hδ,fun y hy => ?_⟩
  rw [branch_dist, ← Real.dist_eq]
  exact h y hy

def halfRay (i : Sign) (a : Set.Ici (0 : ℝ)) := branch i a.val
theorem half_iso (i : Sign) : Isometry (halfRay i) := by
  apply Isometry.of_dist_eq
  intro a b
  simp only [halfRay, branch_dist, max_eq_left a.property, max_eq_left b.property]
  exact (Real.dist_eq _ _).symm

theorem all_rays : (Set.univ : Set Point) = ⋃ i, Set.range (halfRay i) := by
  ext x
  simp only [Set.mem_univ, true_iff, Set.mem_iUnion, Set.mem_range]
  cases x with
  | O => exact ⟨0, ⟨0,le_rfl⟩, branch_zero _⟩
  | ray s a ha => exact ⟨s, ⟨a,ha.le⟩, branch_pos _ ha⟩

theorem complete_tripod : IsComplete (Set.univ : Set Point) := by
  rw [all_rays]
  let : CompleteSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  have c (i : Sign) : IsComplete (Set.range (halfRay i)) :=
    (half_iso i).isUniformInducing.isComplete_range
  have h : (⋃ i, Set.range (halfRay i)) =
      Set.range (halfRay 0) ∪ Set.range (halfRay 1) ∪ Set.range (halfRay 2) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i,hi⟩
      have e : ∀ j : Sign, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      rcases e i with rfl|rfl|rfl <;> tauto
    · rintro ((h|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
  rw [h]
  exact ((c 0).union (c 1)).union (c 2)

theorem fold_cont (i : Sign) : Continuous (fold i) := by
  apply Metric.continuous_iff.mpr
  intro x ε h
  refine ⟨ε,h,fun y hy => ?_⟩
  rw [Real.dist_eq]
  exact (fold_short i y x).trans_lt hy

theorem scalar_cont (x : Point) : Continuous (fun y => x ⊗ₚ y) := by
  apply Metric.continuous_iff.mpr
  intro y ε h
  have hp : 0 < radius x + 1 := by linarith [radius_nonneg x]
  refine ⟨ε / (radius x + 1), div_pos h hp, fun z hz => ?_⟩
  change d _ _ < _
  rw [similarity]
  change d z y < _ at hz
  nlinarith [(lt_div_iff₀ hp).mp hz, d_nonneg z y]

theorem exp_obstruction (E : Point → Point) (h : E O = unit)
    (law : ∀ x y, E (x ⊕ₚ y) = E x ⊗ₚ E y) (x : Point) : E x = unit :=
  (collapse times times_assoc E law x).trans h

theorem real_obstruction (f : Point → ℝ)
    (law : ∀ x y, f (x ⊕ₚ y) = f x + f y) (x : Point) : f x = 0 := by
  rw [collapse (· + ·) add_assoc f law x]
  have h := law O O
  rw [O_plus] at h
  linarith

def growth (i : Sign) (x : Point) := exp (fold i x)
theorem growth_cont (i : Sign) : Continuous (growth i) := continuous_exp.comp (fold_cont i)
theorem growth_pos (i : Sign) (x : Point) : 0 < growth i x := exp_pos _
theorem growth_pair {i j : Sign} {x y : Point} (hx : onPair i j x) (hy : onPair i j y) :
    growth i (x ⊕ₚ y) = growth i x * growth i y := by
  simp only [growth, fold_linear hx hy, exp_add]
theorem growth_log (i : Sign) (x : Point) : log (growth i x) = fold i x := log_exp _
theorem growth_separates {x y : Point} (h : ∀ i, growth i x = growth i y) : x = y := by
  obtain ⟨i,e⟩ := fold_exact x y
  rw [← growth_log, ← growth_log i y, h, sub_self, abs_zero] at e
  exact (d_zero _ _).mp e.symm

theorem radial_log {x y : Point} (hx : x ≠ O) (hy : y ≠ O) :
    log (radius (x ⊗ₚ y)) = log (radius x) + log (radius y) := by
  cases x <;> cases y <;> simp_all [times, radius]
  exact Real.log_mul (by positivity) (by positivity)

def euler := exp 1
theorem e_bounds : 2.7182818283 < euler ∧ euler < 2.7182818286 :=
  ⟨exp_one_gt_d9, exp_one_lt_d9⟩
theorem e_limit : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ n) atTop (𝓝 euler) :=
  Real.tendsto_one_add_div_pow_exp 1

def rate (i j : Sign) : ℝ := if i = j then 1 else -1
theorem growth_ray (i j : Sign) {t : ℝ} (ht : 0 ≤ t) :
    growth i (branch j t) = exp (rate i j * t) := by
  rcases ht.eq_or_lt with h|h
  · subst t; simp [growth, fold]
  · rw [branch_pos j h]; simp [growth, fold, rate]

theorem unit_growth (i j : Sign) : growth i (U j) = if i = j then euler else euler⁻¹ := by
  by_cases h : i = j <;> simp [growth, U, fold, h, euler, exp_neg]

theorem ray_derivative (i j : Sign) (t : ℝ) :
    HasDerivAt (fun r : ℝ => exp (rate i j * r))
      (rate i j * exp (rate i j * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (rate i j)).exp

theorem growth_integral (i : Sign) (b : ℝ) (hb : 0 ≤ b) :
    (∫ r in (0 : ℝ)..b, growth i (branch i r)) = exp b - 1 := by
  have h : (∫ r in (0 : ℝ)..b, growth i (branch i r)) = ∫ r in (0 : ℝ)..b, exp r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hb] at hr
    simp [growth_ray i i hr.1, rate]
  rw [h, integral_exp, exp_zero]

theorem outward_deriv (i j : Sign) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => growth i (branch j r))
      (rate i j * growth i (branch j t)) (Set.Ici 0) t := by
  rw [growth_ray i j ht]
  exact (ray_derivative i j t).hasDerivWithinAt.congr
    (fun _ hr => growth_ray i j hr) (growth_ray i j ht)

theorem outgoing_sum (i : Sign) : rate i 0 + rate i 1 + rate i 2 = -1 := by
  have e : ∀ j : Sign, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases e i with rfl|rfl|rfl <;> simp [rate, show (0 : Sign) ≠ 2 by decide, show (1 : Sign) ≠ 2 by decide, show (2 : Sign) ≠ 0 by decide, show (2 : Sign) ≠ 1 by decide]

end Tripod
