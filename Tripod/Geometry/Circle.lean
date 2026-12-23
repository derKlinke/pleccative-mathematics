module
public import Tripod.Analysis.Metric
@[expose] public section
noncomputable section
namespace Tripod
open Point Real
abbrev Plane := Point × Point
def sphere (z : Plane) := (radius z.1)^2 + (radius z.2)^2 = 1
def X (i : Sign) : Plane := (U i, O)
def Y (j : Sign) : Plane := (O, U j)
def arc (i j : Sign) (t : ℝ) : Plane := (branch i (cos t), branch j (sin t))
def Q := π / 2

theorem unit_points (x : Point) : radius x = 1 ↔ ∃ i, x = U i := by
  cases x <;> simp [U, radius]
theorem unit_separation {i j : Sign} (h : i ≠ j) : d (U i) (U j) = 2 := by
  norm_num [U, d, h]

theorem qpos : 0 < Q := half_pos pi_pos
theorem pi_bounds : 3.141592 < π ∧ π < 3.141593 := ⟨pi_gt_d6, pi_lt_d6⟩

theorem arc_cont (i j : Sign) : Continuous (arc i j) :=
  ((branch_cont i).comp continuous_cos).prodMk ((branch_cont j).comp continuous_sin)
theorem arc_start (i j : Sign) : arc i j 0 = X i := by simp [arc, X, U]
theorem arc_end (i j : Sign) : arc i j Q = Y j := by simp [arc, Q, Y, U]

theorem trig_nonneg {t : ℝ} (h : t ∈ Set.Icc 0 Q) : 0 ≤ cos t ∧ 0 ≤ sin t := by
  obtain ⟨a,b⟩ := h
  unfold Q at b
  exact ⟨cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], b⟩,
    sin_nonneg_of_mem_Icc ⟨a,by linarith [pi_pos]⟩⟩

theorem arc_unit (i j : Sign) {t : ℝ} (h : t ∈ Set.Icc 0 Q) : sphere (arc i j t) := by
  obtain ⟨c,s⟩ := trig_nonneg h
  simpa only [sphere, arc, radius_branch i c, radius_branch j s] using cos_sq_add_sin_sq t

theorem branch_rep (x : Point) : ∃ i, branch i (radius x) = x := by
  cases x with
  | O => exact ⟨0,branch_zero _⟩
  | ray s a ha => exact ⟨s,branch_pos s ha⟩

theorem covers (z : Plane) : sphere z ↔ ∃ i j t, t ∈ Set.Icc 0 Q ∧ arc i j t = z := by
  constructor
  · rcases z with ⟨x,y⟩
    intro h
    change (radius x)^2 + (radius y)^2 = 1 at h
    obtain ⟨i,hx⟩ := branch_rep x
    obtain ⟨j,hy⟩ := branch_rep y
    have a := radius_nonneg x
    have b := radius_nonneg y
    refine ⟨i,j,arccos (radius x),⟨arccos_nonneg _, arccos_le_pi_div_two.mpr a⟩,?_⟩
    unfold arc
    rw [cos_arccos (by linarith) (by nlinarith [sq_nonneg (radius y)]), sin_arccos,
      show 1 - radius x ^ 2 = radius y ^ 2 by linarith, Real.sqrt_sq b, hx, hy]
  · rintro ⟨i,j,t,h,rfl⟩
    exact arc_unit i j h

theorem angle_unique {i j k l : Sign} {t u : ℝ}
    (ht : t ∈ Set.Icc 0 Q) (hu : u ∈ Set.Icc 0 Q) (e : arc i j t = arc k l u) : t = u := by
  have h := congrArg (fun z : Plane => radius z.1) e
  simp only [arc, radius_branch i (trig_nonneg ht).1, radius_branch k (trig_nonneg hu).1] at h
  have q : Q ≤ π := by unfold Q; linarith [pi_pos]
  exact (arccos_cos ht.1 (ht.2.trans q)).symm.trans
    ((congrArg arccos h).trans (arccos_cos hu.1 (hu.2.trans q)))

theorem interior_unique {i j k l : Sign} {t : ℝ}
    (ht : t ∈ Set.Ioo 0 Q) (e : arc i j t = arc k l t) : i = k ∧ j = l := by
  obtain ⟨a,b⟩ := ht
  unfold Q at b
  have s := sin_pos_of_pos_of_lt_pi a (by linarith [pi_pos])
  have c := cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos], b⟩)
  simpa [arc, branch_pos _ c, branch_pos _ s] using e

theorem endpoints (i j : Sign) : (X i = X j ↔ i = j) ∧ (Y i = Y j ↔ i = j) ∧ X i ≠ Y j := by
  simp [X,Y,U]

theorem arc_count : Fintype.card (Sign × Sign) = 9 := by decide

theorem chart_distance (i j : Sign) {t u : ℝ} (ht : t ∈ Set.Icc 0 Q) (hu : u ∈ Set.Icc 0 Q) :
    (d (arc i j t).1 (arc i j u).1)^2 + (d (arc i j t).2 (arc i j u).2)^2 =
      2 - 2 * cos (t-u) := by
  change dist (branch i (cos t)) (branch i (cos u)) ^ 2 +
    dist (branch j (sin t)) (branch j (sin u)) ^ 2 = _
  rw [branch_dist, branch_dist, max_eq_left (trig_nonneg ht).1, max_eq_left (trig_nonneg hu).1,
    max_eq_left (trig_nonneg ht).2, max_eq_left (trig_nonneg hu).2, sq_abs, sq_abs, cos_sub]
  linarith [cos_sq_add_sin_sq t,cos_sq_add_sin_sq u]

theorem chart_derivatives (t : ℝ) :
    HasDerivAt cos (-sin t) t ∧ HasDerivAt sin (cos t) t :=
  ⟨hasDerivAt_cos t,hasDerivAt_sin t⟩

def speed (t : ℝ) := √((deriv cos t)^2 + (deriv sin t)^2)
theorem speed_one (t : ℝ) : speed t = 1 := by
  simp [speed, (hasDerivAt_cos t).deriv, (hasDerivAt_sin t).deriv, sin_sq_add_cos_sq]

theorem arc_length : (∫ t in (0 : ℝ)..Q, speed t) = π / 2 := by
  simp [speed_one, Q]
theorem arc_areas : (∫ t in (0 : ℝ)..Q, sin t) = 1 ∧ (∫ t in (0 : ℝ)..Q, cos t) = 1 := by
  simp [integral_sin, integral_cos, Q]

end Tripod
