module
public import Tripod.Measure.Length

/-! The deterministic part of the Fréchet mean on a tripod. The three
numbers may be population expectations or empirical averages of folds. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point

def feasible (m : Sign → ℝ) := ∀ i j, i ≠ j → m i + m j ≤ 0

theorem fold_pair (x : Point) {i j : Sign} (h : i ≠ j) : fold i x + fold j x ≤ 0 := by
  cases x <;> simp [fold]; split_ifs <;> grind

theorem fold_square (i : Sign) (x : Point) : fold i x ^ 2 = radius x ^ 2 := by
  rw [← sq_abs,fold_abs]

theorem square_distance (x : Point) (i : Sign) {r : ℝ} (hr : 0 ≤ r) :
    d x (branch i r) ^ 2 = radius x ^ 2 + r^2 - 2*r*fold i x := by
  rw [square_fold _ _ hr,← fold_square i]; ring

theorem feasible.unique {m : Sign → ℝ} (h : feasible m) {i j : Sign}
    (hi : 0 < m i) (hj : 0 < m j) : i = j := by
  by_contra e
  linarith [h i j e]

open scoped Classical in
def baryPoint (m : Sign → ℝ) : Point :=
  if h : ∃ i, 0 < m i then ray h.choose (m h.choose) h.choose_spec else O

variable {m n : Sign → ℝ}

theorem bary_origin : baryPoint m = O ↔ ∀ i, m i ≤ 0 := by
  unfold baryPoint
  split
  · rename_i h
    simp; exact h
  · rename_i h; simpa using h

theorem bary_active (hm : feasible m) {i : Sign} (hi : 0 < m i) :
    baryPoint m = ray i (m i) hi := by
  have e : ∃ i, 0 < m i := ⟨i,hi⟩
  unfold baryPoint
  rw [dite_eq_left e]
  have h := hm.unique e.choose_spec hi
  subst i; rfl

theorem bary_fold (hm : feasible m) (i : Sign) :
    fold i (baryPoint m) = max (m i) (-radius (baryPoint m)) := by
  by_cases h : ∀ j, m j ≤ 0
  · rw [bary_origin.mpr h]
    simp [radius,fold,h i]
  push Not at h
  obtain ⟨j,hj⟩ := h
  rw [bary_active hm hj]
  by_cases he : i = j
  · subst i; simp [fold,radius,max_def]; intro; linarith
  · simp [fold,radius,he,max_eq_right (show m i ≤ -m j by linarith [hm i j he])]

theorem bary_majorizes (hm : feasible m) (i : Sign) : m i ≤ fold i (baryPoint m) := by
  rw [bary_fold hm]; exact le_max_left _ _

theorem bary_radius_upper (hm : feasible m) (i : Sign) : m i ≤ radius (baryPoint m) :=
  (bary_majorizes hm i).trans ((le_abs_self _).trans (fold_abs _ _).le)

theorem bary_radius_le (hm : feasible m) {u : ℝ} (hu : 0 ≤ u) (hb : ∀ i, m i ≤ u) :
    radius (baryPoint m) ≤ u := by
  by_cases h : ∀ j, m j ≤ 0
  · rw [bary_origin.mpr h]; exact hu
  push Not at h
  obtain ⟨i,hi⟩ := h
  rw [bary_active hm hi]; exact hb i

theorem bary_radius_difference (hm : feasible m) (hn : feasible n) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, |m i - n i| ≤ u) : radius (baryPoint m) ≤ radius (baryPoint n) + u := by
  apply bary_radius_le hm (add_nonneg (radius_nonneg _) hu)
  intro i; linarith [(abs_le.mp (h i)).2,bary_radius_upper hn i]

theorem bary_lipschitz (hm : feasible m) (hn : feasible n) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, |m i - n i| ≤ u) : d (baryPoint m) (baryPoint n) ≤ u := by
  have e := bary_radius_difference hm hn hu h
  have f := bary_radius_difference hn hm hu (fun i => by rw [abs_sub_comm]; exact h i)
  obtain ⟨i,hi⟩ := fold_exact (baryPoint m) (baryPoint n)
  rw [← hi,bary_fold hm,bary_fold hn,abs_le]
  have h' := abs_le.mp (h i)
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

def score (m : Sign → ℝ) (x : Point) : ℝ :=
  radius x ^ 2 - 2 * radius x * m (label x)

theorem score_bary (hm : feasible m) : score m (baryPoint m) = -(radius (baryPoint m)^2) := by
  by_cases h : ∀ j, m j ≤ 0
  · rw [bary_origin.mpr h]; simp [score,radius]
  push Not at h
  obtain ⟨i,hi⟩ := h
  rw [bary_active hm hi]
  simp [score,radius,label]; ring

theorem score_gap (hm : feasible m) (y : Point) :
    score m (baryPoint m) + d (baryPoint m) y ^ 2 ≤ score m y := by
  have hd := square_distance (baryPoint m) (label y) (radius_nonneg y)
  rw [point_rep] at hd
  rw [score_bary hm,hd,score]
  nlinarith [mul_le_mul_of_nonneg_left (bary_majorizes hm (label y)) (radius_nonneg y)]

theorem score_minimizer (hm : feasible m) (y : Point) :
    score m y ≤ score m (baryPoint m) ↔ y = baryPoint m := by
  constructor
  · intro h
    have e := score_gap hm y
    exact ((d_zero _ _).mp (by nlinarith : d (baryPoint m) y = 0)).symm
  · rintro rfl; exact le_rfl

end Tripod
