module
public import Tripod.Analysis.Series
@[expose] public section
noncomputable section
namespace Tripod
open Point Filter Topology

theorem homogeneous_maps (f : Point → Point) :
    (∀ a x, f (a ⊗ₚ x) = a ⊗ₚ f x) ↔ ∀ x, f x = x ⊗ₚ f unit := by
  constructor
  · intro h x; simpa using h x unit
  · intro h a x; rw [h (a ⊗ₚ x), h x, times_assoc]

theorem homogeneous_cont (f : Point → Point) (h : ∀ a x, f (a ⊗ₚ x) = a ⊗ₚ f x) :
    Continuous f := by
  have e : f = fun x => f unit ⊗ₚ x := funext fun x =>
    ((homogeneous_maps f).mp h x).trans (times_comm ..)
  rw [e]; exact scalar_cont _

theorem homogeneous_additive (f : Point → Point) (h : ∀ a x, f (a ⊗ₚ x) = a ⊗ₚ f x)
    (x y : Point) : f (x ⊕ₚ y) = f x ⊕ₚ f y := by
  have e := (homogeneous_maps f).mp h
  rw [e (x ⊕ₚ y),e x,e y,distribute_right]

theorem product_bound (x y u v : Point) : d (x ⊗ₚ y) (u ⊗ₚ v) ≤
    radius x * d y v + radius v * d x u := by
  apply (d_triangle _ (x ⊗ₚ v) _).trans
  rw [similarity, times_comm x v, times_comm u v, similarity]

theorem continuous_product : Continuous (fun p : Point × Point => p.1 ⊗ₚ p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h : Continuous (fun q : Point × Point =>
      radius q.1 * dist q.2 p.2 + radius p.2 * dist q.1 p.1) :=
    ((radius_cont.comp continuous_fst).mul (continuous_snd.dist continuous_const)).add
      (continuous_const.mul (continuous_fst.dist continuous_const))
  have lim := h.tendsto p
  simp only [dist_self,mul_zero,add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => product_bound ..) lim

set_option maxHeartbeats 2000000 in
theorem translation_short (a x y : Point) : d (a ⊕ₚ x) (a ⊕ₚ y) ≤ d x y := by
  cases a with
  | O => simp
  | ray i r hr =>
    cases x with
    | O =>
      rw [plus_O]
      exact le_of_eq ((step_distance _ y).trans (by cases y <;> rfl))
    | ray j s hs =>
      cases y with
      | O =>
        rw [plus_O, d_symm]
        exact le_of_eq (step_distance _ _)
      | ray k t ht =>
        simp only [plus]
        split_ifs <;> simp only [d, radius, abs_eq_max_neg, max_def] <;> grind

theorem sum_bound (x y u v : Point) : d (x ⊕ₚ y) (u ⊕ₚ v) ≤ d y v + d x u := by
  apply (d_triangle _ (x ⊕ₚ v) _).trans
  apply add_le_add (translation_short ..)
  rw [plus_comm x v, plus_comm u v]
  exact translation_short ..

theorem continuous_sum : Continuous (fun p : Point × Point => p.1 ⊕ₚ p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h : Continuous (fun q : Point × Point => dist q.2 p.2 + dist q.1 p.1) :=
    (continuous_snd.dist continuous_const).add (continuous_fst.dist continuous_const)
  have lim := h.tendsto p
  simp only [dist_self,add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => sum_bound ..) lim

theorem powers_cont (n : ℕ) : Continuous (fun x => power x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact continuous_product.comp (ih.prodMk continuous_id)

theorem polynomial_cont (a : ℕ → Point) (n : ℕ) :
    Continuous (fun x => partials (fun k => a k ⊗ₚ power x k) n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact continuous_sum.comp (ih.prodMk ((scalar_cont (a n)).comp (powers_cont n)))
theorem prefix_cont (m : ℕ) : Continuous (fun y => partials (term y) m) :=
  polynomial_cont (fun k => ray 0 ((k.factorial : ℝ)⁻¹) (by positivity)) m

theorem expP_cont : Continuous expP := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := ((size_limit x).eventually
    (lt_mem_nhds (show Real.exp (radius x) - ε/3 < Real.exp (radius x) by linarith))).exists
  change Real.exp (radius x) - ε/3 < ∑ i ∈ Finset.range m, radius (term x i) at hm
  let err (y : Point) := Real.exp (radius y) - ∑ i ∈ Finset.range m, radius (term y i)
  have hc : Continuous err := by
    apply (Real.continuous_exp.comp radius_cont).sub
    apply continuous_finsetSum
    intro i _
    exact radius_cont.comp ((scalar_cont _).comp (powers_cont i))
  have he : err x < ε/3 := by unfold err; linarith
  have e1 := (hc.tendsto x).eventually (gt_mem_nhds he)
  have e2 := Metric.tendsto_nhds.mp ((prefix_cont m).tendsto x) (ε/3) (by linarith)
  filter_upwards [e1,e2] with y hy hxy
  change err y < ε/3 at hy
  have b (z : Point) : dist (partials (term z) m) (expP z) ≤ err z :=
    le_sub_iff_add_le.mpr (exp_error z m)
  have b' := b y
  rw [dist_comm] at b'
  exact (dist_triangle (expP y) (partials (term y) m) (expP x)).trans_lt
    (by linarith [b x,dist_triangle (partials (term y) m) (partials (term x) m) (expP x)])

end Tripod
