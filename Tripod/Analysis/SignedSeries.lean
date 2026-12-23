module
public import Tripod.Analysis.Itineraries
public import Mathlib.Data.Nat.Choose.Cast

/-! Real exponential generating series with completely free signs.
Translation simply shifts the coefficient sequence in each Taylor
coefficient. This lets us reduce arbitrary zeros to simple zeros of
other series in the family. -/
@[expose] public section
noncomputable section
namespace Tripod
open Real Set Filter Topology

/-- The bits here specify coefficients directly, independently of the
retention and switch decisions used on the unit interval. -/
def signedSeries (c : Itinerary) (x : ℝ) :=
  ∑' n, stepSign (c n) * taylorSize x n

def skipSigns (c : Itinerary) (k : ℕ) : Itinerary := fun j => c (k+j)

def signedLevel (z : ℝ) : Set ℝ := {x | ∃ c, signedSeries c x = z}

def simpleLevel (z : ℝ) : Set ℝ :=
  {x | ∃ c, signedSeries c x = z ∧ signedSeries (skipSigns c 1) x ≠ 0}

variable (c : Itinerary) (x h : ℝ)

theorem skipSigns_zero : skipSigns c 0 = c := by funext; simp [skipSigns]

theorem skipSigns_succ (k : ℕ) :
    skipSigns (skipSigns c k) 1 = skipSigns c (k+1) := by
  funext; simp [skipSigns,Nat.add_assoc]

theorem taylor_abs (n : ℕ) : |taylorSize x n| = taylorSize |x| n := by
  simp [taylorSize,abs_div,abs_pow]

theorem signed_summable (k : ℕ) :
    Summable fun j => stepSign (c (j+k)) * taylorSize x (j+k) := by
  apply (taylor_summable |x| k).of_norm_bounded
  intro n
  rw [Real.norm_eq_abs,abs_mul,stepSign_abs,one_mul,taylor_abs]

theorem signed_tail_bound (k : ℕ) :
    |∑' j, stepSign (c (j+k)) * taylorSize x (j+k)| ≤ taylorTail |x| k := by
  have ht := norm_tsum_le_tsum_norm (signed_summable c x k).norm
  simpa only [Real.norm_eq_abs,abs_mul,stepSign_abs,one_mul,taylor_abs,taylorTail] using ht

theorem signed_bound : |signedSeries c x| ≤ exp |x| := by
  have ht := taylor_tail_exp |x| 0
  simp at ht
  simpa [signedSeries,ht] using signed_tail_bound c x 0

theorem signed_at_zero : signedSeries c 0 = stepSign (c 0) := by
  rw [signedSeries,tsum_eq_single 0]
  · simp [taylorSize]
  · intro b hb
    simp [taylorSize,zero_pow hb]

theorem taylor_antidiagonal (n : ℕ) :
    taylorSize (h+x) n =
      ∑ p ∈ Finset.antidiagonal n, taylorSize h p.1 * taylorSize x p.2 := by
  unfold taylorSize
  rw [add_pow',Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_eq_mul,← Finset.mem_antidiagonal.mp hp,
    Nat.cast_add_choose]
  field_simp [Nat.factorial_ne_zero]

theorem signed_translation :
    signedSeries c (h+x) =
      ∑' k, taylorSize h k * signedSeries (skipSigns c k) x := by
  let g (p : ℕ × ℕ) := stepSign (c (p.1+p.2)) * (taylorSize h p.1 * taylorSize x p.2)
  have hg : Summable g := by
    have hs := (Real.summable_pow_div_factorial |h|).mul_of_nonneg
      (Real.summable_pow_div_factorial |x|) (fun n => taylor_nonneg (abs_nonneg _) n)
      (fun n => taylor_nonneg (abs_nonneg _) n)
    apply hs.of_norm_bounded
    intro p
    rw [Real.norm_eq_abs]
    simp only [g,abs_mul,stepSign_abs,one_mul,taylor_abs]
    exact le_rfl
  suffices he : signedSeries c (h+x) = ∑' p, g p by
    rw [he,hg.tsum_prod]
    apply tsum_congr
    intro k
    have hs : Summable fun j => stepSign (skipSigns c k j) * taylorSize x j :=
      signed_summable (skipSigns c k) x 0
    rw [signedSeries,← hs.tsum_mul_left]
    apply tsum_congr
    intro j
    simp only [g,skipSigns]
    ring
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hs : Summable (g ∘ e) := e.summable_iff.mpr hg
  rw [← e.tsum_eq g]
  change _ = ∑' q, (g ∘ e) q
  rw [hs.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
  apply tsum_congr
  intro n
  change stepSign (c n) * taylorSize (h+x) n =
    ∑' p : ↥(Finset.antidiagonal n), g p.val
  rw [taylor_antidiagonal,Finset.mul_sum,tsum_fintype]
  refine Eq.trans ?_ (Finset.sum_finset_coe g (Finset.antidiagonal n)).symm
  apply Finset.sum_congr rfl
  intro p hp
  simp only [g,Finset.mem_antidiagonal.mp hp]

/-- A zero of any multiplicity is a simple zero for some sequence
obtained by dropping an initial block. -/
theorem signed_simple {t : ℝ} (ht : t ∈ signedLevel 0) :
    t ∈ simpleLevel 0 := by
  obtain ⟨b,hb⟩ := ht
  change ∃ b, signedSeries b t = 0 ∧ signedSeries (skipSigns b 1) t ≠ 0
  by_contra! hn
  have h (k : ℕ) : signedSeries (skipSigns b k) t = 0 := by
    induction k with
    | zero => simpa [skipSigns_zero] using hb
    | succ k ih =>
      simpa only [skipSigns_succ] using hn _ ih
  have t0 := signed_translation b t (-t)
  simp only [neg_add_cancel,signed_at_zero,h,mul_zero,tsum_zero] at t0
  have e := stepSign_abs (b 0)
  simp [t0] at e

theorem signed_remainder (hh : |h| ≤ 1) :
    |signedSeries c (h+x) - signedSeries c x - h * signedSeries (skipSigns c 1) x| ≤
      exp |x| * |h|^2 := by
  let g (k : ℕ) := taylorSize h k * signedSeries (skipSigns c k) x
  have bound (k : ℕ) : ‖g k‖ ≤ exp |x| * taylorSize |h| k := by
    rw [Real.norm_eq_abs]
    unfold g
    rw [abs_mul,taylor_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (signed_bound _ _) (taylor_nonneg (abs_nonneg _) _)
  have hs : Summable g :=
    ((Real.summable_pow_div_factorial |h|).mul_left (exp |x|)).of_norm_bounded bound
  have first : signedSeries c (h+x) - signedSeries c x -
      h * signedSeries (skipSigns c 1) x = ∑' k, g (k+2) := by
    have e := hs.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ,Finset.sum_range_one] at e
    rw [signed_translation]
    change (∑' k, g k) - _ - _ = _
    rw [← e,show g 0 = signedSeries c x by simp [g,skipSigns_zero,taylorSize],
      show g 1 = h * signedSeries (skipSigns c 1) x by simp [g,taylorSize]]
    ring
  rw [first,← Real.norm_eq_abs]
  have ht : Summable fun k => g (k+2) := (summable_nat_add_iff 2).mpr hs
  apply (norm_tsum_le_tsum_norm ht.norm).trans
  apply (ht.norm.tsum_le_tsum (g := fun k => exp |x| * taylorSize |h| (k+2))
    (fun k => bound (k+2)) ((taylor_summable |h| 2).mul_left _)).trans
  rw [(taylor_summable |h| 2).tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (taylor_tail_bound (n := 2) ⟨abs_nonneg _,hh⟩ le_rfl).trans
  norm_num [taylorSize,Nat.factorial]
  nlinarith [sq_nonneg h]

theorem signed_level_split (z : ℝ) : signedLevel z ⊆ simpleLevel z ∪ simpleLevel 0 := by
  rintro t ⟨b,hb⟩
  by_cases h : signedSeries (skipSigns b 1) t = 0
  · exact Or.inr (signed_simple ⟨_,h⟩)
  · exact Or.inl ⟨b,hb,h⟩

/-- A simple root admits a lower linear estimate on a neighbourhood.
All constants are local and may depend on the coefficient sequence. -/
theorem signed_local {z : ℝ} (he : signedSeries c x = z)
    (hne : signedSeries (skipSigns c 1) x ≠ 0) :
    ∃ m : ℕ, ∀ᶠ y in 𝓝 x, |y-x| ≤ (m:ℝ) * |signedSeries c y - z| := by
  let a := |signedSeries (skipSigns c 1) x|
  have ha : 0 < a := abs_pos.mpr hne
  obtain ⟨m,hm⟩ := exists_nat_ge (2/a)
  refine ⟨m,?_⟩
  have ht : Tendsto (fun y : ℝ => |y-x|) (𝓝 x) (𝓝 0) := by
    simpa using ((continuous_id.sub (continuous_const (y := x))).abs.tendsto x)
  filter_upwards [ht.eventually (gt_mem_nhds one_pos),
    ht.eventually (gt_mem_nhds (show 0 < (a/2) / exp |x| by positivity))] with y hy hy'
  have hr := signed_remainder c x (y-x) hy.le
  rw [sub_add_cancel,he] at hr
  have hsmall := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (exp_pos |x|)).mp hy'.le) (abs_nonneg (y-x))
  have he' := abs_sub ((y-x) * signedSeries (skipSigns c 1) x - (signedSeries c y - z))
    (-(signedSeries c y - z))
  rw [sub_neg_eq_add,sub_add_cancel,abs_sub_comm _ (signedSeries c y - z),abs_mul,abs_neg] at he'
  have hlow : |y-x| * a ≤ 2 * |signedSeries c y - z| := by
    unfold a at *
    linarith
  calc
    _ ≤ 2/a * |signedSeries c y - z| := by
      rw [div_mul_eq_mul_div,le_div_iff₀ ha]
      exact hlow
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (abs_nonneg _)

theorem signed_deriv :
    HasDerivAt (signedSeries c) (signedSeries (skipSigns c 1) x) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) :=
    (by simpa using (continuous_abs.tendsto (0 : ℝ)) :
      Tendsto (fun h : ℝ => |h|) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun h => exp |x| * |h|) (𝓝[≠] 0) (𝓝 0) by
      simpa using ht.const_mul (exp |x|))
  filter_upwards [ht.eventually (gt_mem_nhds one_pos),self_mem_nhdsWithin] with h hh hne
  have hn : h ≠ 0 := hne
  simp only [Real.norm_eq_abs,smul_eq_mul]
  rw [← mul_le_mul_iff_right₀ (abs_pos.mpr hn),← abs_mul,mul_sub,
    mul_inv_cancel_left₀ hn,add_comm x h]
  exact (signed_remainder c x h hh.le).trans_eq (by ring)

end Tripod
