module
public import Tripod.Analysis.Metric
@[expose] public section
noncomputable section
namespace Tripod
open Point Real

abbrev Amplitude := Sign → ℝ
def total (b : Amplitude) := b 0 + b 1 + b 2
def flux : Amplitude →ₗ[ℝ] ℝ where
  toFun := total
  map_add' := by intros; simp [total]; ring
  map_smul' := by intros; simp [total]; ring
def balanced := LinearMap.ker flux

theorem balanced_iff (b : Amplitude) : b ∈ balanced ↔ total b = 0 := Iff.rfl

def scatter : Amplitude →ₗ[ℝ] Amplitude where
  toFun v i := 2/3 * total v - v i
  map_add' := by intros; funext; simp [total]; ring
  map_smul' := by intros; funext; simp [total]; ring

theorem scatter_formula (v : Amplitude) (i : Sign) :
    scatter v i = 2/3 * total v - v i := rfl
theorem scatter_total (v : Amplitude) : total (scatter v) = total v := by
  simp [total,scatter_formula]; ring
theorem scatter_twice (v : Amplitude) : scatter (scatter v) = v := by
  funext i; rw [scatter_formula,scatter_total,scatter_formula]; ring
theorem scatter_const (c : ℝ) : scatter (fun _ => c) = fun _ => c := by
  funext i; rw [scatter_formula,total]; ring
theorem scatter_balanced (b : Amplitude) (h : b ∈ balanced) : scatter b = -b := by
  funext i; rw [scatter_formula, (balanced_iff b).mp h]; simp

def intensity (v : Amplitude) := (v 0)^2 + (v 1)^2 + (v 2)^2
theorem conserved (v : Amplitude) : intensity (scatter v) = intensity v := by
  simp [intensity,scatter_formula,total]; ring
theorem decompose (v : Amplitude) :
    ∃ c : ℝ, ∃ b : Amplitude, b ∈ balanced ∧ v = (fun _ => c) + b := by
  refine ⟨total v / 3,fun i => v i - total v / 3, ?_, ?_⟩
  · rw [balanced_iff,total]; unfold total; ring
  · funext; simp

theorem continuity_rule (v : Amplitude) (i j : Sign) :
    v i + scatter v i = v j + scatter v j := by
  simp only [scatter_formula]; ring
theorem flux_rule (v : Amplitude) : scatter v - v ∈ balanced := by
  rw [balanced_iff]
  have e : total (scatter v - v) = total (scatter v) - total v := map_sub flux _ _
  rw [e,scatter_total,sub_self]

/-- A real-valued field on the entire Y. -/
def mode (a : ℝ) (b : Amplitude) (x : Point) :=
  a * cos (radius x) +
  (b 0 * sin (fold 0 x) + b 1 * sin (fold 1 x) + b 2 * sin (fold 2 x)) / 2

theorem mode_cont (a : ℝ) (b : Amplitude) : Continuous (mode a b) := by
  unfold mode
  exact (continuous_const.mul (continuous_cos.comp radius_cont)).add
    ((((continuous_const.mul (continuous_sin.comp (fold_cont 0))).add (continuous_const.mul (continuous_sin.comp (fold_cont 1)))).add
      (continuous_const.mul (continuous_sin.comp (fold_cont 2)))).div_const _)

def profile (a v t : ℝ) := a * cos t + v * sin t
theorem mode_ray (a : ℝ) {b : Amplitude} (hb : b ∈ balanced) (i : Sign)
    {t : ℝ} (ht : 0 ≤ t) : mode a b (branch i t) = profile a (b i) t := by
  rw [balanced_iff, total] at hb
  have e : ∀ j : Sign, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases ht.eq_or_lt with h|h
  · subst t; simp [mode, radius, profile, fold]
  · rcases e i with rfl|rfl|rfl <;>
      simp [mode, profile, branch_pos _ h, radius, fold,
        show (0 : Sign) ≠ 2 by decide, show (1 : Sign) ≠ 2 by decide,
        show (2 : Sign) ≠ 0 by decide, show (2 : Sign) ≠ 1 by decide] <;>
      linear_combination -sin t / 2 * hb

theorem profile_deriv (a v t : ℝ) :
    HasDerivAt (profile a v) (profile v (-a) t) t := by
  convert ((hasDerivAt_cos t).const_mul a).add ((hasDerivAt_sin t).const_mul v) using 1
  · rfl
  · unfold profile; ring

theorem harmonic (a v t : ℝ) : deriv (deriv (profile a v)) t = -profile a v t := by
  rw [show deriv (profile a v) = profile v (-a) from funext fun r => (profile_deriv a v r).deriv,
    (profile_deriv v (-a) t).deriv]
  unfold profile; ring

theorem mode_derivative (a : ℝ) {b : Amplitude} (hb : b ∈ balanced) (i : Sign) :
    HasDerivWithinAt (fun t => mode a b (branch i t)) (b i) (Set.Ici 0) 0 := by
  have h := (profile_deriv a (b i) 0).hasDerivWithinAt (s := Set.Ici 0)
  rw [show profile (b i) (-a) 0 = b i by simp [profile]] at h
  exact h.congr (fun _ hr => mode_ray a hb i hr) (mode_ray a hb i le_rfl)

end Tripod
