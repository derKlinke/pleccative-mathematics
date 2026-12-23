module
public import Tripod.Geometry.Euclidean
public import Tripod.Algebra.Determinants
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Calculus in the closed orthants of a finite product of tripods. The
coordinates of a chart are real radii, including the shared faces. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point Set Filter Topology

variable {I J : Type}

def chart (σ : I → Sign) (r : I → ℝ) : Vec I :=
  fun i => branch (σ i) (r i)

def radii (x : Vec I) (i : I) := radius (x i)

theorem radii_nonneg (x : Vec I) : 0 ≤ radii x := fun i => radius_nonneg (x i)

theorem radii_chart (σ : I → Sign) {r : I → ℝ} (hr : 0 ≤ r) :
    radii (chart σ r) = r := funext fun i => radius_branch _ (hr i)

theorem chart_covers (x : Vec I) : chart (fun i => label (x i)) (radii x) = x :=
  funext fun _ => point_rep _

theorem chart_cont (σ : I → Sign) : Continuous (chart σ) :=
  continuous_pi fun i => (branch_cont (σ i)).comp (continuous_apply i)

theorem chart_gluing (σ τ : I → Sign) {r s : I → ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    chart σ r = chart τ s ↔ r = s ∧ ∀ i, σ i ≠ τ i → r i = 0 := by
  constructor
  · intro h
    have eq := congrArg radii h
    rw [radii_chart σ hr, radii_chart τ hs] at eq
    subst s
    refine ⟨rfl,fun i hi => ?_⟩
    by_contra hn
    have hp : 0 < r i := lt_of_le_of_ne (hr i) (Ne.symm hn)
    have e := congrFun h i
    simp [chart,branch_pos _ hp,hi] at e
  · rintro ⟨rfl,h⟩; funext i; unfold chart
    by_cases e : σ i = τ i
    · rw [e]
    · rw [h i e]; simp

theorem square_fold (x : Point) (j : Sign) {s : ℝ} (hs : 0 ≤ s) :
    d x (branch j s) ^ 2 = (s - fold j x) ^ 2 := by
  rcases hs.eq_or_lt with h|h
  · subst s; rw [branch_zero]
    cases x <;> simp [d,radius,fold]
  rw [branch_pos j h]
  cases x with
  | O => simp [fold,d,radius]
  | ray i a ha =>
    by_cases he : j = i
    · subst j; simp [fold,d,sq_abs]; ring
    · simp [fold,d,he,Ne.symm he]; ring

variable [Fintype I]

theorem chart_distance_sq (σ : I → Sign) {r s : I → ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    D (chart σ r) (chart σ s) ^ 2 = ∑ i, (r i - s i) ^ 2 := by
  rw [D_sq]; apply Finset.sum_congr rfl
  intro i _
  change dist (branch (σ i) (r i)) (branch (σ i) (s i)) ^ 2 = _
  rw [branch_dist,max_eq_left (show 0 ≤ r i from hr i),
    max_eq_left (show 0 ≤ s i from hs i),sq_abs]

theorem chart_distance_to (σ : I → Sign) {r : I → ℝ} (hr : 0 ≤ r) (x : Vec I) :
    D x (chart σ r) ^ 2 = ∑ i, (r i - fold (σ i) (x i)) ^ 2 := by
  rw [D_sq]
  exact Finset.sum_congr rfl fun i _ => square_fold (x i) (σ i) (hr i)

theorem orthant_nhds {r : I → ℝ} (hr : ∀ i, 0 < r i) : Ici 0 ∈ 𝓝 r := by
  change ∀ᶠ x in 𝓝 r, ∀ i, 0 ≤ x i
  exact eventually_all.mpr fun i =>
    ((continuous_apply i).continuousAt.eventually (lt_mem_nhds (hr i))).mono fun _ h => le_of_lt h

theorem orthant_unique : UniqueDiffOn ℝ (Ici (0 : I → ℝ)) := by
  apply uniqueDiffOn_convex (convex_Ici _)
  exact ⟨fun _ => 1, mem_interior_iff_mem_nhds.mpr (orthant_nhds (fun _ => one_pos))⟩

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def HasChartDeriv (f : Vec I → E) (σ : I → Sign) (L : (I → ℝ) →L[ℝ] E)
    (r : I → ℝ) : Prop :=
  0 ≤ r ∧ HasFDerivWithinAt (f ∘ chart σ) L (Ici 0) r

variable {f : Vec I → E} {σ τ : I → Sign} {L M : (I → ℝ) →L[ℝ] E} {r : I → ℝ}

theorem HasChartDeriv.unique (h : HasChartDeriv f σ L r) (k : HasChartDeriv f σ M r) :
    L = M := (orthant_unique r h.1).eq h.2 k.2

theorem HasChartDeriv.interior (h : HasChartDeriv f σ L r) (hr : ∀ i, 0 < r i) :
    HasFDerivAt (f ∘ chart σ) L r := h.2.hasFDerivAt (orthant_nhds hr)

omit [Fintype I] in
theorem HasChartDeriv.post {g : E → F} {B : E →L[ℝ] F} (h : HasChartDeriv f σ L r)
    (hg : HasFDerivAt g B (f (chart σ r))) : HasChartDeriv (g ∘ f) σ (B.comp L) r :=
  ⟨h.1,hg.comp_hasFDerivWithinAt r h.2⟩

omit [Fintype I] in
theorem HasChartDeriv.pullback {p : (J → ℝ) → (I → ℝ)} {y : J → ℝ}
    {P : (J → ℝ) →L[ℝ] (I → ℝ)} (h : HasChartDeriv f σ L (p y))
    (hp : HasFDerivWithinAt p P (Ici 0) y) (hm : MapsTo p (Ici 0) (Ici 0)) :
    HasFDerivWithinAt ((f ∘ chart σ) ∘ p) (L.comp P) (Ici 0) y :=
  h.2.comp y hp hm

theorem HasChartDeriv.outgoing (h : HasChartDeriv f σ L r) {v : I → ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (fun t : ℝ => f (chart σ (r + t • v))) (L v) (Ici 0) 0 := by
  let p := fun t : ℝ => r + t • v
  have hp : HasDerivWithinAt p v (Ici 0) 0 := by
    simpa [p] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add r).hasDerivWithinAt
      (s := Ici 0)
  have hm : MapsTo p (Ici 0) (Ici 0) := fun t ht => add_nonneg h.1 (smul_nonneg ht hv)
  have hh : HasFDerivWithinAt (f ∘ chart σ) L (Ici 0) (p 0) := by simpa [p] using h.2
  exact hh.comp_hasDerivWithinAt 0 hp hm

theorem HasChartDeriv.face (h : HasChartDeriv f σ L r) (k : HasChartDeriv f τ M r)
    (hr : chart σ r = chart τ r) {v : I → ℝ} (hv : 0 ≤ v)
    (hv' : ∀ i, σ i ≠ τ i → v i = 0) : L v = M v := by
  have he : (fun t : ℝ => f (chart σ (r + t • v))) =
      (fun t : ℝ => f (chart τ (r + t • v))) := by
    funext t; congr 1; funext i
    by_cases e : σ i = τ i
    · simp [chart,e]
    · simp [chart, hv' i e, ((chart_gluing _ _ h.1 k.1).mp hr).2 i e]
  have a := h.outgoing hv
  rw [he] at a
  have hd := uniqueDiffOn_Ici 0 0 le_rfl
  exact (a.derivWithin hd).symm.trans ((k.outgoing hv).derivWithin hd)

theorem HasChartDeriv.min_nonneg {g : Vec I → ℝ} {A : (I → ℝ) →L[ℝ] ℝ}
    (h : HasChartDeriv g σ A r) (hm : IsLocalMinOn (g ∘ chart σ) (Ici 0) r)
    {v : I → ℝ} (hv : 0 ≤ v) : 0 ≤ A v := by
  apply hm.hasFDerivWithinAt_nonneg h.2
  exact mem_posTangentConeAt_of_segment_subset
    ((convex_Ici (𝕜 := ℝ) (0 : I → ℝ)).segment_subset h.1 (add_nonneg h.1 hv))

omit [Fintype I] in
theorem radii_cont : Continuous (radii (I := I)) :=
  continuous_pi fun i => radius_cont.comp (continuous_apply i)

theorem charts_continuous_iff {X : Type} [TopologicalSpace X] (g : Vec I → X) :
    Continuous g ↔ ∀ σ : I → Sign, Continuous (g ∘ chart σ) := by
  classical
  constructor
  · exact fun h σ => h.comp (chart_cont _)
  · intro h
    rw [continuous_iff_isClosed]
    intro s hs
    let A (σ : I → Sign) := {x : Vec I | chart σ (radii x) = x}
    let B (σ : I → Sign) := ((g ∘ chart σ) ∘ radii) ⁻¹' s
    have he : g ⁻¹' s = ⋃ σ : I → Sign, A σ ∩ B σ := by
      ext x
      simp only [A,B,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_preimage,
        Function.comp_apply]
      constructor
      · intro hx; exact ⟨_,chart_covers x,by simpa [chart_covers] using hx⟩
      · rintro ⟨σ,hx,e⟩; rwa [hx] at e
    rw [he]
    exact isClosed_iUnion_of_finite (fun σ =>
      (isClosed_eq ((chart_cont σ).comp radii_cont) continuous_id).inter
        (hs.preimage ((h σ).comp radii_cont)))

omit [Fintype I] in
theorem HasChartDeriv.add {g : Vec I → E} (h : HasChartDeriv f σ L r)
    (k : HasChartDeriv g σ M r) : HasChartDeriv (f + g) σ (L + M) r :=
  ⟨h.1,h.2.add k.2⟩

theorem HasChartDeriv.mul {g h : Vec I → ℝ} {A B : (I → ℝ) →L[ℝ] ℝ}
    (hg : HasChartDeriv g σ A r) (hh : HasChartDeriv h σ B r) :
    HasChartDeriv (g * h) σ (g (chart σ r) • B + h (chart σ r) • A) r :=
  ⟨hg.1,hg.2.mul hh.2⟩

theorem HasChartDeriv.interior_min {g : Vec I → ℝ} {A : (I → ℝ) →L[ℝ] ℝ}
    (h : HasChartDeriv g σ A r) (hm : IsLocalMin (g ∘ chart σ) r)
    (hr : ∀ i, 0 < r i) : A = 0 :=
  hm.hasFDerivAt_eq_zero (h.interior hr)

end Tripod
