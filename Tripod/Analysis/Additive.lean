module
public import Tripod.Analysis.Metric

/-! Rigidity of additive maps on the tripod. Translation fibres detect the
rooted order, so additivity already implies monotonicity on each ray.
No measurability or continuity hypothesis is imposed. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point

def AdditiveP (f : Point → Point) : Prop := ∀ x y, f (x ⊕ₚ y) = f x ⊕ₚ f y

variable {f : Point → Point} {x y : Point}

theorem radius_double (x : Point) : radius (x ⊕ₚ x) = 2 * radius x := by
  cases x <;> simp [plus, radius, two_mul]

theorem double_eq_zero (h : x ⊕ₚ x = O) : x = O := by
  have e := radius_double x
  rw [h,radius] at e
  exact (rad_zero x).mp (by linarith)

theorem additive_origin (hf : AdditiveP f) : f O = O := by
  have h : f O ⊕ₚ f O = f O := by rw [← hf,plus_O]
  have e := radius_double (f O)
  rw [h] at e
  exact (rad_zero _).mp (by linarith)

/-- The two solutions for an inward translation cancel each other. -/
theorem inward_pair (h : before x y) (hne : x ≠ y) :
    ∃ u v, y ⊕ₚ u = x ∧ y ⊕ₚ v = x ∧ u ⊕ₚ v = O := by
  have ho : ∃ (i : Sign) (r : ℝ) (hr : 0 < r), diff x y = others i r hr := by
    cases y with
    | O => cases x <;> simp_all [before]
    | ray j b hb =>
      cases x with
      | O => exact ⟨j,b,hb,diff_to_O hb j⟩
      | ray i a ha =>
        obtain ⟨rfl,hle⟩ := h
        have hlt := lt_of_le_of_ne hle (by rintro rfl; exact hne rfl)
        exact ⟨i,b-a,sub_pos.mpr hlt,diff_in hb ha i hlt⟩
  obtain ⟨i,r,hr,he⟩ := ho
  rw [(others_two hr i).1] at he
  refine ⟨ray (i+1) r hr, ray (i+2) r hr, ?_, ?_, cancel hr ?_⟩
  · change ray (i+1) r hr ∈ diff x y
    rw [he]; simp
  · change ray (i+2) r hr ∈ diff x y
    rw [he]; simp
  · exact fun e => (others_two hr i).2 (by rw [e])

theorem additive_before (hf : AdditiveP f) (h : before x y) : before (f x) (f y) := by
  by_cases e : x = y
  · rw [e]; exact before_refl _
  obtain ⟨u,v,hu,hv,he⟩ := inward_pair h e
  have pu : f u ∈ diff (f x) (f y) := (hf y u).symm.trans (congrArg f hu)
  have pv : f v ∈ diff (f x) (f y) := (hf y v).symm.trans (congrArg f hv)
  rcases one_or_two (f x) (f y) with ⟨z,hz⟩ | ht
  · rw [hz,Set.mem_singleton_iff] at pu pv
    have eq : f u = f v := pu.trans pv.symm
    have hc : f u ⊕ₚ f v = O := by rw [← hf,he,additive_origin hf]
    rw [← eq] at hc
    have h0 := double_eq_zero hc
    have ex : f x = f y := by rw [← hu,hf,h0,plus_O]
    rw [ex]; exact before_refl _
  · exact ((two_iff _ _).mp ht).1

theorem before_radius (h : before x y) : radius x ≤ radius y := by
  linarith [(before_path _ _).mp h, d_nonneg x y]

theorem before_radius_add (h : before x y) :
    radius (x ⊕ₚ y) = radius x + radius y := by
  cases x <;> cases y <;> simp_all [before,plus,radius]

theorem branch_before (i : Sign) {a b : ℝ} (h : a ≤ b) :
    before (branch i a) (branch i b) := by
  unfold branch
  split_ifs <;> simp_all [before]
  linarith

theorem branch_add (i : Sign) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    branch i (a+b) = branch i a ⊕ₚ branch i b := by
  rcases ha.eq_or_lt with e|e
  · subst a; simp
  rcases hb.eq_or_lt with h|h
  · subst b; simp
  rw [branch_pos i (add_pos e h),branch_pos i e,branch_pos i h]
  simp [plus]

def rayProfile (f : Point → Point) (i : Sign) (a : ℝ) := radius (f (branch i a))

theorem profile_mono (hf : AdditiveP f) (i : Sign) : Monotone (rayProfile f i) :=
  fun _ _ h => before_radius (additive_before hf (branch_before i h))

theorem profile_add (hf : AdditiveP f) (i : Sign) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rayProfile f i (a+b) = rayProfile f i a + rayProfile f i b := by
  unfold rayProfile
  rw [branch_add i ha hb, hf]
  rcases le_total a b with h|h
  · exact before_radius_add (additive_before hf (branch_before i h))
  · rw [plus_comm,add_comm]
    exact before_radius_add (additive_before hf (branch_before i h))

theorem profile_nat_mul (hf : AdditiveP f) (i : Sign) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    rayProfile f i (n*a) = n * rayProfile f i a := by
  induction n with
  | zero => simp [rayProfile,additive_origin hf,radius]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,profile_add hf i (by positivity) ha,ih,add_mul,one_mul]

/-- Squeeze the profile at a real radius between consecutive integer multiples
after dilation. This is the monotone Cauchy equation on a half-line. -/
theorem profile_linear (hf : AdditiveP f) (i : Sign) {a : ℝ} (ha : 0 ≤ a) :
    rayProfile f i a = rayProfile f i 1 * a := by
  let g := rayProfile f i
  have hc : 0 ≤ g 1 := radius_nonneg _
  have hnat (m : ℕ) : g m = m * g 1 := by
    simpa only [mul_one] using profile_nat_mul hf i (a := 1) zero_le_one m
  change g a = g 1 * a
  by_contra h
  have hp : 0 < |g a - g 1 * a| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨n, hn⟩ := exists_nat_gt (g 1 / |g a - g 1 * a|)
  have hlt := (div_lt_iff₀ hp).mp hn
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  let m : ℕ := ⌊(n:ℝ)*a⌋₊
  have hlo : (m : ℝ) ≤ n * a := Nat.floor_le (by positivity)
  have hhi : (n : ℝ) * a ≤ ↑(m+1 : ℕ) := by
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have hl : (m:ℝ) * g 1 ≤ n * g a := by
    rw [← hnat,show (n:ℝ) * g a = g (n*a) from (profile_nat_mul hf i ha n).symm]
    exact profile_mono hf i hlo
  have hu : (n:ℝ) * g a ≤ ↑(m+1 : ℕ) * g 1 := by
    rw [← hnat,show (n:ℝ) * g a = g (n*a) from (profile_nat_mul hf i ha n).symm]
    exact profile_mono hf i hhi
  have hl' := mul_le_mul_of_nonneg_right hlo hc
  have hu' := mul_le_mul_of_nonneg_right hhi hc
  rw [Nat.cast_succ] at hu hu'
  rw [← abs_of_nonneg hn0,← abs_mul] at hlt
  exact hlt.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem cancel_radius (h : x ⊕ₚ y = O) : radius x = radius y := by
  have e := diff_radius (x := x) (y := O) (z := y) h
  cases x <;> exact e.symm

theorem profile_unit (hf : AdditiveP f) (i : Sign) : rayProfile f i 1 = radius (f unit) := by
  rw [rayProfile,branch_pos i one_pos]
  by_cases h : i = 0
  · subst i; rfl
  · exact cancel_radius (by rw [← hf, unit, cancel one_pos h, additive_origin hf])

theorem additive_radius (hf : AdditiveP f) (x : Point) :
    radius (f x) = radius (f unit) * radius x := by
  have h := profile_linear hf (label x) (radius_nonneg x)
  rw [profile_unit hf,rayProfile,point_rep] at h
  exact h

theorem additive_similarity (hf : AdditiveP f) (x y : Point) :
    d (f x) (f y) = radius (f unit) * d x y := by
  obtain ⟨z,hz⟩ : ∃ z, z ∈ diff y x := by
    rcases one_or_two y x with ⟨z,hz⟩|⟨z,w,_,hz⟩ <;> exact ⟨z,by rw [hz]; simp⟩
  have he : f z ∈ diff (f y) (f x) := (hf x z).symm.trans (congrArg f hz)
  rw [← diff_radius he,additive_radius hf,diff_radius hz]

theorem additive_continuous (hf : AdditiveP f) : Continuous f := by
  have h : LipschitzWith ⟨radius (f unit), radius_nonneg _⟩ f :=
    LipschitzWith.of_dist_le_mul fun x y => (additive_similarity hf x y).le
  exact h.continuous

theorem additive_trivial (hf : AdditiveP f) (h : f unit = O) (x : Point) : f x = O := by
  rw [← rad_zero,additive_radius hf,h,radius,zero_mul]

theorem additive_nonzero (hf : AdditiveP f) (h : f unit ≠ O) (hx : x ≠ O) : f x ≠ O := by
  rw [Ne,← rad_zero,additive_radius hf]
  exact (mul_pos (rad_pos h) (rad_pos hx)).ne'

theorem comparable_label (h : before x y ∨ before y x) (hx : x ≠ O) (hy : y ≠ O) :
    label x = label y := by
  cases x <;> cases y <;> simp_all [before,label]
  grind

theorem additive_direction (hf : AdditiveP f) (h : f unit ≠ O)
    (i : Sign) {r : ℝ} (hr : 0 < r) :
    label (f (ray i r hr)) = label (f (U i)) := by
  apply comparable_label _ (additive_nonzero hf h (by simp))
    (additive_nonzero hf h (by simp [U]))
  rcases le_total r 1 with hle|hle
  · exact Or.inl (additive_before hf ⟨rfl,hle⟩)
  · exact Or.inr (additive_before hf ⟨rfl,hle⟩)

theorem additive_sign_injective (hf : AdditiveP f) (h : f unit ≠ O) :
    Function.Injective (fun i => label (f (U i))) := by
  intro i j he
  by_contra hne
  have hu : f (U i) ⊕ₚ f (U j) = O := by
    rw [← hf,U,U,cancel one_pos hne,additive_origin hf]
  have eq : f (U i) = f (U j) := by
    change label (f (U i)) = label (f (U j)) at he
    have er := cancel_radius hu
    exact (point_rep _).symm.trans (by rw [er,he,point_rep])
  rw [← eq] at hu
  exact additive_nonzero hf h (show U i ≠ O by simp [U]) (double_eq_zero hu)

/-- Each permutation of three cyclic labels is a translation or a reflection. -/
theorem sign_permutation (p : Sign → Sign) (hp : Function.Injective p) :
    (∀ i, p i = p 0 + i) ∨ (∀ i, p i = p 0 + -i) := by
  have e : ∀ a b c : Sign, a ≠ b → b ≠ c → a ≠ c →
      (b = a+1 ∧ c = a+2) ∨ (b = a+ -1 ∧ c = a+ -2) := by decide
  rcases e (p 0) (p 1) (p 2) (hp.ne (by decide)) (hp.ne (by decide))
      (hp.ne (by decide)) with h|h
  · left; intro i
    fin_cases i
    · exact (add_zero _).symm
    · exact h.1
    · exact h.2
  · right; intro i
    fin_cases i
    · change p 0 = p 0 + -(0:Sign); simp
    · exact h.1
    · exact h.2

theorem additive_on_ray (hf : AdditiveP f) (h : f unit ≠ O)
    (i : Sign) {r : ℝ} (hr : 0 < r) :
    f (ray i r hr) = branch (label (f (U i))) (radius (f unit) * r) := by
  have e := (point_rep (f (ray i r hr))).symm
  rw [additive_direction hf h,additive_radius hf,radius] at e
  exact e

/-- All additive maps are scalar multiplications, with an optional conjugation. -/
theorem additive_classification (f : Point → Point) :
    AdditiveP f ↔ (∀ x, f x = f unit ⊗ₚ x) ∨ (∀ x, f x = f unit ⊗ₚ starP x) := by
  constructor
  · intro hf
    by_cases h : f unit = O
    · exact Or.inl fun x => by rw [h,O_times,additive_trivial hf h]
    rcases sign_permutation _ (additive_sign_injective hf h) with hp|hp
    · left
      rintro (_|⟨i,r,hr⟩)
      · rw [additive_origin hf,times_O]
      rw [additive_on_ray hf h,hp i]
      exact ((product_branch (f unit) i hr.le).symm.trans (by rw [branch_pos i hr]))
    · right
      rintro (_|⟨i,r,hr⟩)
      · simp [starP,additive_origin hf]
      rw [additive_on_ray hf h,hp i]
      exact ((product_branch (f unit) (-i) hr.le).symm.trans (by rw [branch_pos _ hr]; rfl))
  · rintro (h|h) x y
    · rw [h (x ⊕ₚ y),h x,h y,distribute]
    · rw [h (x ⊕ₚ y),h x,h y,star_sum,distribute]

theorem additive_surjective (hf : AdditiveP f) (h : f unit ≠ O) : Function.Surjective f := by
  intro x
  obtain ⟨y,hy,_⟩ := unique_division x (f unit) h
  rcases (additive_classification f).mp hf with e|e
  · exact ⟨y,by rw [e,times_comm,hy]⟩
  · exact ⟨starP y,by rw [e,star_twice,times_comm,hy]⟩

theorem additive_bijective (hf : AdditiveP f) (h : f unit ≠ O) : Function.Bijective f := by
  refine ⟨?_, additive_surjective hf h⟩
  intro x y he
  have e := (d_zero _ _).mpr he
  rw [additive_similarity hf] at e
  exact (d_zero _ _).mp ((mul_eq_zero.mp e).resolve_left (rad_pos h).ne')

/-- An additive map fixing the multiplicative identity is an automorphism. -/
theorem additive_unital (hf : AdditiveP f) (h : f unit = unit) :
    f = id ∨ f = starP := by
  rcases (additive_classification f).mp hf with e|e
  · exact Or.inl (funext fun x => by rw [e x,h,unit_times]; rfl)
  · exact Or.inr (funext fun x => by rw [e x,h,unit_times])

end Tripod
