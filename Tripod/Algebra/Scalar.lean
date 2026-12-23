module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! The real metric tripod. Signs 0, 1, 2 mean positive, negative and pleccative. -/
@[expose] public section
noncomputable section
namespace Tripod
abbrev Sign := ZMod 3
inductive Point where
  | O
  | ray (s : Sign) (r : ℝ) (hr : 0 < r)
open Point

variable {s t u : Sign} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)

def radius : Point → ℝ
  | O => 0
  | ray _ a _ => a

/-- The label at the root is a convention. Recovering a point from its
label and radius is independent of this choice. -/
def label : Point → Sign
  | O => 0
  | ray s _ _ => s

theorem radius_nonneg (x : Point) : 0 ≤ radius x := by
  cases x <;> simp [radius]; linarith
theorem rad_zero (x : Point) : radius x = 0 ↔ x = O := by
  cases x <;> simp [radius]; linarith

theorem rad_pos {x : Point} (h : x ≠ O) : 0 < radius x :=
  lt_of_le_of_ne (radius_nonneg x) (Ne.symm (mt (rad_zero x).mp h))

def d : Point → Point → ℝ
  | O, y => radius y
  | x, O => radius x
  | ray s a _, ray t b _ => if s = t then |a-b| else a+b

theorem d_symm (x y : Point) : d x y = d y x := by
  cases x <;> cases y <;> simp [d, eq_comm, abs_sub_comm, add_comm]

theorem d_zero (x y : Point) : d x y = 0 ↔ x = y := by
  cases x <;> cases y <;> simp [d, radius]
  all_goals try linarith
  split <;> simp_all [sub_eq_zero]; linarith

def plus : Point → Point → Point
  | O, y => y
  | x, O => x
  | ray s a ha, ray t b hb =>
    if s = t then ray s (a+b) (add_pos ha hb)
    else if h : b < a then ray s (a-b) (sub_pos.mpr h)
    else if h : a < b then ray t (b-a) (sub_pos.mpr h)
    else O
infixl:65 " ⊕ₚ " => plus

@[simp] theorem plus_O (x : Point) : x ⊕ₚ O = x := by cases x <;> rfl
@[simp] theorem O_plus (x : Point) : O ⊕ₚ x = x := by cases x <;> rfl

theorem plus_comm (x y : Point) : x ⊕ₚ y = y ⊕ₚ x := by
  cases x <;> cases y <;> simp [plus]
  split_ifs <;> simp_all [add_comm]; linarith

theorem cancel (h : s ≠ t) : ray s a ha ⊕ₚ ray t a ha = O := by
  simp [plus, h]

theorem fails_assoc (hst : s ≠ t) (htu : t ≠ u) (hsu : s ≠ u) :
    (ray s a ha ⊕ₚ ray t a ha) ⊕ₚ ray u a ha ≠
    ray s a ha ⊕ₚ (ray t a ha ⊕ₚ ray u a ha) := by
  rw [cancel ha hst, cancel ha htu, O_plus, plus_O]
  simp [Ne.symm hsu]

theorem fails_cancel (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    ray s a ha ⊕ₚ ray t a ha = ray s a ha ⊕ₚ ray u a ha ∧
    ray t a ha ≠ ray u a ha := by simp [cancel ha hst, cancel ha hsu, htu]

/-! Subtraction is the fibre of translation. -/
def diff (target start : Point) := {x | start ⊕ₚ x = target}

theorem diff_O (y : Point) : diff y O = {y} := by ext; simp [diff]

def others (s : Sign) (a : ℝ) (h : 0 < a) : Set Point :=
  {x | ∃ t, s ≠ t ∧ x = ray t a h}

theorem other_labels (s t : Sign) : s ≠ t ↔ t = s+1 ∨ t = s+2 := by
  revert s t; decide

theorem others_two (s : Sign) : others s a ha =
    {ray (s+1) a ha, ray (s+2) a ha} ∧ ray (s+1) a ha ≠ ray (s+2) a ha := by
  constructor
  · ext x
    simp [others, other_labels, or_and_right, exists_or]
  · simp; revert s; decide

theorem diff_to_O (s : Sign) : diff O (ray s a ha) = others s a ha := by
  ext x
  cases x with
  | O => simp [diff, others]
  | ray t b hb =>
    simp [diff, others, plus]
    split_ifs <;> simp_all <;> linarith

theorem diff_equal (s : Sign) : diff (ray s a ha) (ray s a ha) = {O} := by
  ext x
  cases x with
  | O => simp [diff]
  | ray t b hb =>
    simp [diff, plus]
    split_ifs <;> simp_all [eq_comm] <;> linarith

theorem diff_out (s : Sign) (h : a < b) :
    diff (ray s b hb) (ray s a ha) = {ray s (b-a) (sub_pos.mpr h)} := by
  ext x
  cases x with
  | O => simp [diff, h.ne]
  | ray t c hc =>
    by_cases e : s = t
    · subst t; simp [diff, plus]; constructor <;> intro <;> linarith
    · simp [diff, plus, e, Ne.symm e]
      split_ifs <;> simp [Ne.symm e]; linarith

theorem diff_in (s : Sign) (h : b < a) :
    diff (ray s b hb) (ray s a ha) = others s (a-b) (sub_pos.mpr h) := by
  ext x
  cases x with
  | O => simp [diff, others, h.ne.symm]
  | ray t c hc =>
    by_cases e : s = t
    · subst t; simp [diff, others, plus]; linarith
    · simp [diff, others, plus, e]
      split_ifs <;> simp [Ne.symm e] <;> first | linarith | constructor <;> intro <;> linarith

theorem diff_across (h : s ≠ t) :
    diff (ray t b hb) (ray s a ha) = {ray t (a+b) (add_pos ha hb)} := by
  ext x
  cases x with
  | O => simp [diff, h]
  | ray u c hc =>
    by_cases e : u = t
    · subst u
      simp [diff, plus, h]
      split_ifs <;> simp [h] <;> first | linarith | constructor <;> intro <;> linarith
    · simp [diff, plus, e]
      split_ifs <;> simp [h, e]

theorem diff_radius {x y z : Point} (h : z ∈ diff y x) : radius z = d x y := by
  change x ⊕ₚ z = y at h
  subst y
  cases x <;> cases z <;> simp [d, radius, plus]
  split_ifs <;> simp_all [abs_eq_max_neg, max_def] <;> (try intro) <;> linarith


/-! Cyclic signs. Division requires an explicit nonzero denominator. -/
def unit := ray 0 1 one_pos
def times : Point → Point → Point
  | O, _ | _, O => O
  | ray s a ha, ray t b hb => ray (s+t) (a*b) (mul_pos ha hb)
infixl:70 " ⊗ₚ " => times

@[simp] theorem O_times (x : Point) : O ⊗ₚ x = O := by cases x <;> rfl
@[simp] theorem times_O (x : Point) : x ⊗ₚ O = O := by cases x <;> rfl
@[simp] theorem unit_times (x : Point) : unit ⊗ₚ x = x := by
  cases x <;> simp [times, unit]
@[simp] theorem times_unit (x : Point) : x ⊗ₚ unit = x := by
  cases x <;> simp [times, unit]

theorem times_comm (x y : Point) : x ⊗ₚ y = y ⊗ₚ x := by
  cases x <;> cases y <;> simp [times, add_comm, mul_comm]

theorem times_assoc (x y z : Point) : (x ⊗ₚ y) ⊗ₚ z = x ⊗ₚ (y ⊗ₚ z) := by
  cases x <;> cases y <;> cases z <;> simp [times, add_assoc, mul_assoc]

theorem distribute (x y z : Point) :
    x ⊗ₚ (y ⊕ₚ z) = (x ⊗ₚ y) ⊕ₚ (x ⊗ₚ z) := by
  cases x with
  | O => simp
  | ray s a ha =>
    cases y <;> cases z <;> simp [times, plus, mul_lt_mul_iff_right₀ ha]
    split_ifs <;> simp [mul_add, mul_sub]

theorem distribute_right (x y z : Point) :
    (x ⊕ₚ y) ⊗ₚ z = (x ⊗ₚ z) ⊕ₚ (y ⊗ₚ z) := by
  rw [times_comm, distribute, times_comm z x, times_comm z y]

def recip (x : Point) (hx : x ≠ O) : Point :=
  match x with
  | O => False.elim (hx rfl)
  | ray s a ha => ray (-s) a⁻¹ (inv_pos.mpr ha)

theorem recip_right {x : Point} (hx : x ≠ O) : x ⊗ₚ recip x hx = unit := by
  cases x with
  | O => contradiction
  | ray s a ha => simp [recip, times, unit, ha.ne']

theorem recip_left {x : Point} (hx : x ≠ O) : recip x hx ⊗ₚ x = unit := by
  rw [times_comm, recip_right]

def divide (y x : Point) (hx : x ≠ O) := y ⊗ₚ recip x hx

theorem division_iff {x : Point} (hx : x ≠ O) (z y : Point) :
    z ⊗ₚ x = y ↔ z = divide y x hx := by
  constructor
  · rintro rfl
    simp [divide, times_assoc, recip_right hx]
  · rintro rfl
    simp [divide, times_assoc, recip_left hx]

theorem division_formula (s t : Sign) :
    divide (ray t b hb) (ray s a ha) (by simp) =
    ray (t-s) (b/a) (div_pos hb ha) := by simp [divide, times, recip, sub_eq_add_neg, div_eq_mul_inv]

theorem mixed {x : Point} (hx : x ≠ O) (v w : Point) :
    {z | (z ⊗ₚ x) ⊕ₚ v = w} = (fun y => divide y x hx) '' diff w v := by
  ext z
  constructor
  · intro h
    exact ⟨z ⊗ₚ x, (plus_comm ..).trans h, (division_iff hx _ _).mp rfl |>.symm⟩
  · rintro ⟨y, hy, e⟩
    change z ⊗ₚ x ⊕ₚ v = w
    rw [(division_iff hx z y).mpr e.symm, plus_comm]
    exact hy


/-! Natural powers and the full fibre of every positive-degree power map. -/
def power (x : Point) : ℕ → Point
  | 0 => unit
  | n+1 => power x n ⊗ₚ x

theorem power_ray (s : Sign) (n : ℕ) :
    power (ray s a ha) n = ray ((n : Sign)*s) (a^n) (pow_pos ha n) := by
  induction n with
  | zero => simp [power, unit]
  | succ n ih => rw [power, ih]; simp [times, add_mul, pow_succ]

theorem power_O {n : ℕ} (hn : n ≠ 0) : power O n = O := by
  cases n <;> simp_all [power]

theorem power_add (x : Point) (m n : ℕ) :
    power x (m+n) = power x m ⊗ₚ power x n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [Nat.add_succ, power, ih, times_assoc, power]

def roots (n : ℕ) (y : Point) := {x | power x n = y}

theorem roots_O {n : ℕ} (hn : n ≠ 0) : roots n O = {O} := by
  ext x
  cases x <;> simp [roots, power_O hn, power_ray]

def rootAt (s : Sign) (a : ℝ) (ha : 0 < a) (n : ℕ) :=
  ray s (a ^ (n : ℝ)⁻¹) (Real.rpow_pos_of_pos ha _)

theorem rootAt_inj (n : ℕ) : Function.Injective (fun t => rootAt t a ha n) := by
  intro i j; simp [rootAt]

theorem root_iff {n : ℕ} (hn : n ≠ 0) (s t : Sign) :
    ray t b hb ∈ roots n (ray s a ha) ↔
      (n : Sign)*t = s ∧ b = a ^ (n : ℝ)⁻¹ := by
  simp only [roots, Set.mem_ofPred_eq, power_ray, ray.injEq]
  constructor
  · rintro ⟨e,rfl⟩
    exact ⟨e,(Real.pow_rpow_inv_natCast hb.le hn).symm⟩
  · rintro ⟨e,rfl⟩
    exact ⟨e,Real.rpow_inv_natCast_pow ha.le hn⟩

theorem sign_solve (k s t : Sign) (hk : k ≠ 0) : k*t = s ↔ t = k*s := by
  revert k s t; decide

theorem roots_single {n : ℕ} (hn : ¬ 3 ∣ n) (s : Sign) :
    roots n (ray s a ha) = {rootAt ((n : Sign)*s) a ha n} := by
  have h0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  have hk : (n : Sign) ≠ 0 := mt (CharP.cast_eq_zero_iff Sign 3 n).mp hn
  ext x
  cases x with
  | O => simp [roots, power_O h0, rootAt]
  | ray t b hb => rw [root_iff ha hb h0, sign_solve _ _ _ hk]; simp [rootAt]

theorem roots_three {n : ℕ} (hn : n ≠ 0) (hd : 3 ∣ n) :
    roots n (ray 0 a ha) = Set.range (fun t => rootAt t a ha n) := by
  have h : (n : Sign) = 0 := (CharP.cast_eq_zero_iff Sign 3 n).mpr hd
  ext x
  cases x with
  | O => simp [roots, power_O hn, rootAt]
  | ray t b hb => rw [root_iff ha hb hn]; simp [rootAt, h, eq_comm]

theorem roots_none {n : ℕ} (hn : n ≠ 0) (hd : 3 ∣ n) (hs : s ≠ 0) :
    roots n (ray s a ha) = ∅ := by
  have h : (n : Sign) = 0 := (CharP.cast_eq_zero_iff Sign 3 n).mpr hd
  ext x
  cases x with
  | O => simp [roots, power_O hn]
  | ray t b hb => rw [root_iff ha hb hn]; simp [h, Ne.symm hs]

theorem square_roots (s : Sign) :
    roots 2 (ray s a ha) = {rootAt (-s) a ha 2} := by
  rw [roots_single ha (by decide)]
  have e : ∀ t : Sign, (↑(2 : ℕ) : Sign)*t = -t := by decide
  rw [e]

theorem cube (s : Sign) :
    power (ray s a ha) 3 = ray 0 (a^3) (pow_pos ha 3) := by
  rw [power_ray, (CharP.cast_eq_zero_iff Sign 3 3).mpr (dvd_refl _), zero_mul]


/-! Folding a tripod onto a line, following Hotz et al., Definition 2.4. -/
def fold (i : Sign) : Point → ℝ
  | O => 0
  | ray s a _ => if i = s then a else -a

theorem fold_abs (i : Sign) (x : Point) : |fold i x| = radius x := by
  cases x with
  | O => simp [fold, radius]
  | ray j a ha => simp [fold,radius]; split <;> simp [abs_of_pos ha]

theorem fold_pair (x : Point) {i j : Sign} (h : i ≠ j) : fold i x + fold j x ≤ 0 := by
  cases x <;> simp [fold]; split_ifs <;> grind

theorem fold_square (i : Sign) (x : Point) : fold i x ^ 2 = radius x ^ 2 := by
  rw [← sq_abs,fold_abs]

theorem fold_label (x : Point) : fold (label x) x = radius x := by
  cases x <;> simp [label,fold,radius]

theorem fold_off {i : Sign} {x : Point} (h : i ≠ label x) : fold i x = -radius x := by
  cases x <;> simp_all [fold,label,radius]

theorem fold_pos_label {i : Sign} {x : Point} (h : 0 < fold i x) : i = label x := by
  by_contra e
  rw [fold_off e] at h
  linarith [radius_nonneg x]

theorem fold_le_radius (i : Sign) (x : Point) : fold i x ≤ radius x :=
  (le_abs_self _).trans (fold_abs _ _).le

theorem sum_ray_iff (x y : Point) (k : Sign) {u : ℝ} (hu : 0 < u) :
    x ⊕ₚ y = ray k u hu ↔ fold k x + fold k y = u := by
  cases x <;> cases y <;> simp [plus,fold,hu.ne] <;> split_ifs <;> grind

theorem fold_product (x : Point) (k j : Sign) {r : ℝ} (hr : 0 < r) :
    fold k (x ⊗ₚ ray j r hr) = fold (k-j) x * r := by
  cases x <;> simp [fold,times,sub_eq_iff_eq_add]

theorem row_ray_iff (a b : Point) (i j k : Sign) {r s u : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) :
    (a ⊗ₚ ray i r hr) ⊕ₚ (b ⊗ₚ ray j s hs) = ray k u hu ↔
      fold (k-i) a * r + fold (k-j) b * s = u := by
  rw [sum_ray_iff, fold_product, fold_product]

theorem fold_short (i : Sign) (x y : Point) :
    |fold i x - fold i y| ≤ d x y := by
  cases x <;> cases y <;> simp [fold, d, radius, abs_eq_max_neg, max_def]
  all_goals split_ifs <;> first | linarith | grind

theorem fold_exact (x y : Point) : ∃ i, |fold i x - fold i y| = d x y := by
  cases x with
  | O =>
    refine ⟨0, ?_⟩
    cases y with
    | O => simp [fold, d, radius]
    | ray t b hb => simp [fold, d, radius]; split <;> simp [abs_of_pos hb]
  | ray i a ha =>
    refine ⟨i, ?_⟩
    cases y with
    | O => simp [fold, d, radius, abs_of_pos ha]
    | ray j b hb => by_cases h : i = j <;> simp [fold, d, h, sub_neg_eq_add, abs_of_pos (add_pos ha hb)]

theorem d_nonneg (x y : Point) : 0 ≤ d x y := by
  obtain ⟨i,e⟩ := fold_exact x y
  rw [← e]; exact abs_nonneg _

theorem similarity (x y z : Point) :
    d (x ⊗ₚ y) (x ⊗ₚ z) = radius x * d y z := by
  cases x with
  | O => simp [d, radius]
  | ray i r hr =>
    cases y <;> cases z <;> simp [times, d, radius]
    split <;> simp [← mul_sub, abs_mul, abs_of_pos hr, mul_add]

/-- Rooted order along branches. -/
def before : Point → Point → Prop
  | O, _ => True
  | ray .., O => False
  | ray s a _, ray t b _ => s = t ∧ a ≤ b

theorem before_refl (x : Point) : before x x := by cases x <;> simp [before]
theorem before_antisymm {x y : Point} (h : before x y) (k : before y x) : x = y := by
  cases x <;> cases y <;> simp_all [before]
  exact le_antisymm h.2 k
theorem before_trans {x y z : Point} (h : before x y) (k : before y z) : before x z := by
  cases x <;> cases y <;> cases z <;> simp only [before] at *; grind
theorem before_path (x y : Point) :
    before x y ↔ radius x + d x y = radius y := by
  cases x <;> cases y <;> simp [before, radius, d]
  all_goals (try split_ifs) <;> (try simp_all [abs_eq_max_neg, max_def]) <;> (try split_ifs) <;>
    first | linarith | constructor <;> intro <;> linarith


theorem d_triangle (x y z : Point) : d x z ≤ d x y + d y z := by
  obtain ⟨i,e⟩ := fold_exact x z
  rw [← e]
  exact (abs_sub_le (fold i x) (fold i y) (fold i z)).trans
    (add_le_add (fold_short i x y) (fold_short i y z))

def doubleton (A : Set Point) : Prop := ∃ p q : Point, p ≠ q ∧ A = {p,q}

theorem two_others (s : Sign) : doubleton (others s a ha) :=
  ⟨_, _, (others_two ha s).2, (others_two ha s).1⟩

theorem not_two (x : Point) : ¬ doubleton {x} := by
  rintro ⟨p,q,h,e⟩
  have hp : p ∈ ({x} : Set Point) := by rw [e]; simp
  have hq : q ∈ ({x} : Set Point) := by rw [e]; simp
  exact h (Eq.trans (Set.mem_singleton_iff.mp hp) (Set.mem_singleton_iff.mp hq).symm)

theorem two_iff (y x : Point) :
    doubleton (diff y x) ↔ before y x ∧ y ≠ x := by
  cases x with
  | O => cases y <;> simp [diff_O, not_two, before]
  | ray s a ha =>
    cases y with
    | O => simp [diff_to_O, two_others, before]
    | ray t b hb =>
      by_cases h : s = t
      · subst t
        rcases lt_trichotomy a b with e|e|e
        · rw [diff_out ha hb s e]; simp [not_two, before, not_le.mpr e]
        · subst b; simp [diff_equal, not_two]
        · rw [diff_in ha hb s e]; simp [two_others, before, e.le, e.ne]
      · rw [diff_across ha hb h]; simp [not_two, before, Ne.symm h]

theorem one_or_two (y x : Point) :
    (∃ z, diff y x = {z}) ∨ doubleton (diff y x) := by
  cases x with
  | O => exact Or.inl ⟨_, diff_O y⟩
  | ray s a ha =>
    cases y with
    | O => rw [diff_to_O]; exact Or.inr (two_others ha s)
    | ray t b hb =>
      by_cases h : s = t
      · subst t
        rcases lt_trichotomy a b with e|e|e
        · exact Or.inl ⟨_,diff_out ha hb s e⟩
        · subst b; exact Or.inl ⟨_,diff_equal ha s⟩
        · rw [diff_in ha hb s e]; exact Or.inr (two_others _ s)
      · exact Or.inl ⟨_,diff_across ha hb h⟩


/-! The two-ray restriction is associative via a faithful fold. -/
def onPair (i j : Sign) : Point → Prop
  | O => True
  | ray t _ _ => t = i ∨ t = j

theorem pair_closed {x y : Point} (hx : onPair s t x) (hy : onPair s t y) :
    onPair s t (x ⊕ₚ y) := by
  cases x <;> cases y <;> simp [onPair, plus] at *
  all_goals first | assumption | split_ifs <;> simp <;> assumption

theorem fold_linear {x y : Point} (hx : onPair s t x) (hy : onPair s t y) :
    fold s (x ⊕ₚ y) = fold s x + fold s y := by
  cases x <;> cases y <;> simp [onPair, fold, plus] at *
  split_ifs <;> simp <;> (try split_ifs) <;> first | linarith | grind

theorem fold_faithful {x y : Point} (hx : onPair s t x) (hy : onPair s t y)
    (e : fold s x = fold s y) : x = y := by
  cases x <;> cases y <;> simp [onPair, fold] at * <;> grind

theorem pair_assoc {x y z : Point} (hx : onPair s t x) (hy : onPair s t y)
    (hz : onPair s t z) : (x ⊕ₚ y) ⊕ₚ z = x ⊕ₚ (y ⊕ₚ z) := by
  apply fold_faithful (pair_closed (pair_closed hx hy) hz) (pair_closed hx (pair_closed hy hz))
  rw [fold_linear (pair_closed hx hy) hz, fold_linear hx (pair_closed hy hz),
    fold_linear hx hy, fold_linear hy hz, add_assoc]

theorem nonzero_product {x y : Point} (hx : x ≠ O) (hy : y ≠ O) : x ⊗ₚ y ≠ O := by
  cases x <;> cases y <;> simp_all [times]

theorem unique_division (y x : Point) (hx : x ≠ O) : ∃! z, z ⊗ₚ x = y :=
  ⟨divide y x hx, (division_iff hx _ _).mpr rfl, fun z h => (division_iff hx z y).mp h⟩

theorem sign_count : Fintype.card Sign = 3 := by decide

theorem quadratic :
    {x | power x 2 ⊕ₚ unit = O} = {ray 1 1 one_pos, ray 2 1 one_pos} := by
  ext x
  cases x with
  | O => simp [power, unit]
  | ray s a ha =>
    have sq : a^2 = 1 ↔ a = 1 := by
      constructor
      · intro e
        have h := sq_eq_one_iff.mp e
        rcases h with h|h <;> linarith
      · rintro rfl; norm_num
    rw [Set.mem_ofPred_eq, plus_comm]
    change power _ 2 ∈ diff O (ray 0 1 one_pos) ↔ _
    rw [diff_to_O, (others_two one_pos 0).1, power_ray]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ray.injEq, sq]
    have signs : ∀ j : Sign, ((↑(2 : ℕ) : Sign)*j = 0+1 ∨ (↑(2 : ℕ) : Sign)*j = 0+2) ↔
        j = 1 ∨ j = 2 := by decide
    rw [← or_and_right, ← or_and_right, signs]

end Tripod
