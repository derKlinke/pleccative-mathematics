module
public import Tripod.Analysis.TaylorTails

/-! For each binary itinerary there is a scalar equation with one solution
in the open unit interval. The itinerary is interpreted dynamically in
ZeroSet. Index k encodes the comparison with the Taylor term of degree k+2. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point Set Filter Topology

abbrev Itinerary := ℕ → Bool

/-- True means that the current ray is retained. False means a switch. -/
def admissible (c : Itinerary) := c 0 = false ∧ ∀ k, c k = true → c (k+1) = false

def stepSign (b : Bool) : ℝ := if b then 1 else -1

def codeSign (c : Itinerary) : ℕ → ℝ
  | 0 => 1
  | k+1 => codeSign c k * stepSign (c k)

def codeTerm (c : Itinerary) (t : ℝ) (k : ℕ) :=
  codeSign c k * taylorSize t (k+2)

def codeTail (c : Itinerary) (t : ℝ) (k : ℕ) := ∑' j, codeTerm c t (j+k)
def codeRadius (c : Itinerary) (t : ℝ) (k : ℕ) := codeSign c k * codeTail c t k
def codeValue (c : Itinerary) (t : ℝ) := t + codeTail c t 0

variable (c : Itinerary) {t s : ℝ}

theorem stepSign_abs (b : Bool) : |stepSign b| = 1 := by
  cases b <;> norm_num [stepSign]

theorem stepSign_sq (b : Bool) : stepSign b ^ 2 = 1 := by
  cases b <;> norm_num [stepSign]

theorem codeSign_abs (k : ℕ) : |codeSign c k| = 1 := by
  induction k <;> simp_all [codeSign,abs_mul,stepSign_abs]

theorem codeSign_sq (k : ℕ) : codeSign c k ^ 2 = 1 := by
  rw [← sq_abs,codeSign_abs,one_pow]

theorem codeTerm_abs (ht : 0 ≤ t) (k : ℕ) : |codeTerm c t k| = taylorSize t (k+2) := by
  rw [codeTerm,abs_mul,codeSign_abs,one_mul,abs_of_nonneg (taylor_nonneg ht _)]

theorem code_summable (ht : 0 ≤ t) (k : ℕ) : Summable (fun j => codeTerm c t (j+k)) := by
  apply (taylor_summable t (k+2)).of_norm_bounded
  intro j; rw [Real.norm_eq_abs,codeTerm_abs c ht,Nat.add_assoc]

theorem codeTail_abs (ht : 0 ≤ t) (k : ℕ) : |codeTail c t k| ≤ taylorTail t (k+2) := by
  have h := norm_tsum_le_tsum_norm (code_summable c ht k).norm
  simpa only [Real.norm_eq_abs,codeTerm_abs c ht,Nat.add_assoc,codeTail,taylorTail] using h

theorem codeTail_succ (ht : 0 ≤ t) (k : ℕ) :
    codeTail c t k = codeTerm c t k + codeTail c t (k+1) := by
  simpa only [codeTail,zero_add,add_assoc,add_comm 1 k] using
    (code_summable c ht k).tsum_eq_zero_add

theorem codeRadius_abs (ht : 0 ≤ t) (k : ℕ) :
    |codeRadius c t k| ≤ taylorTail t (k+2) := by
  rw [codeRadius,abs_mul,codeSign_abs,one_mul]
  exact codeTail_abs c ht k

theorem codeRadius_succ (ht : 0 ≤ t) (k : ℕ) :
    codeRadius c t k = taylorSize t (k+2) + stepSign (c k) * codeRadius c t (k+1) := by
  unfold codeRadius
  rw [codeTail_succ c ht k,codeTerm,codeSign]
  linear_combination (taylorSize t (k+2)) * codeSign_sq c k -
    (codeSign c k * codeTail c t (k+1)) * stepSign_sq (c k)

theorem codeRadius_pos (ht : t ∈ Ioc (0:ℝ) 1) (k : ℕ) : 0 < codeRadius c t k := by
  have h : |stepSign (c k) * codeRadius c t (k+1)| ≤ taylorSize t (k+2) / 2 := by
    rw [abs_mul,stepSign_abs,one_mul]
    exact (codeRadius_abs c ht.1.le _).trans
      (taylor_tail_half (n := k+2) ⟨ht.1.le,ht.2⟩ (by omega))
  rw [codeRadius_succ c ht.1.le]
  linarith [(abs_le.mp h).1,taylor_pos ht.1 (k+2)]

theorem codeTail_continuous (k : ℕ) : ContinuousOn (fun t => codeTail c t k) (Icc 0 1) := by
  unfold codeTail
  apply continuousOn_tsum (f := fun j t => codeTerm c t (j+k)) _ (taylor_summable 1 (k+2))
  · intro j t ht
    rw [Real.norm_eq_abs,codeTerm_abs c ht.1,Nat.add_assoc]
    exact taylor_mono ht.1 ht.2 _
  · intro j
    unfold codeTerm taylorSize
    fun_prop

theorem codeValue_continuous : ContinuousOn (codeValue c) (Icc 0 1) :=
  continuousOn_id.add (codeTail_continuous c 0)

theorem codeValue_zero : codeValue c 0 = 0 := by
  simp [codeValue,codeTail,codeTerm,taylorSize]

theorem codeValue_one : 1 < codeValue c 1 := by
  have h := codeRadius_pos c (t := 1) (by simp) 0
  simpa [codeRadius,codeValue,codeSign] using h

theorem codeTail_change (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    |codeTail c t 1 - codeTail c s 1| ≤ 3/4 * (t-s) := by
  have ht' := hs.trans hst
  have e : taylorTail 1 2 ≤ 3/4 := by
    have e' := taylor_tail_bound (t := 1) (n := 2) (by simp) (by decide)
    norm_num [taylorSize,Nat.factorial] at e' ⊢
    exact e'
  let d := fun j => codeTerm c t (j+1) - codeTerm c s (j+1)
  have hd : Summable d := (code_summable c ht' 1).sub (code_summable c hs 1)
  calc
    _ = ‖∑' j, d j‖ := by
      unfold d codeTail
      rw [(code_summable c ht' 1).tsum_sub (code_summable c hs 1),Real.norm_eq_abs]
    _ ≤ ∑' j, ‖d j‖ := norm_tsum_le_tsum_norm hd.norm
    _ ≤ ∑' j, taylorSize 1 (j+2) * (t-s) := by
      apply hd.norm.tsum_le_tsum _ ((taylor_summable 1 2).mul_right _)
      intro j
      unfold d codeTerm
      rw [Real.norm_eq_abs,← mul_sub,abs_mul,codeSign_abs,one_mul]
      exact taylor_change hs hst ht (j+2)
    _ = taylorTail 1 2 * (t-s) := (taylor_summable 1 2).tsum_mul_right _
    _ ≤ _ := mul_le_mul_of_nonneg_right e (sub_nonneg.mpr hst)

theorem codeValue_slope (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (t-s)/4 ≤ codeValue c t - codeValue c s := by
  have h := (abs_le.mp (codeTail_change c hs hst ht)).1
  unfold codeValue
  rw [codeTail_succ c (hs.trans hst) 0,codeTail_succ c hs 0]
  simp only [codeTerm,codeSign,one_mul,zero_add]
  linarith [taylor_mono hs hst 2]

theorem codeValue_strict : StrictMonoOn (codeValue c) (Icc 0 1) := by
  intro s hs t ht hst
  linarith [codeValue_slope c hs.1 hst.le ht.2]

theorem code_equation : ∃! t : ℝ, t ∈ Ioo 0 1 ∧ codeValue c t = 1 := by
  obtain ⟨t,ht,h⟩ := intermediate_value_Icc zero_le_one (codeValue_continuous c)
    (show (1:ℝ) ∈ Icc (codeValue c 0) (codeValue c 1) by
      rw [codeValue_zero]; exact ⟨zero_le_one,(codeValue_one c).le⟩)
  have h0 : 0 < t := ht.1.lt_of_ne (by intro he; rw [← he,codeValue_zero] at h; norm_num at h)
  have h1 : t < 1 := ht.2.lt_of_ne (by intro he; rw [he] at h; exact (codeValue_one c).ne' h)
  refine ⟨t,⟨⟨h0,h1⟩,h⟩,?_⟩
  rintro s ⟨⟨hs0,hs1⟩,hs⟩
  exact (codeValue_strict c).injOn ⟨hs0.le,hs1.le⟩ ht (hs.trans h.symm)

def codeRoot (c : Itinerary) : ℝ := (code_equation c).exists.choose

theorem codeRoot_mem : codeRoot c ∈ Ioo 0 1 := (code_equation c).exists.choose_spec.1

theorem codeRoot_eq : codeValue c (codeRoot c) = 1 := (code_equation c).exists.choose_spec.2

theorem codeRoot_unique (ht : t ∈ Ioo (0:ℝ) 1) (h : codeValue c t = 1) : t = codeRoot c :=
  (code_equation c).unique ⟨ht,h⟩ ⟨codeRoot_mem c,codeRoot_eq c⟩

theorem codeRoot_initial : codeRadius c (codeRoot c) 0 = 1 - codeRoot c := by
  have h := codeRoot_eq c
  rw [codeValue] at h
  rw [codeRadius,codeSign,one_mul]
  linarith

end Tripod
