module
public import Tripod.Algebra.Determinants

/-! The equation F(v) = z • v. No additivity or characteristic polynomial
is required of F. Weighted cycles are handled in every positive dimension. -/
@[expose] public section
noncomputable section
namespace Tripod
open Point

variable {I : Type}

def specP (F : Vec I → Vec I) : Set Point :=
  {z | ∃ v, v ≠ (fun _ => O) ∧ F v = act z v}

theorem right_cancel_point {x a b : Point} (hx : x ≠ O)
    (e : a ⊗ₚ x = b ⊗ₚ x) : a = b := by
  have eq := congrArg (fun y => y ⊗ₚ recip x hx) e
  simpa only [times_assoc, recip_right hx, times_unit] using eq

theorem zero_eigen_iff (A : M₂) : O ∈ specP (mult₂ A) ↔ detR A = 0 := by
  rw [← kernel_criterion]
  have h (v : V₂) : act O v = fun _ => O := by funext i; simp [act]
  simp [specP, hasNull, h]

theorem eigen_scale (l : List I) (A : Mat I I) (z : Point) (v : Vec I)
    (hv : applyM l A v = act z v) (k : Point) :
    applyM l A (act k v) = act z (act k v) := by
  rw [homogeneous, hv, ← vector_assoc, times_comm, vector_assoc]

theorem col_ne_zero (x y : Point) (h : x ≠ O ∨ y ≠ O) : col x y ≠ (fun _ => O) := by
  intro e
  rcases h with h|h
  · exact h (congrFun e false)
  · exact h (congrFun e true)

theorem eigen_two_iff (A : M₂) (z : Point) :
    z ∈ specP (mult₂ A) ↔
      ∃ x y, (x ≠ O ∨ y ≠ O) ∧
        (A false false ⊗ₚ x) ⊕ₚ (A false true ⊗ₚ y) = z ⊗ₚ x ∧
        (A true false ⊗ₚ x) ⊕ₚ (A true true ⊗ₚ y) = z ⊗ₚ y := by
  constructor
  · rintro ⟨v,hv,e⟩
    refine ⟨v false,v true,?_,(mult₂_apply A v false).symm.trans (congrFun e false),
      (mult₂_apply A v true).symm.trans (congrFun e true)⟩
    by_contra! h
    apply hv; funext i; cases i
    · exact h.1
    · exact h.2
  · rintro ⟨x,y,h,e,f⟩
    refine ⟨col x y, col_ne_zero x y h,?_⟩
    funext i; rw [mult₂_apply]
    cases i
    · exact e
    · exact f

theorem diag_spectrum (a b : Point) :
    specP (mult₂ (mat2 a O O b)) = {a,b} := by
  ext z
  simp only [eigen_two_iff,mat2,O_times,plus_O,O_plus,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨x,y,h,e,f⟩
    rcases h with h|h
    · exact Or.inl (right_cancel_point h e).symm
    · exact Or.inr (right_cancel_point h f).symm
  · rintro (rfl|rfl)
    · exact ⟨unit,O,Or.inl (by simp [unit]),rfl,by simp⟩
    · exact ⟨O,unit,Or.inr (by simp [unit]),by simp,rfl⟩

theorem anti_spectrum (b c : Point) :
    specP (mult₂ (mat2 O b c O)) = roots 2 (b ⊗ₚ c) := by
  ext z
  simp only [eigen_two_iff,mat2,O_times,O_plus,plus_O,roots,Set.mem_ofPred_eq,power,unit_times]
  constructor
  · rintro ⟨x,y,h,e,f⟩
    rcases h with h|h
    · apply right_cancel_point h
      rw [times_assoc, ← e, ← times_assoc, times_comm z b, times_assoc, ← f, times_assoc]
    · apply right_cancel_point h
      rw [times_assoc, ← f, ← times_assoc, times_comm z c, times_assoc, ← e,
        times_comm b c, times_assoc]
  · intro h
    by_cases hb : b = O
    · rw [hb,O_times] at h
      have hz : z = O := by
        by_contra hn
        exact nonzero_product hn hn h
      exact ⟨O,unit,Or.inr (by simp [unit]),by simp [hb],by simp [hz]⟩
    · exact ⟨b,z,Or.inl hb,times_comm _ _,(times_comm _ _).trans h.symm⟩

/-- At most one nonzero entry per row gives the indicated matrix action
for every ordering that contains each column exactly once. -/
def selectMatrix [DecidableEq I] (w : I → Point) (p : I → I) : Mat I I :=
  fun i j => if p i = j then w i else O

theorem reduce_one [DecidableEq I] (l : List I) (hn : l.Nodup) (k : I) (a : Point)
    (v : Vec I) :
    reduce (fun j => (if k = j then a else O) ⊗ₚ v j) l =
      if k ∈ l then a ⊗ₚ v k else O := by
  induction l with
  | nil => simp [reduce]
  | cons i l ih =>
    rw [List.nodup_cons] at hn
    rw [reduce, ih hn.2]
    by_cases h : k = i
    · subst k; simp [hn.1]
    · simp [h]

theorem select_action [DecidableEq I] (l : List I) (hn : l.Nodup) (hall : ∀ i, i ∈ l)
    (w : I → Point) (p : I → I) (v : Vec I) :
    applyM l (selectMatrix w p) v = (fun i => w i ⊗ₚ v (p i)) := by
  funext i
  simp only [applyM, selectMatrix, reduce_one l hn, ite_eq_left (hall _)]

def shift (n : ℕ) (w : Point) (v : Vec (Fin (n+1))) : Vec (Fin (n+1)) :=
  Fin.lastCases (w ⊗ₚ v 0) (fun i => v i.succ)

theorem shift_step {n : ℕ} (w : Point) (v : Vec (Fin (n+1))) (i : Fin n) :
    shift n w v i.castSucc = v i.succ := Fin.lastCases_castSucc _

theorem shift_last (n : ℕ) (w : Point) (v : Vec (Fin (n+1))) :
    shift n w v (Fin.last n) = w ⊗ₚ v 0 := by simp [shift]

theorem shift_rec {n : ℕ} {w z : Point} {v : Vec (Fin (n+1))}
    (e : shift n w v = act z v) (i : Fin (n+1)) :
    v i = power z i.val ⊗ₚ v 0 := by
  induction i using Fin.induction with
  | zero => simp [power]
  | succ i ih =>
    have f := congrFun e i.castSucc
    rw [shift_step, act, ih] at f
    rw [f, Fin.val_succ, power, times_comm (power z i.val), times_assoc]
    rfl

theorem shift_spectrum (n : ℕ) (w : Point) :
    specP (shift n w) = roots (n+1) w := by
  ext z
  constructor
  · rintro ⟨v,h,e⟩
    have h0 : v 0 ≠ O := by
      intro eq; apply h; funext i
      rw [shift_rec e i,eq,times_O]
    have f := congrFun e (Fin.last n)
    rw [shift_last, act, shift_rec e (Fin.last n)] at f
    apply right_cancel_point h0
    rw [power, times_comm (power z n), times_assoc]
    exact f.symm
  · intro h
    change power z (n+1) = w at h
    refine ⟨fun i => power z i.val,?_,?_⟩
    · intro e
      have g := congrFun e 0
      simp [power,unit] at g
    · funext i; induction i using Fin.lastCases with
      | last => simp [shift_last, act, ← h, power, times_comm]
      | cast i => simp [shift_step, act, power, times_comm]

def shiftMatrix (n : ℕ) (w : Point) : Mat (Fin (n+1)) (Fin (n+1)) :=
  selectMatrix (Fin.lastCases w (fun _ => unit))
    (Fin.lastCases 0 (fun i => i.succ))

theorem shift_action (n : ℕ) (w : Point) :
    applyM (List.finRange (n+1)) (shiftMatrix n w) = shift n w := by
  funext v
  rw [shiftMatrix, select_action _ (List.nodup_finRange _) List.mem_finRange]
  funext i
  induction i using Fin.lastCases with
  | last => simp [shift_last]
  | cast i => simp [shift_step]

theorem shift_matrix_spectrum (n : ℕ) (w : Point) :
    specP (applyM (List.finRange (n+1)) (shiftMatrix n w)) = roots (n+1) w := by
  rw [shift_action, shift_spectrum]

theorem spectrum_empty : specP (shift 2 (U 1)) = ∅ := by
  rw [shift_spectrum]
  exact roots_none one_pos (by decide) (by decide) (by decide)

theorem swap_unique : specP (mult₂ (mat2 O unit unit O)) = {unit} := by
  rw [anti_spectrum, unit_times]
  simpa [unit, rootAt] using (square_roots one_pos 0)

end Tripod
