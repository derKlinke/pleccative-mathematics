module
public import Tripod.Geometry.Circle
@[expose] public section
noncomputable section
namespace Tripod
open Real Point

/-- The endpoints and duration of a chart are part of its type. -/
structure Route (a b : Plane) (L : ℝ) where
  f : ℝ → Plane
  pos : 0 < L
  start : f 0 = a
  finish : f L = b
  cont : Continuous f
  onSphere : ∀ t ∈ Set.Icc 0 L, sphere (f t)

variable {a b c : Plane} {L M : ℝ}

def forward (i j : Sign) : Route (X i) (Y j) Q where
  f := arc i j
  pos := qpos
  start := arc_start i j
  finish := arc_end i j
  cont := arc_cont i j
  onSphere := fun _ => arc_unit i j

def Route.reverse (r : Route a b L) : Route b a L where
  f t := r.f (L-t)
  pos := r.pos
  start := by simpa using r.finish
  finish := by simpa using r.start
  cont := r.cont.comp (continuous_const.sub continuous_id)
  onSphere := by
    rintro t ⟨ht,hu⟩
    exact r.onSphere _ ⟨by linarith,by linarith⟩

def Route.join (r : Route a b L) (s : Route b c M) : Route a c (L+M) where
  f t := if t ≤ L then r.f t else s.f (t-L)
  pos := add_pos r.pos s.pos
  start := by simp [r.pos.le, r.start]
  finish := by
    rw [ite_eq_right (by linarith [s.pos]), add_sub_cancel_left, s.finish]
  cont := by
    apply Continuous.if_le r.cont (s.cont.comp (continuous_id.sub continuous_const))
      continuous_id continuous_const
    intro t h
    change t = L at h
    change r.f t = s.f (t-L)
    rw [h, sub_self, r.finish, s.start]
  onSphere := by
    rintro t ⟨ht,hu⟩
    split
    · exact r.onSphere t ⟨ht,by assumption⟩
    · exact s.onSphere _ ⟨by linarith,by linarith⟩

def via (i j k : Sign) : Route (X i) (X k) (Q+Q) :=
  (forward i j).join (forward k j).reverse

def four (i j k l : Sign) := (via i j k).join (via k l i)
def six (i j k l m n : Sign) := ((via i j k).join (via k l m)).join (via m n i)

def Route.wave (r : Route a a L) (t : ℝ) : Plane :=
  let _ : Fact (0 < L) := ⟨r.pos⟩
  AddCircle.liftIco L 0 r.f (t : AddCircle L)

theorem Route.wave_cont (r : Route a a L) : Continuous r.wave := by
  let _ : Fact (0 < L) := ⟨r.pos⟩
  exact (AddCircle.liftIco_zero_continuous (r.start.trans r.finish.symm)
    r.cont.continuousOn).comp (AddCircle.continuous_mk' L)

theorem Route.wave_period (r : Route a a L) : Function.Periodic r.wave L := by
  intro t
  simp [wave]

theorem Route.wave_unit (r : Route a a L) (t : ℝ) : sphere (r.wave t) := by
  let _ : Fact (0 < L) := ⟨r.pos⟩
  let s := AddCircle.equivIco L 0 (t : AddCircle L)
  have hs := s.property
  exact r.onSphere s.val ⟨hs.1,hs.2.le.trans (zero_add L).le⟩

theorem Route.initial (r : Route a a L) {t : ℝ} (h : t ∈ Set.Ico 0 L) :
    r.wave t = r.f t := by
  let _ : Fact (0 < L) := ⟨r.pos⟩
  exact AddCircle.liftIco_coe_apply (by simpa using h : t ∈ Set.Ico 0 (0+L))

def Route.cosP (r : Route a a L) (t : ℝ) := (r.wave t).1
def Route.sinP (r : Route a a L) (t : ℝ) := (r.wave t).2
theorem Route.trig (r : Route a a L) :
    Continuous r.cosP ∧ Continuous r.sinP ∧ Function.Periodic r.cosP L ∧
    Function.Periodic r.sinP L ∧ ∀ t, (radius (r.cosP t))^2 + (radius (r.sinP t))^2 = 1 :=
  ⟨r.wave_cont.fst, r.wave_cont.snd, fun t => congrArg Prod.fst (r.wave_period t),
   fun t => congrArg Prod.snd (r.wave_period t), r.wave_unit⟩

theorem four_period (i j k l : Sign) : Function.Periodic (four i j k l).wave (2*π) := by
  have h := (four i j k l).wave_period
  rw [show 2*π = Q+Q+(Q+Q) by unfold Q; ring]
  exact h

theorem six_period (i j k l m n : Sign) :
    Function.Periodic (six i j k l m n).wave (3*π) := by
  have h := (six i j k l m n).wave_period
  rw [show 3*π = Q+Q+(Q+Q)+(Q+Q) by unfold Q; ring]
  exact h

theorem six_at_two_pi (i j k l m n : Sign) :
    (six i j k l m n).wave (2*π) = X m := by
  let p := (via i j k).join (via k l m)
  let q := via m n i
  have e : 2*π = Q+Q+(Q+Q) := by unfold Q; ring
  change (p.join q).wave (2*π) = X m
  rw [e, (p.join q).initial (show Q+Q+(Q+Q) ∈ Set.Ico 0 (Q+Q+(Q+Q)+(Q+Q)) from
    ⟨p.pos.le, lt_add_of_pos_right _ q.pos⟩)]
  simp only [Route.join, le_refl, ↓reduceIte, p.finish]

theorem six_not_two_pi {i m : Sign} (h : i ≠ m) (j k l n : Sign) :
    ¬ Function.Periodic (six i j k l m n).wave (2*π) := by
  intro bad
  have e := bad 0
  rw [zero_add, six_at_two_pi, (six i j k l m n).initial ⟨le_rfl,(six i j k l m n).pos⟩,
      Route.start] at e
  exact h ((endpoints i m).1.mp e.symm)

theorem graph_length : 9 * (∫ t in (0 : ℝ)..Q, speed t) = 9*π/2 := by
  rw [arc_length]; ring

end Tripod
