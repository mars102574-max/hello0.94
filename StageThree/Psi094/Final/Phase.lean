import Native.RiemannSiegel

/-! Signed rational arguments on a Q192 grid. Both enclosures must have
radius at most 2^-128. Failure of the reduction never supplies a sign. -/
namespace Psi094.Final.Eval
open Native Enclosure BSN
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 131072

def Q : ℕ := 2^192
theorem Q_pos : 0 < Q := by decide

private def piBox : Encl :=
  ⟨false, piNum% 100000000000000000000000000000000000000000000000000000000000000000000000000000000, piDen% 100000000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 100000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem piBox_ok : piBox.Encloses Real.pi := pi_near% 100000000000000000000000000000000000000000000000000000000000000000000000000000000

def fixedArg (x : ℚ) : Fx := Fx.ofRat (decide (x.num < 0)) x.num.natAbs x.den Q

theorem fixedArg_ok (x : ℚ) : (fixedArg x).Encloses Q (x:ℝ) := by
  have h : (x:ℝ) = sfrac (decide (x.num < 0)) x.num.natAbs x.den := by
    rw [Rat.cast_def]
    cases x.num <;> simp [sfrac, Int.cast_negSucc]
    ring
  rw [h]
  exact Fx.ofRat_encloses Q_pos x.den_pos _

def trig (x : ℚ) : Option (Fx × Fx) :=
  (Fx.ofEncl Q piBox).bind fun p => Fx.cosSin Q (p.divNat 2) (fixedArg x)

def fits128 (a : Fx) : Bool := decide (a.r * 2^128 ≤ Q)

def accurate (x : ℚ) : Bool :=
  match trig x with
  | none => false
  | some (c,s) => fits128 c && fits128 s

abbrev InRange (x : ℚ) := accurate x = true
def centerQ (a : Fx) : ℚ := (a.c:ℚ)/Q
def cosine (x : ℚ) : ℚ := centerQ ((trig x).getD (Fx.zero,Fx.zero)).1
def sine (x : ℚ) : ℚ := centerQ ((trig x).getD (Fx.zero,Fx.zero)).2
def epsilon : ℚ := 1 / 2^128

private theorem bound {a : Fx} {y : ℝ} (h : a.Encloses Q y) (ok : fits128 a = true) :
    |(centerQ a:ℝ) - y| ≤ (epsilon:ℝ) := by
  have hp : (0:ℝ) < Q := by exact_mod_cast Q_pos
  have he : (a.r:ℝ) * 2^128 ≤ (Q:ℝ) := by
    exact_mod_cast (of_decide_eq_true ok : a.r * 2^128 ≤ Q)
  unfold centerQ epsilon
  push_cast
  rw [abs_sub_comm]
  exact h.1.trans ((div_le_div_iff₀ hp (by positivity)).mpr (by simpa only [one_mul] using he))

theorem phase {x : ℚ} (hx : InRange x) :
    |(cosine x:ℝ) - Real.cos x| ≤ (epsilon:ℝ) ∧
    |(sine x:ℝ) - Real.sin x| ≤ (epsilon:ℝ) := by
  unfold InRange accurate at hx
  cases ht : trig x with
  | none => simp [ht] at hx
  | some z =>
    rcases z with ⟨c,s⟩
    simp only [ht,Bool.and_eq_true] at hx
    have h := ht
    unfold trig at h
    obtain ⟨p,hp,hs⟩ := Option.bind_eq_some_iff.mp h
    have hh := Fx.divNat_encloses Q_pos (by decide : 0 < 2)
      (Fx.ofEncl_encloses Q_pos piBox_ok hp)
    rw [Nat.cast_ofNat] at hh
    obtain ⟨hc,hs'⟩ := Fx.cosSin_encloses Q_pos hh (fixedArg_ok x) hs
    rw [cosine,sine,ht]
    exact ⟨bound hc hx.1,bound hs' hx.2⟩

#print axioms phase
end Psi094.Final.Eval
