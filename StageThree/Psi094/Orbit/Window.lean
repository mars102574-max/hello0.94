import Psi094.Orbit.Block

/-! The implementation doubles the number of sites at each level.
A model supplies the two central samples and the exact two-sided
cosine recurrence. -/
namespace Psi094.Orbit
open Buthe.StageTwo.Opt.OSBridge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

def right (a : Mode) := (a.pivot:ℝ)+1
def left (a : Mode) (n : ℕ) := right a - (2:ℝ)^n

structure Model (a : Mode) (g : ℕ) (f : ℝ → ℝ) : Prop where
  size : ∀ t, |f t| ≤ 1/12
  first : Near 21 (seed a g a.pivot) (f a.pivot)
  second : Near 21 (seed a g (Nat.add a.pivot 1)) (f (right a))
  cyclic : ∀ n : ℕ, n ≤ 12 → ∃ r : ℝ,
    |n48Val (ph a g (2^n)).re-r| ≤ 224/Q48R ∧ |r| ≤ 1 ∧
    ∀ t, f (t-2^n)+f (t+2^n) = 2*r*f t

theorem Model.pair_ok {a : Mode} {g n : ℕ} {f : ℝ → ℝ}
    (hf : Model a g f) (hn : n ≤ 13) :
    Block f n (2^n) (left a n) (pair a g n).1 ∧
    Block f n (2^n) (right a) (pair a g n).2 := by
  induction n with
  | zero =>
    simp only [pair,pow_zero,show left a 0 = a.pivot by simp [left,right]]
    exact ⟨singleton hf.first,singleton hf.second⟩
  | succ n ih =>
    obtain ⟨hl,hr⟩ := ih (by omega)
    obtain ⟨r,hc,hb,hw⟩ := hf.cyclic n (by omega)
    have fl (t : ℝ) : 2*r*f (left a n+t) - f (right a+t) = f (left a (n+1)+t) := by
      rw [← hw,show left a n+t+2^n = right a+t by unfold left;ring,
        show left a n+t-2^n=left a (n+1)+t by unfold left;rw [pow_succ];ring]
      ring
    have fr (t : ℝ) : 2*r*f (right a+t) - f (left a n+t) = f (right a+2^n+t) := by
      rw [← hw,show right a+t-2^n = left a n+t by unfold left;ring,
        show right a+t+2^n=right a+2^n+t by ring]
      ring
    have hl' := reflect (by omega) hf.size hc hb fl hl hr
    have hr' := reflect (by omega) hf.size hc hb fr hr hl
    have ht : left a (n+1) + ((2^n:ℕ):ℝ) = left a n := by
      unfold left
      push_cast
      rw [pow_succ]
      ring
    simp only [pair,extend,nat_shiftLeft_mul,one_mul,show (2:ℕ)^(n+1)=2^n+2^n by
      rw [pow_succ,mul_two]]
    exact ⟨hl'.stack hl.weaken ht,hr.weaken.stack hr' (by push_cast; rfl)⟩

theorem Model.row_ok {a : Mode} {g n : ℕ} {f : ℝ → ℝ}
    (hf : Model a g f) (hn : n ≤ 13) :
    Block f n (2^n+2^n) (left a n) (row a g n) := by
  obtain ⟨hu,hv⟩ := hf.pair_ok hn
  simp only [row,nat_shiftLeft_mul,one_mul]
  exact hu.stack hv (by unfold left;push_cast;ring)

#print axioms Model.row_ok
end
end Psi094.Orbit
