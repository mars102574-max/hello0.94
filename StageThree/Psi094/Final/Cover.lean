import Psi094.Final.Exponential

namespace Psi094.Final.Eval
set_option autoImplicit false
set_option maxHeartbeats 900000

structure Lattice where
  start : ℕ
  cells : ℕ

def step : ℚ := 1/2^38
def Lattice.origin (q : Lattice) : ℚ := q.start * step
def Lattice.stop (q : Lattice) : ℚ := q.origin + q.cells * step

def Lattice.check (q : Lattice) (l u : ℕ) : Bool :=
  decide (0 < l ∧ 0 < u ∧ 0 < q.cells ∧ q.origin < 2^96 ∧ q.stop < 2^96 ∧
    (exponential q.origin).2 ≤ l ∧ (u:ℚ) ≤ (exponential q.stop).1)

theorem Lattice.sound {l u : ℕ} {q : Lattice} (ok : q.check l u = true) :
    0 < q.cells ∧ (q.origin:ℝ) ≤ Real.log l ∧
      Real.log u ≤ (q.origin:ℝ) + q.cells * (step:ℝ) := by
  unfold check at ok
  obtain ⟨hl,hu,hn,ha,hb,hleft,hright⟩ := of_decide_eq_true ok
  have h₁ := (exp_bounds (by unfold origin step; positivity) ha).2
  have h₂ := (exp_bounds (by unfold stop origin step; positivity) hb).1
  have hv := (Rat.cast_le (K:=ℝ)).mpr hleft
  have hw := (Rat.cast_le (K:=ℝ)).mpr hright
  rw [Rat.cast_natCast] at hv hw
  refine ⟨hn,(Real.le_log_iff_exp_le (by exact_mod_cast hl)).mpr (h₁.trans hv),?_⟩
  have r := (Real.log_le_iff_le_exp (by exact_mod_cast hu : (0:ℝ) < u)).mpr (hw.trans h₂)
  rw [stop,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast] at r
  exact r

end Psi094.Final.Eval
