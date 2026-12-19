import Opt.OSFFTBridgeTrig
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Psi094.Final.Eval
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
set_option autoImplicit false
set_option maxHeartbeats 1000000

def arg (x : ℚ) : ℕ := ⌊x * 2^96⌋₊
def decode (v : ℕ) : ℚ := ((v:ℚ) - B48) / Q48
def cosine (x : ℚ) := decode (cosSinPos48 (arg x)).re
def sine (x : ℚ) := decode (cosSinPos48 (arg x)).im
def epsilon : ℚ := 225 / Q48
abbrev InRange (x : ℚ) := 0 ≤ x ∧ arg x ≤ 2^140

theorem decode_cast (v : ℕ) : (decode v:ℝ) = n48Val v := by
  unfold decode n48Val B48R Q48R
  push_cast
  rfl

private theorem phase_error {x : ℚ} (hx : 0 ≤ x) :
    |(arg x:ℝ)/Q96R - x| ≤ 1 / Q96R := by
  have ha : (arg x:ℚ) ≤ x * 2^96 := Nat.floor_le (by positivity)
  have hb : x * 2^96 < (arg x:ℚ) + 1 := Nat.lt_floor_add_one _
  have hl := (Rat.cast_le (K:=ℝ)).mpr ha
  have hr := (Rat.cast_lt (K:=ℝ)).mpr hb
  push_cast at hl hr
  have hv : Q96R = (2:ℝ)^96 := by norm_num [Q96R]
  rw [hv]
  have hn : (0:ℝ) < 2^96 := by norm_num
  apply abs_le.mpr
  constructor
  · rw [le_sub_comm, sub_neg_eq_add, ← add_div]
    exact (le_div_iff₀ hn).mpr hr.le
  · exact (sub_nonpos.mpr ((div_le_iff₀ hn).mpr hl)).trans
      (div_nonneg (by norm_num) hn.le)

theorem phase {x : ℚ} (hx : InRange x) :
    |(cosine x:ℝ) - Real.cos x| ≤ (epsilon:ℝ) ∧
    |(sine x:ℝ) - Real.sin x| ≤ (epsilon:ℝ) := by
  obtain ⟨c,s⟩ := cosSinPos48_spec hx.2
  have he := phase_error hx.1
  have h : 224 / Q48R + 1 / Q96R ≤ (epsilon:ℝ) := by
    norm_num [Q48R,Q96R,Q48,epsilon]
  rw [cosine,sine,decode_cast,decode_cast]
  exact ⟨(abs_sub_le _ _ _).trans ((add_le_add c
    ((Real.abs_cos_sub_cos_le _ _).trans he)).trans h),
    (abs_sub_le _ _ _).trans ((add_le_add s
    ((Real.abs_sin_sub_sin_le _ _).trans he)).trans h)⟩

end Psi094.Final.Eval
