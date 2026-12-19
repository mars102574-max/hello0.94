/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Real

theorem sum_one_div_sqrt_le (ν : ℕ) :
    ∑ n ∈ Finset.Icc 1 ν, 1 / Real.sqrt n ≤ 2 * Real.sqrt ν := by
  induction ν with
  | zero => simp
  | succ k ih =>
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hb0 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have ha : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk0
    have hb : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have key : 1 / Real.sqrt ((k : ℝ) + 1)
        ≤ 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
      rw [div_le_iff₀ hb0]
      nlinarith [sq_nonneg (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ))]
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    linarith

end Real
