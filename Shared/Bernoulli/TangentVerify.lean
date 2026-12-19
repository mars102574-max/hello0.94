/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Bernoulli.TangentNumbers

@[expose] public section

namespace TangentNumbers

noncomputable section
open Polynomial

def knuth (n k : ℕ) : ℕ := (tangentPoly n).coeff k

@[simp, grind =] theorem knuth_zero (k : ℕ) : knuth 0 k = if k = 1 then 1 else 0 := by
  grind [knuth, tangentPoly, coeff_X]

theorem knuth_succ_zero (n : ℕ) : knuth (n + 1) 0 = knuth n 1 := by
  rw [knuth, knuth, tangentPoly_succ, add_mul, one_mul, coeff_add, coeff_derivative]
  simp

theorem knuth_succ (n k : ℕ) :
    knuth (n + 1) (k + 1) = k * knuth n k + (k + 2) * knuth n (k + 2) := by
  simp only [knuth, tangentPoly_succ, add_mul, one_mul, coeff_add]
  grind [coeff_X_pow_mul', coeff_derivative]

theorem knuth_eq_zero (n k : ℕ) (hk : n + 1 < k) : knuth n k = 0 := by
  induction n generalizing k with
  | zero => grind
  | succ => grind [knuth_succ, cases Nat]

theorem tangentNumber_eq_knuth (n : ℕ) : tangentNumber n = knuth (2 * n - 1) 0 := by
  rw [tangentNumber, knuth, coeff_zero_eq_eval_zero]

end

end TangentNumbers
