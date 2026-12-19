/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open scoped Nat

namespace TangentNumbers

noncomputable section

section Poly

open Polynomial

def tangentPoly : ℕ → ℕ[X]
  | 0 => X
  | (n + 1) => (1 + X ^ 2) * derivative (tangentPoly n)

lemma tangentPoly_succ (n : ℕ) :
    tangentPoly (n + 1) = (1 + X ^ 2) * derivative (tangentPoly n) :=
  rfl

def tangentNumber (n : ℕ) : ℕ :=
  (tangentPoly (2 * n - 1)).eval 0

def tanhPoly : ℕ → ℤ[X]
  | 0 => .X
  | (n + 1) => (1 - .X ^ 2 : ℤ[X]) * .derivative (tanhPoly n)

private lemma tanhPoly_succ (n : ℕ) :
    tanhPoly (n + 1) = (1 - .X ^ 2 : ℤ[X]) * .derivative (tanhPoly n) :=
  rfl

open Complex

private lemma map_tanhPoly (n : ℕ) :
    (tanhPoly n).map (algebraMap ℤ ℂ) =
      C (-I ^ (n + 1)) *
        ((tangentPoly n).map (algebraMap ℕ ℂ)).comp (C I * X) := by
  induction n with
  | zero =>
    simp only [tanhPoly, tangentPoly, map_X, X_comp, zero_add, pow_one]
    rw [← mul_assoc, ← C_mul, neg_mul, I_mul_I]
    simp
  | succ n ih =>
    have hCI : C I ^ 2 = -1 := by
      rw [← C_pow, I_sq, C_neg, C_1]
    have hI : C (-I ^ (n + 2)) = C (-I ^ (n + 1)) * C I := by
      grind [C_mul, pow_succ]
    rw [tanhPoly_succ, tangentPoly_succ]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_pow, map_X, ← derivative_map, ih, derivative_comp, derivative_mul,
      derivative_C, derivative_X, mul_comp, add_comp, one_comp, pow_comp, X_comp]
    grind

end Poly

section PowerSeries

open PowerSeries

section ForMathlib

private lemma coeff_iterate_derivative {R : Type*} [CommRing R] (f : R⟦X⟧) (n k : ℕ) :
    coeff k (d⁄dX^[n] f) = (k + 1).ascFactorial n * coeff (k + n) f := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coeff_derivative, ih, Nat.ascFactorial_succ,
      ← Nat.succ_ascFactorial]
    grind

private lemma coeff_zero_iterate {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    coeff 0 (d⁄dX^[n] f) = n ! * coeff n f := by simpa using coeff_iterate_derivative f n 0

end ForMathlib

def tanhSeries : ℚ⟦X⟧ :=
  (exp ℚ ^ 2 - 1) * (exp ℚ ^ 2 + 1)⁻¹

private lemma tanhSeries_mul_expSq_add_one :
    tanhSeries * (exp ℚ ^ 2 + 1) = exp ℚ ^ 2 - 1 := by
  simp [tanhSeries, mul_assoc, PowerSeries.inv_mul_cancel]

lemma ne_zero_of_coeff_ne_zero {R : Type*} [Semiring R] {p : R⟦X⟧} (n : ℕ) (h : p.coeff n ≠ 0) :
    p ≠ 0 := by
  grind

private lemma expSq_add_one_ne_zero : exp ℚ ^ 2 + 1 ≠ 0 :=
  ne_zero_of_coeff_ne_zero 0 (by simp)

private lemma constantCoeff_tanhSeries : constantCoeff tanhSeries = 0 := by simp [tanhSeries]

private lemma derivative_tanhSeries :
    d⁄dX tanhSeries = 1 - tanhSeries ^ 2 := by
  have hd : tanhSeries * (2 * (exp ℚ * exp ℚ)) + (exp ℚ ^ 2 + 1) * d⁄dX tanhSeries =
      2 * (exp ℚ * exp ℚ) := by
    simpa [derivative_exp] using congr(d⁄dX $tanhSeries_mul_expSq_add_one)
  refine mul_left_cancel₀ expSq_add_one_ne_zero ?_
  linear_combination hd - (1 - tanhSeries) * tanhSeries_mul_expSq_add_one

open scoped Polynomial

private lemma aeval_tanhSeries_map (p : ℤ[X]) :
    Polynomial.aeval tanhSeries (p.map (algebraMap ℤ ℚ)) = Polynomial.aeval tanhSeries p :=
  (Polynomial.aeval_eq_aeval_map (by ext; simp) p tanhSeries).symm

private lemma iterate_derivative_tanhSeries (n : ℕ) :
    d⁄dX^[n] tanhSeries = (tanhPoly n).aeval tanhSeries := by
  induction n with
  | zero => simp [tanhPoly]
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, ← aeval_tanhSeries_map (tanhPoly n), Derivation.map_aeval, derivative_tanhSeries,
      smul_eq_mul, Polynomial.derivative_map, aeval_tanhSeries_map, tanhPoly_succ]
    simp
    ring

private lemma constantCoeff_aeval_tanhSeries (p : ℤ[X]) :
    constantCoeff (p.aeval tanhSeries) = p.eval 0 := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp [map_mul, map_pow, constantCoeff_tanhSeries]

private lemma eval_tanhPoly (n : ℕ) :
    (tanhPoly n).eval 0 = n ! * coeff n tanhSeries := by
  rw [← constantCoeff_aeval_tanhSeries, ← coeff_zero_eq_constantCoeff_apply,
    ← iterate_derivative_tanhSeries n, coeff_zero_iterate]

private lemma eval_zero_map {R S : Type*} [CommSemiring R] [Semiring S] (f : R →+* S) (p : R[X]) :
    (p.map f).eval 0 = f (p.eval 0) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
      Polynomial.coeff_zero_eq_eval_zero]

private lemma eval_tangentPoly (m : ℕ) :
    (tangentPoly (2 * m + 1)).eval 0 = (-1) ^ m * (2 * m + 1)! * coeff (2 * m + 1) tanhSeries := by
  have hmap := congrArg (Polynomial.eval 0) (map_tanhPoly (2 * m + 1))
  have hI : -Complex.I ^ (2 * m + 2) = (-1) ^ m := by
    have he : 2 * m + 2 = 2 * (m + 1) := by ring
    rw [he, pow_mul, Complex.I_sq]
    ring
  simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, eval_zero_map, eq_intCast, eq_natCast, hI] at hmap
  have hq : (tanhPoly (2 * m + 1)).eval 0
      = (-1) ^ m * (((tangentPoly (2 * m + 1)).eval 0 : ℕ) : ℚ) := mod_cast hmap
  rw [eval_tanhPoly] at hq
  rw [mul_assoc, hq, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨m, rfl⟩, one_mul]

section

variable {R : Type*} [Semiring R] {p : R⟦X⟧}

@[simp] lemma coeff_mul_natCast {a k : ℕ} :
    coeff k (p * a : R⟦X⟧) = coeff k p * a := coeff_mul_C _ _ _

@[simp] lemma coeff_natCast_mul {a k : ℕ} :
    coeff k (a * p : R⟦X⟧) = a * coeff k p := coeff_C_mul _ _ _

@[simp] lemma coeff_mul_ofNat {a k : ℕ} [Nat.AtLeastTwo a] :
    coeff k (p * (ofNat(a) : R⟦X⟧)) = coeff k p * ofNat(a) := coeff_mul_C _ _ _

@[simp] lemma coeff_ofNat_mul {a k : ℕ} [Nat.AtLeastTwo a] :
    coeff k ((ofNat(a) : R⟦X⟧) * p) = ofNat(a) * coeff k p := coeff_C_mul _ _ _

end

theorem coeff_tanhSeries (m : ℕ) :
    coeff (2 * m + 1) tanhSeries =
      2 ^ (2 * m + 2) * (2 ^ (2 * m + 2) - 1) * bernoulli (2 * m + 2) / (2 * m + 2)! := by
  set D := bernoulliPowerSeries ℚ + bernoulli'PowerSeries ℚ with hD
  have hcoeffD : coeff (2 * m + 2) D = 2 * bernoulli (2 * m + 2) / (2 * m + 2)! := by
    simp [hD, map_add, bernoulliPowerSeries, bernoulli'PowerSeries]
    grind [bernoulli_eq_bernoulli'_of_ne_one]
  have main : 2 * X * tanhSeries = rescale 4 D - rescale 2 D := by
    have B3 : D * (exp ℚ - 1) = .X * (exp ℚ + 1) := by
      rw [hD, add_mul, bernoulliPowerSeries_mul_exp_sub_one,
        bernoulli'PowerSeries_mul_exp_sub_one]
      grind
    have h2 : rescale 2 D * (exp ℚ ^ 2 - 1) = 2 * .X * (exp ℚ ^ 2 + 1) := by
      simpa [exp_pow_eq_rescale_exp, map_ofNat] using congrArg (rescale 2) B3
    have h4 : rescale 4 D * (exp ℚ ^ 4 - 1) = 4 * .X * (exp ℚ ^ 4 + 1) := by
      simpa [exp_pow_eq_rescale_exp, map_ofNat] using congrArg (rescale 4) B3
    have hP : (exp ℚ ^ 2 + 1) * (exp ℚ ^ 2 - 1) ≠ 0 := by
      apply mul_ne_zero <;>
      · apply ne_zero_of_coeff_ne_zero 1
        simp [exp_pow_eq_rescale_exp]
    apply mul_right_cancel₀ hP
    linear_combination (2 * X * (exp ℚ ^ 2 - 1)) * tanhSeries_mul_expSq_add_one - h4 +
      (exp ℚ ^ 2 + 1) * h2
  have hcoeff := congrArg (coeff (2 * m + 2)) main
  have lhs : coeff (2 * m + 2) (X * (2 • tanhSeries)) = 2 * coeff (2 * m + 1) tanhSeries := by simp
  have rhs : coeff (2 * m + 2) (rescale 4 D - rescale 2 D) =
      (4 ^ (2 * m + 2) - 2 ^ (2 * m + 2)) * coeff (2 * m + 2) D := by grind [coeff_rescale]
  have h4eq : (4 ^ (2 * m + 2) : ℚ) = (2 ^ (2 * m + 2)) ^ 2 := by
    have : (4 : ℚ) = 2 ^ 2 := by norm_num
    rw [this, pow_right_comm]
  grind

theorem tangentNumber_eq (m : ℕ) :
    tangentNumber (m + 1) =
      (-1) ^ m * (2 * m + 1)! *
        2 ^ (2 * m + 2) * (2 ^ (2 * m + 2) - 1) * bernoulli (2 * m + 2) / (2 * m + 2)! := by
  grind [tangentNumber, eval_tangentPoly, coeff_tanhSeries]

end PowerSeries

example : tangentNumber 0 = 0 := by
  simp [tangentNumber, tangentPoly]

example : tangentNumber 1 = 1 := by
  simp [tangentNumber, tangentPoly]

example : tangentNumber 2 = 2 := by
  simp [tangentNumber, tangentPoly]

example : tangentNumber 3 = 16 := by
  simp [tangentNumber, tangentPoly]

end

end TangentNumbers
