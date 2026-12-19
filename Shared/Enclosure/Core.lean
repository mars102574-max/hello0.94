/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Enclosure.Sfrac
public import Enclosure.Defs

@[expose] public section

namespace Enclosure

def Real.IsNear (x : ℝ) (neg : Bool) (cn cd rn rd : ℕ) : Prop :=
  |x - sfrac neg cn cd| ≤ (rn : ℝ) / rd

theorem Real.IsNear.lower {x : ℝ} {neg : Bool} {cn cd rn rd : ℕ}
    (h : Real.IsNear x neg cn cd rn rd) : sfrac neg cn cd - (rn : ℝ) / rd ≤ x := by
  have := (abs_le.mp h).1; linarith

theorem Real.IsNear.upper {x : ℝ} {neg : Bool} {cn cd rn rd : ℕ}
    (h : Real.IsNear x neg cn cd rn rd) : x ≤ sfrac neg cn cd + (rn : ℝ) / rd := by
  have := (abs_le.mp h).2; linarith

theorem Real.IsNear.mk' {x : ℝ} {neg : Bool} {cn cd rn rd : ℕ}
    (hlo : sfrac neg cn cd - (rn : ℝ) / rd ≤ x) (hhi : x ≤ sfrac neg cn cd + (rn : ℝ) / rd) :
    Real.IsNear x neg cn cd rn rd := abs_le.mpr ⟨by linarith, by linarith⟩

theorem sfrac_eq_parts (neg : Bool) (cn cd : ℕ) :
    sfrac neg cn cd = ((numPos neg cn : ℝ) - (numNeg neg cn : ℝ)) / cd := by
  cases neg <;> simp [sfrac, numPos, numNeg, neg_div, sub_zero, zero_sub]

theorem abs_sfrac (neg : Bool) (cn cd : ℕ) : |sfrac neg cn cd| = (cn : ℝ) / cd := by
  rw [sfrac]
  cases neg <;> simp [abs_div, abs_of_nonneg]

theorem sfrac_mul (nx ny : Bool) (cnx cdx cny cdy : ℕ) :
    sfrac nx cnx cdx * sfrac ny cny cdy = sfrac (Bool.xor nx ny) (cnx * cny) (cdx * cdy) := by
  cases nx <;> cases ny <;> simp [sfrac] <;> ring

theorem Real.IsNear.const (neg : Bool) (cn cd : ℕ) :
    Real.IsNear (sfrac neg cn cd) neg cn cd (nat_lit 0) (nat_lit 1) := by
  simp [Real.IsNear]

theorem Real.IsNear.widen {x : ℝ} {n : Bool} {cn cd rn rd rn' rd' : ℕ}
    (h : Real.IsNear x n cn cd rn rd) (hrd : Nat.ble 1 rd) (hrd' : Nat.ble 1 rd')
    (hle : Nat.ble (rn.mul rd') (rn'.mul rd)) :
    Real.IsNear x n cn cd rn' rd' := by
  simp only [Nat.ble_eq, Nat.mul_eq] at hle
  have hrdR : (0:ℝ) < rd := pos_real_of_ble hrd
  have hrd'R : (0:ℝ) < rd' := pos_real_of_ble hrd'
  simp only [Real.IsNear] at h ⊢
  refine le_trans h ?_
  rw [div_le_div_iff₀ hrdR hrd'R]
  exact_mod_cast hle

end Enclosure
