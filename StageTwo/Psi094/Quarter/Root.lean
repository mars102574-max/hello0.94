import Psi094.Quarter.Checked

/-! Direct evaluation of the fractional part in the Riemann–Siegel formula.
The fixed lower bound C/K for 2π works both for small windows and at 37.5e9.
The integer division and square root contribute at most one Q96 ulp. -/
namespace Psi094.Quarter
open Real
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
set_option autoImplicit false
set_option maxHeartbeats 600000

abbrev K : Nat := 100000000000000000000
abbrev C : Nat := 628318530717958647692
abbrev R : Nat := 2^96

def whole (n d : Nat) :=
  Nat.sqrt (Nat.div (Nat.mul (Nat.mul n K) (Nat.mul R R)) (Nat.mul d C))

def part (n d ν : Nat) := Nat.sub (whole n d) (Nat.mul ν R)

theorem discrete (a b : ℕ) (hb : 0 < b) :
    let z := Nat.sqrt (a/b)
    (z:ℝ)^2 ≤ (a:ℝ)/b ∧ (a:ℝ)/b < ((z:ℝ)+1)^2 := by
  dsimp only
  constructor
  · rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
    exact_mod_cast (Nat.le_div_iff_mul_le hb).mp (Nat.sqrt_le' (a/b))
  · rw [div_lt_iff₀ (Nat.cast_pos.mpr hb)]
    have h := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_sqrt' (a/b))
    rw [Nat.succ_eq_add_one] at h
    exact_mod_cast h

theorem twoPi :
    1 ≤ 2*π*K/C ∧ 2*π*K/C ≤ (1+1/(K:ℝ))^2 := by
  norm_num [C,K]
  constructor <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]

theorem whole_bounds {n d : ℕ} (hd : 0 < d) :
    let u := Real.sqrt (((n:ℝ)/d)/(2*π))
    u * R < (whole n d:ℝ)+1 ∧
    (whole n d:ℝ) ≤ u * R * (1+1/(K:ℝ)) := by
  let u := Real.sqrt (((n:ℝ)/d)/(2*π))
  have hu : u^2 = ((n:ℝ)/d)/(2*π) := Real.sq_sqrt (by positivity)
  have hc : 0 < C := by decide
  have h := discrete (n*K*(R*R)) (d*C) (Nat.mul_pos hd hc)
  change (whole n d:ℝ)^2 ≤ _ ∧ _ < ((whole n d:ℝ)+1)^2 at h
  have he : ((↑(n*K*(R*R)) : ℝ) / ↑(d*C)) = (u * R)^2 * (2*π*K/C) := by
    rw [mul_pow,hu]
    simp only [Nat.cast_mul]
    have hc' := (Nat.cast_pos (α:=ℝ)).mpr hc
    have hd' := (Nat.cast_pos (α:=ℝ)).mpr hd
    field_simp
  rw [he] at h
  have hp : 0 ≤ u := Real.sqrt_nonneg _
  dsimp only
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    exact lt_of_le_of_lt (le_mul_of_one_le_right (sq_nonneg _) twoPi.1) h.2
  · apply le_of_sq_le_sq _ (by unfold K;positivity)
    rw [mul_pow (u * _)]
    exact h.1.trans (mul_le_mul_of_nonneg_left twoPi.2 (sq_nonneg _))

theorem part_spec {n d ν : ℕ} (hd : 0 < d) (hν : ν ≤ 80000)
    (hf : ⌊Real.sqrt (((n:ℝ)/d)/(2*π))⌋₊ = ν) :
    |(part n d ν : ℝ) / Q96R -
      (Real.sqrt (((n:ℝ)/d)/(2*π)) - (ν:ℝ))| ≤ 1 / Q48R := by
  let u := Real.sqrt (((n:ℝ)/d)/(2*π))
  have hl : (ν:ℝ) ≤ u := hf ▸ Nat.floor_le (Real.sqrt_nonneg _)
  have hh : u < (ν:ℝ) + 1 := by rw [← hf]; exact Nat.lt_floor_add_one u
  have hx : (ν:ℝ) ≤ 80000 := by exact_mod_cast hν
  have hmax : u < 80001 := by linarith
  have hb : u * R < (whole n d:ℝ) + 1 ∧ (whole n d:ℝ) ≤ u * R * (1+1/(K:ℝ)) := whole_bounds hd
  have hsub : ν * R ≤ whole n d := by
    have ht : (ν:ℝ) * R < (whole n d:ℝ)+1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) hb.1
    exact Nat.le_of_lt_succ (by exact_mod_cast ht)
  change |(↑(whole n d - ν*R):ℝ) / Q96R - (u - (ν:ℝ))| ≤ 1/Q48R
  rw [Nat.cast_sub hsub,Nat.cast_mul]
  norm_num [Q96R,Q48R,Q48,K,R] at hb ⊢
  exact abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2,hmax]⟩

#print axioms part_spec
end Psi094.Quarter
