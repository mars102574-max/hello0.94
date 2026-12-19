import Buthe.Spec
import Opt.OSFFTBridgeBase

/-!
# Stage 3 Base Range: Unconditional `Buthe.PsiBoundOn 11 N` via Reflected Prime-Power Sieve

Proves `Buthe.PsiBoundOn 11 N` (i.e. `∀ x : ℝ, 11 < x → x ≤ N → |Chebyshev.psi x - x| ≤ 47/50 * √x`)
for ALL real `x ∈ (11, N]` using:
1. Exact real-to-integer monotonicity reduction (`psiBoundOn_of_nat_bounds`), using only
   `Chebyshev.psi_eq_psi_coe_floor` and the elementary algebraic identity
   `(b - 47/50 √b) - (a - 47/50 √a) = (√b - √a)(√b + √a - 47/50) ≥ 0` for `1 ≤ a ≤ b`;
2. A pure-`Nat` Q96 prime-power sieve reusing `OSFFTBridgeBase.log1pInv96_spec` and
   `OSFFTBridgeTrig.verifiedQ96Consts` (`log2_96..log31_96`), verified by `decide +kernel`.

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.Opt.Stage3PsiBase

open Buthe ArithmeticFunction
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge

set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-! ### 1. Exact Real-to-Integer Reduction for `Buthe.PsiBoundOn` -/

private theorem sub_094_sqrt_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a - (47 / 50 : ℝ) * Real.sqrt a ≤ b - (47 / 50 : ℝ) * Real.sqrt b := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hsa : 1 ≤ Real.sqrt a := by simpa using Real.sqrt_le_sqrt ha
  have hsb : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hdiff : (b - (47 / 50 : ℝ) * Real.sqrt b) - (a - (47 / 50 : ℝ) * Real.sqrt a) =
      (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a - 47 / 50) := by
    have ha2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0
    have hb2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0
    nlinarith only [ha2, hb2]
  nlinarith only [hdiff, hsa, hsb]

/-- Checking `ψ(n) ≤ n + 47/50 √n` for `lo ≤ n ≤ hi` and `(n+1) - 47/50 √(n+1) ≤ ψ(n)` for
    `lo ≤ n < hi` unconditionally implies `Buthe.PsiBoundOn lo hi` for ALL real `x ∈ (lo, hi]`. -/
theorem psiBoundOn_of_nat_bounds {lo hi : ℕ} (hlo : 1 ≤ lo) (hord : lo < hi)
    (hUp : ∀ n : ℕ, lo ≤ n → n ≤ hi →
      Chebyshev.psi (n : ℝ) ≤ (n : ℝ) + (47 / 50 : ℝ) * Real.sqrt n)
    (hLo : ∀ n : ℕ, lo ≤ n → n < hi →
      ((n + 1 : ℕ) : ℝ) - (47 / 50 : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ Chebyshev.psi (n : ℝ)) :
    Buthe.PsiBoundOn lo hi := by
  intro x hxLo hxHi
  have hx0 : 0 ≤ x := by
    have : (1 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo
    linarith
  have hx1 : 1 ≤ x := by
    have : (1 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo
    linarith
  set n : ℕ := ⌊x⌋₊
  have hnLo : lo ≤ n := Nat.le_floor (by exact_mod_cast hxLo.le)
  have hnHi : n ≤ hi := Nat.floor_le_of_le (by exact_mod_cast hxHi)
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hxn1 : x < ((n + 1 : ℕ) : ℝ) := by simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x
  have hpsiEq : Chebyshev.psi x = Chebyshev.psi (n : ℝ) := by
    simpa [n] using Chebyshev.psi_eq_psi_coe_floor x
  rw [hpsiEq, abs_sub_le_iff]
  constructor
  · have h1 := hUp n hnLo hnHi
    have hsq : Real.sqrt (n : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hnx
    linarith
  · by_cases hEq : n = hi
    · have hxEq : x = (hi : ℝ) := le_antisymm hxHi (hEq ▸ hnx)
      have hprev := hLo (hi - 1) (by omega) (by omega)
      have hsucc : hi - 1 + 1 = hi := by omega
      rw [hsucc] at hprev
      have hmono : Chebyshev.psi ((hi - 1 : ℕ) : ℝ) ≤ Chebyshev.psi (hi : ℝ) :=
        Chebyshev.psi_mono (by exact_mod_cast Nat.sub_le hi 1)
      rw [hxEq, hEq]
      linarith
    · have hnLt : n < hi := lt_of_le_of_ne hnHi hEq
      have h1 := hLo n hnLo hnLt
      have h2 := sub_094_sqrt_mono hx1 hxn1.le
      linarith

/-! ### 2. Pure-`Nat` Prime-Power Classifier & Q96 Logarithm Stepper -/

/-- Exact Q96 log for small integers `1 ≤ n ≤ 32` using `log2_96..log31_96`. -/
def smallLog96 : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if Nat.ble n 1 then 0
    else if Nat.beq (Nat.land n 1) 0 then Nat.add log2_96 (smallLog96 fuel (Nat.shiftRight n 1))
    else if Nat.beq (Nat.mod n 3) 0 then Nat.add log3_96 (smallLog96 fuel (Nat.div n 3))
    else if Nat.beq (Nat.mod n 5) 0 then Nat.add log5_96 (smallLog96 fuel (Nat.div n 5))
    else if Nat.beq (Nat.mod n 7) 0 then Nat.add log7_96 (smallLog96 fuel (Nat.div n 7))
    else if Nat.beq (Nat.mod n 11) 0 then Nat.add log11_96 (smallLog96 fuel (Nat.div n 11))
    else if Nat.beq (Nat.mod n 13) 0 then Nat.add log13_96 (smallLog96 fuel (Nat.div n 13))
    else if Nat.beq (Nat.mod n 17) 0 then Nat.add log17_96 (smallLog96 fuel (Nat.div n 17))
    else if Nat.beq (Nat.mod n 19) 0 then Nat.add log19_96 (smallLog96 fuel (Nat.div n 19))
    else if Nat.beq (Nat.mod n 23) 0 then Nat.add log23_96 (smallLog96 fuel (Nat.div n 23))
    else if Nat.beq (Nat.mod n 29) 0 then Nat.add log29_96 (smallLog96 fuel (Nat.div n 29))
    else if Nat.beq (Nat.mod n 31) 0 then Nat.add log31_96 (smallLog96 fuel (Nat.div n 31))
    else 0

private theorem smallLog96_step {p lgP n : Nat} (hp : 2 ≤ p) (hn : p ≤ n)
    (hdiv : n % p = 0) (hlgP : |(lgP : ℝ) / Q96R - Real.log p| ≤ 1 / Q96R)
    {acc : Nat} {k : Nat} (hacc : |(acc : ℝ) / Q96R - Real.log (n / p : Nat)| ≤ (k : ℝ) / Q96R) :
    |((Nat.add lgP acc : Nat) : ℝ) / Q96R - Real.log n| ≤ ((k + 1 : Nat) : ℝ) / Q96R := by
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
  have hqPos : 0 < n / p := Nat.div_pos hn (by omega)
  have hlog : Real.log (n : ℝ) = Real.log (p : ℝ) + Real.log ((n / p : Nat) : ℝ) := by
    have hnEq : (n : ℝ) = (p : ℝ) * ((n / p : Nat) : ℝ) := by exact_mod_cast hmul.symm
    rw [hnEq, Real.log_mul (by exact_mod_cast (show 0 < p by omega) |>.ne') (by exact_mod_cast hqPos.ne')]
  rw [nat_add_eq, Nat.cast_add, add_div, hlog]
  have hsp : (lgP : ℝ) / Q96R + (acc : ℝ) / Q96R - (Real.log p + Real.log (n / p : Nat)) =
      ((lgP : ℝ) / Q96R - Real.log p) + ((acc : ℝ) / Q96R - Real.log (n / p : Nat)) := by ring
  rw [hsp, Nat.cast_add, Nat.cast_one, add_div]
  exact (abs_add_le _ _).trans (by linarith only [hlgP, hacc])

private theorem smallLog96_spec : ∀ (fuel n : Nat), 1 ≤ n → n ≤ 32 → n ≤ 2 ^ fuel →
    |((smallLog96 fuel n : Nat) : ℝ) / Q96R - Real.log n| ≤ (fuel : ℝ) / Q96R
  | 0, n, hn1, _, hpow => by
    have hn : n = 1 := by simp at hpow; omega
    subst hn; simp [smallLog96]
  | fuel + 1, n, hn1, hn32, hpow => by
    unfold smallLog96
    by_cases h1 : n ≤ 1
    · have hn : n = 1 := by omega
      subst hn; simp [Nat.ble, Q96R]; positivity
    · have hble : Nat.ble n 1 = false := Bool.eq_false_iff.mpr fun hc => h1 (Nat.le_of_ble_eq_true hc)
      simp only [hble, Bool.false_eq_true, ite_false]
      have hrec : ∀ p : Nat, 2 ≤ p → n % p = 0 →
          1 ≤ n / p ∧ n / p ≤ 32 ∧ n / p ≤ 2 ^ fuel := by
        intro p hp hd
        have hpn : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hd)
        refine ⟨Nat.div_pos hpn (by omega), (Nat.div_le_self n p).trans hn32, ?_⟩
        have h2 : 2 * (n / p) ≤ n := by
          calc 2 * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right _ hp
            _ = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
        have hpow' : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      have hvc := verifiedQ96Consts
      by_cases h2 : Nat.beq (Nat.land n 1) 0 = true
      · simp only [h2, ite_true]
        have hm2 : n % 2 = 0 := by
          have := Nat.eq_of_beq_eq_true h2; rwa [show Nat.land n 1 = n % 2 by simpa using nat_land_mask n 1] at this
        have hsr : Nat.shiftRight n 1 = n / 2 := by rw [nat_shiftRight_div]; rfl
        rw [hsr]
        have ⟨a, b, c⟩ := hrec 2 (by omega) hm2
        exact smallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm2)) hm2 hvc.log2
          (smallLog96_spec fuel (n / 2) a b c)
      · simp only [h2, Bool.false_eq_true, ite_false]
        by_cases h3 : Nat.beq (Nat.mod n 3) 0 = true
        · simp only [h3, ite_true]; have hm := Nat.eq_of_beq_eq_true h3; have ⟨a, b, c⟩ := hrec 3 (by omega) hm
          exact smallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log3 (smallLog96_spec fuel (n / 3) a b c)
        · simp only [h3, Bool.false_eq_true, ite_false]
          by_cases h5 : Nat.beq (Nat.mod n 5) 0 = true
          · simp only [h5, ite_true]; have hm := Nat.eq_of_beq_eq_true h5; have ⟨a, b, c⟩ := hrec 5 (by omega) hm
            exact smallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log5 (smallLog96_spec fuel (n / 5) a b c)
          · simp only [h5, Bool.false_eq_true, ite_false]
            by_cases h7 : Nat.beq (Nat.mod n 7) 0 = true
            · simp only [h7, ite_true]; have hm := Nat.eq_of_beq_eq_true h7; have ⟨a, b, c⟩ := hrec 7 (by omega) hm
              exact smallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log7 (smallLog96_spec fuel (n / 7) a b c)
            · simp only [h7, Bool.false_eq_true, ite_false]
              by_cases h11 : Nat.beq (Nat.mod n 11) 0 = true
              · simp only [h11, ite_true]; have hm := Nat.eq_of_beq_eq_true h11; have ⟨a, b, c⟩ := hrec 11 (by omega) hm
                exact smallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log11 (smallLog96_spec fuel (n / 11) a b c)
              · simp only [h11, Bool.false_eq_true, ite_false]
                by_cases h13 : Nat.beq (Nat.mod n 13) 0 = true
                · simp only [h13, ite_true]; have hm := Nat.eq_of_beq_eq_true h13; have ⟨a, b, c⟩ := hrec 13 (by omega) hm
                  exact smallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log13 (smallLog96_spec fuel (n / 13) a b c)
                · simp only [h13, Bool.false_eq_true, ite_false]
                  by_cases h17 : Nat.beq (Nat.mod n 17) 0 = true
                  · simp only [h17, ite_true]; have hm := Nat.eq_of_beq_eq_true h17; have ⟨a, b, c⟩ := hrec 17 (by omega) hm
                    exact smallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log17 (smallLog96_spec fuel (n / 17) a b c)
                  · simp only [h17, Bool.false_eq_true, ite_false]
                    by_cases h19 : Nat.beq (Nat.mod n 19) 0 = true
                    · simp only [h19, ite_true]; have hm := Nat.eq_of_beq_eq_true h19; have ⟨a, b, c⟩ := hrec 19 (by omega) hm
                      exact smallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log19 (smallLog96_spec fuel (n / 19) a b c)
                    · simp only [h19, Bool.false_eq_true, ite_false]
                      by_cases h23 : Nat.beq (Nat.mod n 23) 0 = true
                      · simp only [h23, ite_true]; have hm := Nat.eq_of_beq_eq_true h23; have ⟨a, b, c⟩ := hrec 23 (by omega) hm
                        exact smallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log23 (smallLog96_spec fuel (n / 23) a b c)
                      · simp only [h23, Bool.false_eq_true, ite_false]
                        by_cases h29 : Nat.beq (Nat.mod n 29) 0 = true
                        · simp only [h29, ite_true]; have hm := Nat.eq_of_beq_eq_true h29; have ⟨a, b, c⟩ := hrec 29 (by omega) hm
                          exact smallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log29 (smallLog96_spec fuel (n / 29) a b c)
                        · simp only [h29, Bool.false_eq_true, ite_false]
                          by_cases h31 : Nat.beq (Nat.mod n 31) 0 = true
                          · simp only [h31, ite_true]; have hm := Nat.eq_of_beq_eq_true h31; have ⟨a, b, c⟩ := hrec 31 (by omega) hm
                            exact smallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log31 (smallLog96_spec fuel (n / 31) a b c)
                          · exfalso
                            have hall : ∀ k : Nat, 2 ≤ k → k ≤ 32 →
                                k % 2 = 0 ∨ k % 3 = 0 ∨ k % 5 = 0 ∨ k % 7 = 0 ∨ k % 11 = 0 ∨
                                k % 13 = 0 ∨ k % 17 = 0 ∨ k % 19 = 0 ∨ k % 23 = 0 ∨ k % 29 = 0 ∨ k % 31 = 0 := by
                              decide
                            have hland : Nat.land n 1 = n % 2 := by simpa using nat_land_mask n 1
                            rcases hall n (by omega) hn32 with h | h | h | h | h | h | h | h | h | h | h
                            · exact h2 (Nat.beq_eq.mpr (by rw [hland]; exact h))
                            · exact h3 (Nat.beq_eq.mpr h)
                            · exact h5 (Nat.beq_eq.mpr h)
                            · exact h7 (Nat.beq_eq.mpr h)
                            · exact h11 (Nat.beq_eq.mpr h)
                            · exact h13 (Nat.beq_eq.mpr h)
                            · exact h17 (Nat.beq_eq.mpr h)
                            · exact h19 (Nat.beq_eq.mpr h)
                            · exact h23 (Nat.beq_eq.mpr h)
                            · exact h29 (Nat.beq_eq.mpr h)
                            · exact h31 (Nat.beq_eq.mpr h)

/-- Step `lg96` from `n - 1` to `n` (`n ≥ 2`). -/
@[inline] def nextLog96 (n prevLg : Nat) : Nat :=
  if Nat.ble n 32 then smallLog96 6 n
  else Nat.add prevLg (log1pInv96 (Nat.sub n 1))

private theorem nextLog96_spec {n prevLg : Nat} (hn : 2 ≤ n)
    (hprev : |((prevLg : ℝ) / Q96R) - Real.log (n - 1 : Nat)| ≤ ((64 * (n - 1) : Nat) : ℝ) / Q96R) :
    |((nextLog96 n prevLg : Nat) : ℝ) / Q96R - Real.log n| ≤ ((64 * n : Nat) : ℝ) / Q96R := by
  unfold nextLog96
  by_cases h32 : n ≤ 32
  · simp only [Nat.ble_eq.mpr h32, ite_true]
    have h1 := smallLog96_spec 6 n (by omega) h32 (by omega)
    refine h1.trans (div_le_div_of_nonneg_right ?_ Q96R_pos.le)
    have : (6 : Nat) ≤ 64 * n := by omega
    exact_mod_cast this
  · have hble : Nat.ble n 32 = false := Bool.eq_false_iff.mpr fun hc => h32 (Nat.le_of_ble_eq_true hc)
    simp only [hble, Bool.false_eq_true, ite_false]
    have hm32 : 32 ≤ n - 1 := by omega
    have hstep := log1pInv96_spec hm32
    have hlogEq : Real.log (n : ℝ) = Real.log ((n - 1 : Nat) : ℝ) + Real.log (1 + 1 / ((n - 1 : Nat) : ℝ)) := by
      have hmPos : (0 : ℝ) < ((n - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
      have hmul : (n : ℝ) = ((n - 1 : Nat) : ℝ) * (1 + 1 / ((n - 1 : Nat) : ℝ)) := by
        rw [mul_add, mul_one, mul_one_div_cancel hmPos.ne', Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [hmul, Real.log_mul hmPos.ne' (by positivity)]
    rw [nat_add_eq, Nat.cast_add, add_div, hlogEq]
    have hsp : (prevLg : ℝ) / Q96R + (log1pInv96 (Nat.sub n 1) : ℝ) / Q96R -
        (Real.log (n - 1 : Nat) + Real.log (1 + 1 / ((n - 1 : Nat) : ℝ))) =
        ((prevLg : ℝ) / Q96R - Real.log (n - 1 : Nat)) +
        ((log1pInv96 (n - 1) : ℝ) / Q96R - Real.log (1 + 1 / ((n - 1 : Nat) : ℝ))) := by
      rw [nat_sub_eq]; ring
    rw [hsp]
    have hsum : ((64 * (n - 1) : Nat) : ℝ) / Q96R + 64 / Q96R = ((64 * n : Nat) : ℝ) / Q96R := by
      rw [← add_div]; congr 1
      have : 64 * (n - 1) + 64 = 64 * n := by omega
      exact_mod_cast this
    exact (abs_add_le _ _).trans (by linarith only [hprev, hstep, hsum])

/-- Pure structural-recursion smallest prime factor (`ZERO WellFounded.fix`, instant in `decide +kernel`!). -/
def minOddDivAux (n : Nat) : Nat → Nat → Nat
  | 0, _ => n
  | fuel + 1, d =>
    if Nat.blt n (Nat.mul d d) then n
    else if Nat.beq (Nat.mod n d) 0 then d
    else minOddDivAux n fuel (Nat.add d 2)

@[inline] def fastMinFac (n : Nat) : Nat :=
  if Nat.beq (Nat.land n 1) 0 then 2
  else minOddDivAux n (Nat.add (Nat.shiftRight (Nat.sqrt n) 1) 1) 3

private theorem minOddDivAux_eq_minFac {n : Nat} (hn : 2 ≤ n) (hodd : n % 2 ≠ 0) :
    ∀ (fuel d : Nat), 3 ≤ d → d % 2 = 1 → n < (d + 2 * fuel) * (d + 2 * fuel) →
      (∀ k, 2 ≤ k → k < d → ¬ k ∣ n) → minOddDivAux n fuel d = n.minFac
  | 0, d, _, _, hlt, hno => by
    unfold minOddDivAux
    have hprime : n.Prime := by
      refine Nat.prime_def_lt'.mpr ⟨hn, fun m hm2 hmn hm => ?_⟩
      have hq : n / m ∣ n := Nat.div_dvd_of_dvd hm
      have hq2 : 2 ≤ n / m := by
        have hmul := Nat.mul_div_cancel' hm
        have : 1 < n / m := by nlinarith
        omega
      by_cases hmd : m < d
      · exact hno m hm2 hmd hm
      · have hqd : n / m < d := by
          have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
          simp only [Nat.mul_zero, Nat.add_zero] at hlt
          nlinarith
        exact hno (n / m) hq2 hqd hq
    exact hprime.minFac_eq.symm
  | fuel + 1, d, hd3, hdOdd, hlt, hno => by
    unfold minOddDivAux
    by_cases hgt : n < d * d
    · have hblt : Nat.blt n (Nat.mul d d) = true := Nat.blt_eq.mpr (by simpa only [nat_mul_eq] using hgt)
      simp only [hblt, ite_true]
      have hprime : n.Prime := by
        refine Nat.prime_def_lt'.mpr ⟨hn, fun m hm2 hmn hm => ?_⟩
        have hq : n / m ∣ n := Nat.div_dvd_of_dvd hm
        have hq2 : 2 ≤ n / m := by
          have hmul := Nat.mul_div_cancel' hm
          have : 1 < n / m := by nlinarith
          omega
        by_cases hmd : m < d
        · exact hno m hm2 hmd hm
        · have hqd : n / m < d := by
            have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
            nlinarith
          exact hno (n / m) hq2 hqd hq
      exact hprime.minFac_eq.symm
    · have hblt : Nat.blt n (Nat.mul d d) = false :=
        Bool.eq_false_iff.mpr fun hc => hgt (by simpa only [nat_mul_eq] using Nat.blt_eq.mp hc)
      simp only [hblt, Bool.false_eq_true, ite_false]
      by_cases hdvd : n % d = 0
      · have hbeq : Nat.beq (Nat.mod n d) 0 = true := Nat.beq_eq.mpr hdvd
        simp only [hbeq, ite_true]
        have hle1 : n.minFac ≤ d := Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hdvd)
        have hle2 : d ≤ n.minFac := by
          by_contra hltM
          exact hno n.minFac (Nat.minFac_prime (by omega)).two_le (by omega) (Nat.minFac_dvd n)
        exact le_antisymm hle2 hle1
      · have hbeq : Nat.beq (Nat.mod n d) 0 = false :=
          Bool.eq_false_iff.mpr fun hc => hdvd (Nat.eq_of_beq_eq_true hc)
        simp only [hbeq, Bool.false_eq_true, ite_false]
        rw [nat_add_eq]
        refine minOddDivAux_eq_minFac hn hodd fuel (d + 2) (by omega) (by omega)
          (by simpa [show d + 2 + 2 * fuel = d + 2 * (fuel + 1) by omega] using hlt) ?_
        intro k hk2 hkd2 hkn
        by_cases hkd : k < d
        · exact hno k hk2 hkd hkn
        · by_cases hke : k = d
          · subst hke; exact hdvd (Nat.mod_eq_zero_of_dvd hkn)
          · have hke1 : k = d + 1 := by omega
            subst hke1
            have h2k : 2 ∣ d + 1 := Nat.dvd_of_mod_eq_zero (by omega)
            exact hodd (Nat.mod_eq_zero_of_dvd (h2k.trans hkn))

private theorem fastMinFac_eq_minFac {n : Nat} (hn : 2 ≤ n) : fastMinFac n = n.minFac := by
  unfold fastMinFac
  have hland : Nat.land n 1 = n % 2 := by simpa using nat_land_mask n 1
  by_cases hev : n % 2 = 0
  · have hbeq : Nat.beq (Nat.land n 1) 0 = true := by rw [hland]; exact Nat.beq_eq.mpr hev
    simp only [hbeq, ite_true]
    have hle1 : n.minFac ≤ 2 := Nat.minFac_le_of_dvd le_rfl (Nat.dvd_of_mod_eq_zero hev)
    have hle2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    omega
  · have hbeq : Nat.beq (Nat.land n 1) 0 = false :=
      Bool.eq_false_iff.mpr fun hc => hev (by rw [← hland]; exact Nat.eq_of_beq_eq_true hc)
    simp only [hbeq, Bool.false_eq_true, ite_false]
    have hsh : Nat.shiftRight (Nat.sqrt n) 1 = Nat.sqrt n / 2 := by rw [nat_shiftRight_div]; rfl
    have hlt : n < (3 + 2 * (Nat.add (Nat.shiftRight (Nat.sqrt n) 1) 1)) *
        (3 + 2 * (Nat.add (Nat.shiftRight (Nat.sqrt n) 1) 1)) := by
      have hsq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      have hge : Nat.sqrt n + 1 ≤ 3 + 2 * (Nat.add (Nat.shiftRight (Nat.sqrt n) 1) 1) := by
        rw [nat_add_eq, hsh]; omega
      exact lt_of_lt_of_le hsq (Nat.mul_le_mul hge hge)
    refine minOddDivAux_eq_minFac hn hev _ 3 (by omega) (by omega) hlt ?_
    intro k hk2 hk3 hkn
    have hkEq : k = 2 := by omega
    subst hkEq; exact hev (Nat.mod_eq_zero_of_dvd hkn)

/-- Test whether `m` is a power of `d` (`d ≥ 2`), with explicit fuel (`20` suffices up to `2^20`). -/
def isPowOf (d : Nat) : Nat → Nat → Bool
  | 0, m => Nat.beq m 1
  | fuel + 1, m =>
    if Nat.beq m 1 then true
    else if Nat.beq (Nat.mod m d) 0 then isPowOf d fuel (Nat.div m d)
    else false

private theorem isPowOf_true {d : Nat} (hd : 2 ≤ d) : ∀ (fuel m : Nat),
    isPowOf d fuel m = true → ∃ k, m = d ^ k
  | 0, m, h => ⟨0, by simpa [isPowOf] using Nat.eq_of_beq_eq_true h⟩
  | fuel + 1, m, h => by
    unfold isPowOf at h
    by_cases h1 : m = 1
    · exact ⟨0, by simp [h1]⟩
    · have hb1 : Nat.beq m 1 = false := Bool.eq_false_iff.mpr fun hc => h1 (Nat.eq_of_beq_eq_true hc)
      simp only [hb1, Bool.false_eq_true, ite_false] at h
      split at h
      · rename_i hdiv
        obtain ⟨k, hk⟩ := isPowOf_true hd fuel (Nat.div m d) h
        refine ⟨k + 1, ?_⟩
        have hmul : m = d * (m / d) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hdiv))).symm
        have hk' : m / d = d ^ k := hk
        rw [hmul, hk', pow_succ']
      · cases h

private theorem isPowOf_false {d : Nat} (hd : 2 ≤ d) : ∀ (fuel m : Nat),
    1 ≤ m → m < 2 ^ fuel → isPowOf d fuel m = false →
    ∃ k r, m = d ^ k * r ∧ 1 < r ∧ ¬ d ∣ r
  | 0, m, hm1, hlt, _ => by simp at hlt; omega
  | fuel + 1, m, hm1, hlt, h => by
    unfold isPowOf at h
    by_cases h1 : m = 1
    · simp [h1] at h
    · have hb1 : Nat.beq m 1 = false := Bool.eq_false_iff.mpr fun hc => h1 (Nat.eq_of_beq_eq_true hc)
      simp only [hb1, Bool.false_eq_true, ite_false] at h
      by_cases hdvd : Nat.beq (Nat.mod m d) 0 = true
      · simp only [hdvd, ite_true] at h
        have hm0 : m % d = 0 := Nat.eq_of_beq_eq_true hdvd
        have hdm : d ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm0)
        have hq1 : 1 ≤ m / d := Nat.div_pos hdm (by omega)
        have hqLt : m / d < 2 ^ fuel := by
          have h2 : 2 * (m / d) ≤ m := by
            calc 2 * (m / d) ≤ d * (m / d) := Nat.mul_le_mul_right _ hd
              _ = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm0)
          have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
          omega
        obtain ⟨k, r, hrEq, hr1, hrNdvd⟩ := isPowOf_false hd fuel (m / d) hq1 hqLt h
        refine ⟨k + 1, r, ?_, hr1, hrNdvd⟩
        have hmul : m = d * (m / d) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm0)).symm
        rw [hmul, hrEq, pow_succ', mul_assoc]
      · refine ⟨0, m, by simp, by omega, ?_⟩
        intro hdvdM
        exact hdvd (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hdvdM))

private theorem isPrimePow_iff_isPowOf_minFac {n : Nat} (hn : 2 ≤ n) (hlt : n < 2 ^ 20) :
    IsPrimePow n ↔ isPowOf n.minFac 20 n = true := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hd2 : 2 ≤ n.minFac := hp.two_le
  constructor
  · intro hpp
    by_contra hne
    have hfalse : isPowOf n.minFac 20 n = false := Bool.eq_false_iff.mpr hne
    obtain ⟨k, r, hEq, hr1, hrNdvd⟩ := isPowOf_false hd2 20 n (by omega) hlt hfalse
    obtain ⟨p, j, hpPrime, hjPos, hpn⟩ := hpp
    have hpN : Nat.Prime p := Nat.prime_iff.mpr hpPrime
    have hdDvd : n.minFac ∣ p ^ j := hpn ▸ Nat.minFac_dvd n
    have hEqP : n.minFac = p := (Nat.prime_dvd_prime_iff_eq hp hpN).mp (hp.dvd_of_dvd_pow hdDvd)
    have hrDvd : r ∣ p ^ j := by rw [hpn, hEq]; exact dvd_mul_left r _
    have hrMinP : r.minFac.Prime := Nat.minFac_prime (by omega)
    have hrMinEq : r.minFac = p :=
      (Nat.prime_dvd_prime_iff_eq hrMinP hpN).mp (hrMinP.dvd_of_dvd_pow ((Nat.minFac_dvd r).trans hrDvd))
    exact hrNdvd (by rw [hEqP, ← hrMinEq]; exact Nat.minFac_dvd r)
  · intro htrue
    obtain ⟨k, hk⟩ := isPowOf_true hd2 20 n htrue
    have hkPos : 0 < k := by
      cases k with
      | zero => simp at hk; omega
      | succ _ => exact Nat.succ_pos _
    exact ⟨n.minFac, k, hp.prime, hkPos, hk.symm⟩

/-! ### 3. Pure-`Nat` Cache Lookup & Main Reflected Sieve Checker -/

def lookupLog : Nat → List (Nat × Nat) → Option Nat
  | _, [] => none
  | d, (p, lg) :: rest => if Nat.beq d p then some lg else lookupLog d rest

private def SmallLogsValid (cache : List (Nat × Nat)) : Prop :=
  ∀ p lg, (p, lg) ∈ cache →
    2 ≤ p ∧ |((lg : ℝ) / Q96R) - Real.log p| ≤ ((64 * p : Nat) : ℝ) / Q96R

private theorem lookupLog_sound {d lg : Nat} {cache : List (Nat × Nat)}
    (hV : SmallLogsValid cache) (h : lookupLog d cache = some lg) :
    2 ≤ d ∧ |((lg : ℝ) / Q96R) - Real.log d| ≤ ((64 * d : Nat) : ℝ) / Q96R := by
  induction cache with
  | nil => cases h
  | cons hd tl ih =>
    unfold lookupLog at h
    by_cases heq : Nat.beq d hd.1 = true
    · simp only [heq, ite_true, Option.some.injEq] at h
      have hdEq : d = hd.1 := Nat.eq_of_beq_eq_true heq
      subst hdEq; subst h
      exact hV hd.1 hd.2 (.head _)
    · simp only [heq, Bool.false_eq_true, ite_false] at h
      exact ih (fun p l hm => hV p l (.tail _ hm)) h

/-- Check `n - 47/50 √n ≤ prevPsi` (for `n ≥ lo + 1`) and `psi ≤ n + 47/50 √n` (for `n ≥ lo`) in pure `Nat`. -/
@[inline] def checkNatStep (lo n prevPsi prevErr psi err : Nat) : Bool :=
  if Nat.blt n lo then true
  else
    let s48 := Nat.sqrt (Nat.shiftLeft n 96)
    let rhs := Nat.add (Nat.mul 50 (Nat.shiftLeft n 96)) (Nat.mul 47 (Nat.shiftLeft s48 48))
    let okUp := Nat.ble (Nat.mul 50 (Nat.add psi err)) rhs
    let okLo :=
      if Nat.beq n lo then true
      else Nat.ble (Nat.add (Nat.mul 50 (Nat.shiftLeft n 96)) (Nat.mul 50 prevErr))
                   (Nat.add (Nat.mul 50 prevPsi) (Nat.mul 47 (Nat.shiftLeft s48 48)))
    okUp && okLo

def checkPsiLoop (lo hi : Nat) :
    Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, _, _, _, _ => true
  | rem + 1, n, prevLg, psi, err, cache =>
    let lg := nextLog96 n prevLg
    let d := fastMinFac n
    if Nat.beq d n then
      let psi' := Nat.add psi lg
      let err' := Nat.add err (Nat.mul 64 n)
      if !checkNatStep lo n psi err psi' err' then false
      else
        let cache' := if Nat.ble (Nat.mul n n) hi then (n, lg) :: cache else cache
        checkPsiLoop lo hi rem (Nat.add n 1) lg psi' err' cache'
    else if isPowOf d 20 n then
      match lookupLog d cache with
      | none => false
      | some lgD =>
        let psi' := Nat.add psi lgD
        let err' := Nat.add err (Nat.mul 64 d)
        if !checkNatStep lo n psi err psi' err' then false
        else checkPsiLoop lo hi rem (Nat.add n 1) lg psi' err' cache
    else
      if !checkNatStep lo n psi err psi err then false
      else checkPsiLoop lo hi rem (Nat.add n 1) lg psi err cache

/-- Top-level single-`decide +kernel` checker for `Buthe.PsiBoundOn lo hi` (`1 ≤ lo < hi < 2^20`). -/
def checkPsiRange (lo hi : Nat) : Bool :=
  if !(Nat.ble 1 lo && Nat.blt lo hi && Nat.blt hi (Nat.shiftLeft 1 20)) then false
  else checkPsiLoop lo hi (Nat.sub hi 1) 2 0 0 0 []

/-! ### 4. Complete Unconditional Soundness Proof (`checkPsiRange_sound`) -/

private theorem psi_succ_nat (n : Nat) :
    Chebyshev.psi ((n + 1 : Nat) : ℝ) = Chebyshev.psi (n : ℝ) + Λ (n + 1) := by
  simp only [Chebyshev.psi, Nat.floor_natCast, Finset.sum_Ioc_succ_top (Nat.zero_le n)]

private theorem sqrt_shift96_le (n : Nat) :
    ((Nat.sqrt (Nat.shiftLeft n 96) : Nat) : ℝ) / Q48R ≤ Real.sqrt (n : ℝ) := by
  have hnat : Nat.sqrt (Nat.shiftLeft n 96) * Nat.sqrt (Nat.shiftLeft n 96) ≤ Nat.shiftLeft n 96 :=
    Nat.sqrt_le _
  have hR : ((Nat.sqrt (Nat.shiftLeft n 96) : Nat) : ℝ) ^ 2 ≤ (n : ℝ) * Q48R ^ 2 := by
    have h96 : ((2 ^ 96 : Nat) : ℝ) = Q48R ^ 2 := by unfold Q48R Q48; norm_num
    calc ((Nat.sqrt (Nat.shiftLeft n 96) : Nat) : ℝ) ^ 2
        = ((Nat.sqrt (Nat.shiftLeft n 96) * Nat.sqrt (Nat.shiftLeft n 96) : Nat) : ℝ) := by push_cast; ring
      _ ≤ ((Nat.shiftLeft n 96 : Nat) : ℝ) := by exact_mod_cast hnat
      _ = (n : ℝ) * Q48R ^ 2 := by rw [nat_shiftLeft_mul, Nat.cast_mul, h96]
  have hdiv : (((Nat.sqrt (Nat.shiftLeft n 96) : Nat) : ℝ) / Q48R) ^ 2 ≤ (n : ℝ) := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos Q48R_pos)]; exact hR
  exact Real.le_sqrt_of_sq_le hdiv

private theorem checkNatStep_sound {lo n prevPsi prevErr psi err : Nat}
    (hnLo : lo ≤ n)
    (hPrev : |((prevPsi : ℝ) / Q96R) - Chebyshev.psi ((n - 1 : Nat) : ℝ)| ≤ (prevErr : ℝ) / Q96R)
    (hCur : |((psi : ℝ) / Q96R) - Chebyshev.psi (n : ℝ)| ≤ (err : ℝ) / Q96R)
    (hok : checkNatStep lo n prevPsi prevErr psi err = true) :
    Chebyshev.psi (n : ℝ) ≤ (n : ℝ) + (47 / 50 : ℝ) * Real.sqrt n ∧
    (lo < n → (n : ℝ) - (47 / 50 : ℝ) * Real.sqrt n ≤ Chebyshev.psi ((n - 1 : Nat) : ℝ)) := by
  unfold checkNatStep at hok
  have hblt : Nat.blt n lo = false := Bool.eq_false_iff.mpr fun hc => by have := Nat.blt_eq.mp hc; omega
  simp only [hblt, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hok
  set s48 := Nat.sqrt (Nat.shiftLeft n 96)
  have hsLe : (s48 : ℝ) / Q48R ≤ Real.sqrt n := sqrt_shift96_le n
  have hs48Eq : ((Nat.shiftLeft s48 48 : Nat) : ℝ) / Q96R = (s48 : ℝ) / Q48R := by
    have hq96 : Q96R = Q48R ^ 2 := by unfold Q96R Q48R Q48; norm_num
    rw [nat_shiftLeft_mul, Nat.cast_mul, show ((2 ^ 48 : Nat) : ℝ) = Q48R from rfl,
      hq96, sq, mul_div_mul_right _ _ Q48R_pos.ne']
  have hn96Eq : ((Nat.shiftLeft n 96 : Nat) : ℝ) / Q96R = (n : ℝ) := by
    rw [nat_shiftLeft_mul, Nat.cast_mul, show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl,
      mul_div_cancel_right₀ _ Q96R_pos.ne']
  constructor
  · have hnat : 50 * (psi + err) ≤ 50 * (Nat.shiftLeft n 96) + 47 * (Nat.shiftLeft s48 48) := by
      have := Nat.le_of_ble_eq_true hok.1
      simpa only [nat_mul_eq, nat_add_eq] using this
    have hR : (50 : ℝ) * (((psi : ℝ) + (err : ℝ)) / Q96R) ≤
        50 * (((Nat.shiftLeft n 96 : Nat) : ℝ) / Q96R) + 47 * (((Nat.shiftLeft s48 48 : Nat) : ℝ) / Q96R) := by
      have hcast : ((50 * (psi + err) : Nat) : ℝ) ≤
          ((50 * Nat.shiftLeft n 96 + 47 * Nat.shiftLeft s48 48 : Nat) : ℝ) := by exact_mod_cast hnat
      have hdiv := div_le_div_of_nonneg_right hcast Q96R_pos.le
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc] at hdiv ⊢
      exact hdiv
    rw [hn96Eq, hs48Eq, add_div] at hR
    linarith [(abs_le.mp hCur).1, hsLe]
  · intro hnGt
    have hbeq : Nat.beq n lo = false := Bool.eq_false_iff.mpr fun hc => by have := Nat.eq_of_beq_eq_true hc; omega
    have hloB := hok.2
    simp only [hbeq, Bool.false_eq_true, ite_false] at hloB
    have hnat : 50 * Nat.shiftLeft n 96 + 50 * prevErr ≤
        50 * prevPsi + 47 * Nat.shiftLeft s48 48 := by
      have := Nat.le_of_ble_eq_true hloB
      simpa only [nat_mul_eq, nat_add_eq] using this
    have hR : 50 * (((Nat.shiftLeft n 96 : Nat) : ℝ) / Q96R) + 50 * ((prevErr : ℝ) / Q96R) ≤
        50 * ((prevPsi : ℝ) / Q96R) + 47 * (((Nat.shiftLeft s48 48 : Nat) : ℝ) / Q96R) := by
      have hcast : ((50 * Nat.shiftLeft n 96 + 50 * prevErr : Nat) : ℝ) ≤
          ((50 * prevPsi + 47 * Nat.shiftLeft s48 48 : Nat) : ℝ) := by exact_mod_cast hnat
      have hdiv := div_le_div_of_nonneg_right hcast Q96R_pos.le
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc] at hdiv ⊢
      exact hdiv
    rw [hn96Eq, hs48Eq] at hR
    linarith [(abs_le.mp hPrev).2, hsLe]

private theorem checkPsiLoop_sound {lo hi : Nat} (hhiLt : hi < 2 ^ 20) :
    ∀ (rem n prevLg psi err : Nat) (cache : List (Nat × Nat)),
      2 ≤ n → n + rem = hi + 1 →
      |((prevLg : ℝ) / Q96R) - Real.log ((n - 1 : Nat) : ℝ)| ≤ ((64 * (n - 1) : Nat) : ℝ) / Q96R →
      |((psi : ℝ) / Q96R) - Chebyshev.psi ((n - 1 : Nat) : ℝ)| ≤ (err : ℝ) / Q96R →
      SmallLogsValid cache →
      checkPsiLoop lo hi rem n prevLg psi err cache = true →
      (∀ k, n ≤ k → k ≤ hi → lo ≤ k →
        Chebyshev.psi (k : ℝ) ≤ (k : ℝ) + (47 / 50 : ℝ) * Real.sqrt k) ∧
      (∀ k, n ≤ k → k ≤ hi → lo < k →
        (k : ℝ) - (47 / 50 : ℝ) * Real.sqrt k ≤ Chebyshev.psi ((k - 1 : Nat) : ℝ))
  | 0, n, _, _, _, _, _, hEq, _, _, _, _ => ⟨fun k hk1 hk2 _ => by omega, fun k hk1 hk2 _ => by omega⟩
  | rem + 1, n, prevLg, psi, err, cache, hn2, hEq, hPrevLg, hPrevPsi, hCache, hok => by
    unfold checkPsiLoop at hok
    set lg := nextLog96 n prevLg
    have hlgSpec : |((lg : ℝ) / Q96R) - Real.log n| ≤ ((64 * n : Nat) : ℝ) / Q96R :=
      nextLog96_spec hn2 hPrevLg
    have hnLeHi : n ≤ hi := by omega
    have hnLt20 : n < 2 ^ 20 := lt_of_le_of_lt hnLeHi hhiLt
    have hpsiStep : Chebyshev.psi (n : ℝ) = Chebyshev.psi ((n - 1 : Nat) : ℝ) + Λ n := by
      have h1 := psi_succ_nat (n - 1)
      have hsub : n - 1 + 1 = n := by omega
      rwa [hsub] at h1
    have hfinish : ∀ (psi' err' : Nat) (cache' : List (Nat × Nat)),
        |((psi' : ℝ) / Q96R) - Chebyshev.psi (n : ℝ)| ≤ (err' : ℝ) / Q96R →
        SmallLogsValid cache' →
        checkNatStep lo n psi err psi' err' = true →
        checkPsiLoop lo hi rem (Nat.add n 1) lg psi' err' cache' = true →
        (∀ k, n ≤ k → k ≤ hi → lo ≤ k →
          Chebyshev.psi (k : ℝ) ≤ (k : ℝ) + (47 / 50 : ℝ) * Real.sqrt k) ∧
        (∀ k, n ≤ k → k ≤ hi → lo < k →
          (k : ℝ) - (47 / 50 : ℝ) * Real.sqrt k ≤ Chebyshev.psi ((k - 1 : Nat) : ℝ)) := by
      intro psi' err' cache' hCurPsi hCache' hStep hRec
      have hNext := checkPsiLoop_sound hhiLt rem (n + 1) lg psi' err' cache'
        (by omega) (by omega)
        (by simpa [Nat.add_sub_cancel] using hlgSpec)
        (by simpa [Nat.add_sub_cancel] using hCurPsi) hCache'
        (by simpa only [nat_add_eq] using hRec)
      constructor
      · intro k hk1 hk2 hkLo
        by_cases hkn : k = n
        · subst hkn; exact (checkNatStep_sound hkLo hPrevPsi hCurPsi hStep).1
        · exact hNext.1 k (by omega) hk2 hkLo
      · intro k hk1 hk2 hkGt
        by_cases hkn : k = n
        · subst hkn; exact (checkNatStep_sound (by omega) hPrevPsi hCurPsi hStep).2 hkGt
        · exact hNext.2 k (by omega) hk2 hkGt
    have hminEqFast : fastMinFac n = n.minFac := fastMinFac_eq_minFac hn2
    rw [hminEqFast] at hok
    by_cases hdEq : Nat.beq n.minFac n = true
    · simp only [hdEq, ite_true] at hok
      have hminEq : n.minFac = n := Nat.eq_of_beq_eq_true hdEq
      have hPrime : n.Prime := by rw [← hminEq]; exact Nat.minFac_prime (by omega)
      have hLam : Λ n = Real.log n := vonMangoldt_apply_prime hPrime
      have hCurPsi : |((Nat.add psi lg : Nat) : ℝ) / Q96R - Chebyshev.psi (n : ℝ)| ≤
          ((Nat.add err (Nat.mul 64 n) : Nat) : ℝ) / Q96R := by
        rw [hpsiStep, hLam, nat_add_eq, nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_add, add_div, add_div]
        have hsp : (psi : ℝ) / Q96R + (lg : ℝ) / Q96R - (Chebyshev.psi ((n - 1 : Nat) : ℝ) + Real.log n) =
            ((psi : ℝ) / Q96R - Chebyshev.psi ((n - 1 : Nat) : ℝ)) + ((lg : ℝ) / Q96R - Real.log n) := by ring
        rw [hsp]; exact (abs_add_le _ _).trans (add_le_add hPrevPsi (by simpa [Nat.cast_mul] using hlgSpec))
      have hStep : checkNatStep lo n psi err (Nat.add psi lg) (Nat.add err (Nat.mul 64 n)) = true := by
        cases hc : checkNatStep lo n psi err (Nat.add psi lg) (Nat.add err (Nat.mul 64 n))
        · rw [hc] at hok; cases hok
        · rfl
      simp only [hStep, Bool.not_true, Bool.false_eq_true, ite_false] at hok
      have hCache' : SmallLogsValid (if Nat.ble (Nat.mul n n) hi then (n, lg) :: cache else cache) := by
        split_ifs
        · intro p l hm
          rcases List.mem_cons.mp hm with hhead | htail
          · cases hhead; exact ⟨hn2, hlgSpec⟩
          · exact hCache p l htail
        · exact hCache
      exact hfinish _ _ _ hCurPsi hCache' hStep hok
    · simp only [hdEq, Bool.false_eq_true, ite_false] at hok
      by_cases hpow : isPowOf n.minFac 20 n = true
      · simp only [hpow, ite_true] at hok
        cases hlu : lookupLog n.minFac cache with
        | none => simp [hlu] at hok
        | some lgD =>
          simp only [hlu] at hok
          have ⟨_, hlgDSpec⟩ := lookupLog_sound hCache hlu
          have hpp : IsPrimePow n := (isPrimePow_iff_isPowOf_minFac hn2 hnLt20).mpr hpow
          have hLam : Λ n = Real.log n.minFac := by rw [vonMangoldt_apply, if_pos hpp]
          have hCurPsi : |((Nat.add psi lgD : Nat) : ℝ) / Q96R - Chebyshev.psi (n : ℝ)| ≤
              ((Nat.add err (Nat.mul 64 n.minFac) : Nat) : ℝ) / Q96R := by
            rw [hpsiStep, hLam, nat_add_eq, nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_add, add_div, add_div]
            have hsp : (psi : ℝ) / Q96R + (lgD : ℝ) / Q96R - (Chebyshev.psi ((n - 1 : Nat) : ℝ) + Real.log n.minFac) =
                ((psi : ℝ) / Q96R - Chebyshev.psi ((n - 1 : Nat) : ℝ)) + ((lgD : ℝ) / Q96R - Real.log n.minFac) := by ring
            rw [hsp]; exact (abs_add_le _ _).trans (add_le_add hPrevPsi (by simpa [Nat.cast_mul] using hlgDSpec))
          have hStep : checkNatStep lo n psi err (Nat.add psi lgD) (Nat.add err (Nat.mul 64 n.minFac)) = true := by
            cases hc : checkNatStep lo n psi err (Nat.add psi lgD) (Nat.add err (Nat.mul 64 n.minFac))
            · rw [hc] at hok; cases hok
            · rfl
          simp only [hStep, Bool.not_true, Bool.false_eq_true, ite_false] at hok
          exact hfinish _ _ cache hCurPsi hCache hStep hok
      · simp only [hpow, Bool.false_eq_true, ite_false] at hok
        have hnpp : ¬ IsPrimePow n := fun hpp => hpow ((isPrimePow_iff_isPowOf_minFac hn2 hnLt20).mp hpp)
        have hLam : Λ n = 0 := vonMangoldt_eq_zero_iff.mpr hnpp
        have hCurPsi : |((psi : ℝ) / Q96R) - Chebyshev.psi (n : ℝ)| ≤ (err : ℝ) / Q96R := by
          rw [hpsiStep, hLam, add_zero]; exact hPrevPsi
        have hStep : checkNatStep lo n psi err psi err = true := by
          cases hc : checkNatStep lo n psi err psi err
          · simp [hc] at hok
          · rfl
        simp only [hStep, Bool.not_true, Bool.false_eq_true, ite_false] at hok
        exact hfinish psi err cache hCurPsi hCache hStep hok

/-- Main soundness theorem: a single `decide +kernel` check `checkPsiRange lo hi = true`
    unconditionally proves `Buthe.PsiBoundOn lo hi` for ALL real `x ∈ (lo, hi]`. -/
theorem checkPsiRange_sound {lo hi : Nat} (hok : checkPsiRange lo hi = true) :
    Buthe.PsiBoundOn lo hi := by
  unfold checkPsiRange at hok
  split at hok
  · cases hok
  · rename_i hcond
    have hT : (Nat.ble 1 lo && Nat.blt lo hi && Nat.blt hi (Nat.shiftLeft 1 20)) = true := by
      cases hb : (Nat.ble 1 lo && Nat.blt lo hi && Nat.blt hi (Nat.shiftLeft 1 20))
      · exfalso; exact hcond (by rw [hb]; rfl)
      · rfl
    simp only [Bool.and_eq_true] at hT
    have hlo1 : 1 ≤ lo := Nat.le_of_ble_eq_true hT.1.1
    have hord : lo < hi := Nat.blt_eq.mp hT.1.2
    have hhi20 : hi < 2 ^ 20 := by
      have := Nat.blt_eq.mp hT.2
      rwa [show Nat.shiftLeft 1 20 = 2 ^ 20 by decide] at this
    have hLoop := checkPsiLoop_sound hhi20 (hi - 1) 2 0 0 0 [] (by omega) (by omega)
      (by simp [Q96R]; positivity) (by simp [Chebyshev.psi_one]) (fun _ _ hm => by cases hm)
      (by simpa only [nat_sub_eq] using hok)
    refine psiBoundOn_of_nat_bounds hlo1 hord ?_ ?_
    · intro n hn1 hn2
      by_cases h1 : n = 1
      · subst h1; simp [Chebyshev.psi_one]; positivity
      · exact hLoop.1 n (by omega) hn2 hn1
    · intro n hn1 hn2
      have h := hLoop.2 (n + 1) (by omega) (by omega) (by omega)
      simpa only [Nat.add_sub_cancel] using h

/-! ### 5. First Concrete Unconditional `Buthe.PsiBoundOn` Theorems (Zero `sorry`!) -/

theorem psiBoundOn_11_10000 : Buthe.PsiBoundOn 11 10000 :=
  checkPsiRange_sound (by decide +kernel)

theorem psiBoundOn_11_2000 : Buthe.PsiBoundOn 11 2000 :=
  fun x h1 h2 => psiBoundOn_11_10000 x h1 (h2.trans (by norm_num))

#print axioms psiBoundOn_11_10000
#print axioms psiBoundOn_11_2000

end Buthe.Opt.Stage3PsiBase
