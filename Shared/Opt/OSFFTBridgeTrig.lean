import Opt.OSFFTKernel
import Opt.FastRS

/-! # Pure-`Nat` OS-FFT Kernel Bridge — Base Primitives, Trig/Log, and 1-Mul Kronecker Proofs

Establishes unconditional Mathlib soundness (ZERO `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`)
for the low-level pure-`Nat` building blocks of `Opt/OSFFTKernel.lean`:
1. Unboxed biased `N48` / `CN48` arithmetic (`n48Add`, `n48Sub`, `n48Neg`, `n48Mul`, `CN48.mul`, `scaleCN48`).
2. Machine-checked `Q96` constants and 64-entry `cosSinTable64` against `Opt.F128` enclosures.
3. Pure-`ℕ` 1-mul `264`-bit complex Kronecker polynomial product (`packBottomUpAux`, `Nat.mul pkA pConv`,
   `wConv = onesK * pConv`, `decodeSlotCN48`), and `IdxTree` chunk extraction (`buildSampleIdxTree`).
4. Pure-`Nat` `cosSinPos48` / `cosSinNeg48`, `log1pInv96`, `log1pSigned96`, `arctan96Once`, and `correctionN48`.
-/

namespace Buthe.StageTwo.Opt.OSBridge

open Complex Finset Native Enclosure Zeta.RiemannSiegel
open Buthe.StageTwo.Opt
open Buthe.StageTwo.Opt.OSKernel

set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 0

/-! ### 1. Real Scaling Constants & Pure-`Nat` Biased `N48` / `CN48` Arithmetic -/

noncomputable abbrev Q48R : ℝ := (Q48 : ℝ)
noncomputable abbrev Q96R : ℝ := ((2 ^ 96 : Nat) : ℝ)
noncomputable abbrev Q30R : ℝ := ((2 ^ 30 : Nat) : ℝ)
noncomputable abbrev Q60R : ℝ := ((2 ^ 60 : Nat) : ℝ)
noncomputable abbrev B48R : ℝ := (B48 : ℝ)

theorem Q48R_pos : (0 : ℝ) < Q48R := by unfold Q48R Q48; positivity
theorem Q96R_pos : (0 : ℝ) < Q96R := by unfold Q96R; positivity
theorem Q30R_pos : (0 : ℝ) < Q30R := by unfold Q30R; positivity

noncomputable def n48Val (x : Nat) : ℝ := ((x : ℝ) - B48R) / Q48R
noncomputable def cn48Val (z : CN48) : ℂ := ⟨n48Val z.re, n48Val z.im⟩

@[simp] theorem cn48Val_re (z : CN48) : (cn48Val z).re = n48Val z.re := rfl
@[simp] theorem cn48Val_im (z : CN48) : (cn48Val z).im = n48Val z.im := rfl

theorem n48Val_B48 : n48Val B48 = 0 := by simp [n48Val, B48R]
theorem n48Val_B48_ONE : n48Val B48_ONE = 1 := by unfold n48Val B48_ONE B48R B48 Q48R Q48; norm_num
theorem cn48Val_zero : cn48Val CN48.zero = 0 := by apply Complex.ext <;> simp [CN48.zero, n48Val_B48]
theorem cn48Val_one : cn48Val CN48.one = 1 := by apply Complex.ext <;> simp [CN48.one, n48Val_B48_ONE, n48Val_B48]

theorem n48Add_val {x y : Nat} (h : B48 ≤ x + y) :
    n48Val (n48Add x y) = n48Val x + n48Val y := by
  unfold n48Val n48Add B48R Q48R
  rw [show Nat.sub (Nat.add x y) B48 = x + y - B48 from rfl, Nat.cast_sub h, Nat.cast_add]; ring

theorem n48Sub_val {x y : Nat} (h : y ≤ x + B48) :
    n48Val (n48Sub x y) = n48Val x - n48Val y := by
  unfold n48Val n48Sub B48R Q48R
  rw [show Nat.sub (Nat.add x B48) y = x + B48 - y from rfl, Nat.cast_sub h, Nat.cast_add]; ring

theorem n48Neg_val {x : Nat} (h : x ≤ B48_2) :
    n48Val (n48Neg x) = -n48Val x := by
  unfold n48Val n48Neg B48R Q48R
  rw [show Nat.sub B48_2 x = B48_2 - x from rfl, Nat.cast_sub h]
  have h2 : (B48_2 : ℝ) = 2 * (B48 : ℝ) := by unfold B48_2 B48; norm_num
  rw [h2]; ring

theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl

theorem nat_shiftRight_div (a s : Nat) : Nat.shiftRight a s = a / 2 ^ s :=
  Nat.shiftRight_eq_div_pow a s

theorem nat_shiftLeft_mul (a s : Nat) : Nat.shiftLeft a s = a * 2 ^ s :=
  Nat.shiftLeft_eq a s

theorem nat_div_real_bounds (a d : Nat) (hd : 0 < d) :
    ((a / d : Nat) : ℝ) ≤ (a : ℝ) / (d : ℝ) ∧ (a : ℝ) / (d : ℝ) < ((a / d : Nat) : ℝ) + 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · rw [le_div_iff₀ hdR]; exact_mod_cast Nat.div_mul_le_self a d
  · rw [div_lt_iff₀ hdR]
    have hlt : a < (a / d + 1) * d := by have := Nat.lt_mul_div_succ a hd; rwa [mul_comm] at this
    have hltR : (a : ℝ) < ((a / d + 1 : Nat) : ℝ) * (d : ℝ) := by exact_mod_cast hlt
    simpa [Nat.cast_add, Nat.cast_one] using hltR

theorem nat_shiftRight_bounds (a s : Nat) :
    ((Nat.shiftRight a s : Nat) : ℝ) ≤ (a : ℝ) / ((2 ^ s : Nat) : ℝ) ∧
    (a : ℝ) / ((2 ^ s : Nat) : ℝ) < ((Nat.shiftRight a s : Nat) : ℝ) + 1 := by
  rw [show Nat.shiftRight a s = a / 2 ^ s by simpa using nat_shiftRight_div a s]
  exact nat_div_real_bounds a (2 ^ s) (by positivity)

theorem abs_nat_shiftRight_sub_le (a s : Nat) :
    |((Nat.shiftRight a s : Nat) : ℝ) - (a : ℝ) / ((2 ^ s : Nat) : ℝ)| ≤ 1 := by
  have ⟨h1, h2⟩ := nat_shiftRight_bounds a s
  rw [abs_le]; constructor <;> linarith

theorem n48Mul_approx {x y : Nat}
    (hNoUnder : (x + y) * 2 ^ 60 ≤ x * y + B48_SQ_PLUS_Q) :
    |n48Val (n48Mul x y) - n48Val x * n48Val y| ≤ 1 / Q48R := by
  have hQ48 : (2 ^ 48 : Nat) = Q48 := by unfold Q48; decide
  have hB48 : (2 ^ 60 : Nat) = B48 := by unfold B48; decide
  have hSQ : (B48_SQ_PLUS_Q : ℝ) = (B48 : ℝ) ^ 2 + (B48 : ℝ) * (Q48 : ℝ) := by
    unfold B48_SQ_PLUS_Q B48 Q48; norm_num
  set num : Nat := Nat.sub (Nat.add (Nat.mul x y) B48_SQ_PLUS_Q) (Nat.shiftLeft (Nat.add x y) 60)
  have hsh : Nat.shiftLeft (Nat.add x y) 60 = (x + y) * 2 ^ 60 := by
    simpa using nat_shiftLeft_mul (x + y) 60
  have hnumEq : (num : ℝ) = ((x : ℝ) - B48R) * ((y : ℝ) - B48R) + B48R * Q48R := by
    have hsub : (num : ℝ) = ((x * y + B48_SQ_PLUS_Q : Nat) : ℝ) - (((x + y) * 2 ^ 60 : Nat) : ℝ) := by
      simp only [num, hsh]; exact Nat.cast_sub hNoUnder
    rw [hsub]; push_cast; ring
  have hbound := abs_nat_shiftRight_sub_le num 48
  rw [hQ48] at hbound
  have hval : n48Val (n48Mul x y) - n48Val x * n48Val y =
      (((Nat.shiftRight num 48 : Nat) : ℝ) - (num : ℝ) / Q48R) / Q48R := by
    unfold n48Val n48Mul
    change (((Nat.shiftRight num 48 : Nat) : ℝ) - B48R) / Q48R -
      (((x : ℝ) - B48R) / Q48R) * (((y : ℝ) - B48R) / Q48R) =
      (((Nat.shiftRight num 48 : Nat) : ℝ) - (num : ℝ) / Q48R) / Q48R
    rw [hnumEq]; field_simp [Q48R_pos.ne']; ring
  rw [hval, abs_div, abs_of_pos Q48R_pos]
  exact div_le_div_of_nonneg_right hbound Q48R_pos.le

theorem n48Mul_noUnder_of_abs {x y : Nat}
    (hprod : |n48Val x| * |n48Val y| ≤ 2048) :
    (x + y) * 2 ^ 60 ≤ x * y + B48_SQ_PLUS_Q := by
  have hB48 : (2 ^ 60 : Nat) = B48 := by unfold B48; decide
  have hSQ : (B48_SQ_PLUS_Q : ℝ) = (B48 : ℝ) ^ 2 + (B48 : ℝ) * (Q48 : ℝ) := by
    unfold B48_SQ_PLUS_Q B48 Q48; norm_num
  have hreal : (((x + y) * 2 ^ 60 : Nat) : ℝ) ≤ ((x * y + B48_SQ_PLUS_Q : Nat) : ℝ) := by
    have h1 : |((x : ℝ) - B48R) * ((y : ℝ) - B48R)| ≤ 2048 * Q48R ^ 2 := by
      have hmul : |n48Val x * n48Val y| ≤ 2048 := by rwa [abs_mul]
      unfold n48Val at hmul
      rw [← mul_div_mul_comm, abs_div, abs_of_pos (mul_pos Q48R_pos Q48R_pos),
        div_le_iff₀ (mul_pos Q48R_pos Q48R_pos)] at hmul
      simpa [sq] using hmul
    have h2 : (2048 : ℝ) * Q48R ^ 2 ≤ B48R * Q48R := by unfold B48R B48 Q48R Q48; norm_num
    have h3 : -(((x : ℝ) - B48R) * ((y : ℝ) - B48R)) ≤ B48R * Q48R := (neg_le_abs _).trans (h1.trans h2)
    push_cast; unfold B48R Q48R at h3; norm_num at h3 ⊢; linarith
  exact_mod_cast hreal

theorem n48Val_in_B48_of_abs {x : Nat} (hx : |n48Val x| ≤ 2048) :
    B48 - 2 ^ 59 ≤ x ∧ x ≤ B48 + 2 ^ 59 := by
  have h1 : |((x : ℝ) - B48R)| ≤ 2048 * Q48R := by
    unfold n48Val at hx; rwa [abs_div, abs_of_pos Q48R_pos, div_le_iff₀ Q48R_pos] at hx
  have h2 : (2048 : ℝ) * Q48R = 576460752303423488 := by unfold Q48R Q48; norm_num
  have hB : B48R = 1152921504606846976 := by unfold B48R B48; norm_num
  rw [h2, hB, abs_le] at h1
  constructor
  · have hlo : ((576460752303423488 : Nat) : ℝ) ≤ (x : ℝ) := by push_cast; linarith
    have hnat : 576460752303423488 ≤ x := by exact_mod_cast hlo
    exact le_trans (by decide) hnat
  · have hhi : (x : ℝ) ≤ ((1729382256910270464 : Nat) : ℝ) := by push_cast; linarith
    have hnat : x ≤ 1729382256910270464 := by exact_mod_cast hhi
    exact le_trans hnat (by decide)

theorem CN48_mul_approx {a b : CN48}
    (ha : |n48Val a.re| ≤ 20 ∧ |n48Val a.im| ≤ 20)
    (hb : |n48Val b.re| ≤ 20 ∧ |n48Val b.im| ≤ 20) :
    |n48Val (a.mul b).re - (cn48Val a * cn48Val b).re| ≤ 2 / Q48R ∧
    |n48Val (a.mul b).im - (cn48Val a * cn48Val b).im| ≤ 3 / Q48R := by
  have hB : B48 = 1152921504606846976 := rfl
  have h59 : (2 ^ 59 : Nat) = 576460752303423488 := rfl
  have haR := n48Val_in_B48_of_abs (x := a.re) (by linarith [ha.1])
  have haI := n48Val_in_B48_of_abs (x := a.im) (by linarith [ha.2])
  have hbR := n48Val_in_B48_of_abs (x := b.re) (by linarith [hb.1])
  have hbI := n48Val_in_B48_of_abs (x := b.im) (by linarith [hb.2])
  have hp1 := n48Mul_approx (n48Mul_noUnder_of_abs (x := a.re) (y := b.re)
    ((mul_le_mul ha.1 hb.1 (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have hp2 := n48Mul_approx (n48Mul_noUnder_of_abs (x := a.im) (y := b.im)
    ((mul_le_mul ha.2 hb.2 (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have hsumA : n48Val (n48Add a.re a.im) = n48Val a.re + n48Val a.im := n48Add_val (by omega)
  have hsumB : n48Val (n48Add b.re b.im) = n48Val b.re + n48Val b.im := n48Add_val (by omega)
  have habsA : |n48Val (n48Add a.re a.im)| ≤ 40 := by rw [hsumA]; exact (abs_add_le _ _).trans (by linarith)
  have habsB : |n48Val (n48Add b.re b.im)| ≤ 40 := by rw [hsumB]; exact (abs_add_le _ _).trans (by linarith)
  have hp3 := n48Mul_approx (n48Mul_noUnder_of_abs (x := n48Add a.re a.im) (y := n48Add b.re b.im)
    ((mul_le_mul habsA habsB (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have hq1 : (1 : ℝ) / Q48R ≤ 1 := by unfold Q48R Q48; norm_num
  have h1abs : |n48Val (n48Mul a.re b.re)| ≤ 500 := by
    have : |n48Val a.re * n48Val b.re| ≤ 400 := by
      rw [abs_mul]; exact (mul_le_mul ha.1 hb.1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith [abs_sub_abs_le_abs_sub (n48Val (n48Mul a.re b.re)) (n48Val a.re * n48Val b.re)]
  have h2abs : |n48Val (n48Mul a.im b.im)| ≤ 500 := by
    have : |n48Val a.im * n48Val b.im| ≤ 400 := by
      rw [abs_mul]; exact (mul_le_mul ha.2 hb.2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith [abs_sub_abs_le_abs_sub (n48Val (n48Mul a.im b.im)) (n48Val a.im * n48Val b.im)]
  have h3abs : |n48Val (n48Mul (n48Add a.re a.im) (n48Add b.re b.im))| ≤ 1700 := by
    have : |n48Val (n48Add a.re a.im) * n48Val (n48Add b.re b.im)| ≤ 1600 := by
      rw [abs_mul]; exact (mul_le_mul habsA habsB (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith [abs_sub_abs_le_abs_sub (n48Val (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)))
      (n48Val (n48Add a.re a.im) * n48Val (n48Add b.re b.im))]
  have hp1R := n48Val_in_B48_of_abs (x := n48Mul a.re b.re) (by linarith)
  have hp2R := n48Val_in_B48_of_abs (x := n48Mul a.im b.im) (by linarith)
  have hp3R := n48Val_in_B48_of_abs (x := n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) (by linarith)
  have h31 : n48Val (n48Sub (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) (n48Mul a.re b.re)) =
      n48Val (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) - n48Val (n48Mul a.re b.re) :=
    n48Sub_val (by omega)
  have h31R : n48Mul a.im b.im ≤ n48Sub (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) (n48Mul a.re b.re) + B48 := by
    have hsubAbs : |n48Val (n48Sub (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) (n48Mul a.re b.re))| ≤ 2200 := by
      rw [h31]; exact (abs_sub _ _).trans (by linarith)
    have hbd : -(2200 * Q48R) ≤ ((n48Sub (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) (n48Mul a.re b.re) : ℝ) - B48R) := by
      unfold n48Val at hsubAbs; rw [abs_div, abs_of_pos Q48R_pos, div_le_iff₀ Q48R_pos, abs_le] at hsubAbs; exact hsubAbs.1
    have hBval : B48R = 1152921504606846976 := by unfold B48R B48; norm_num
    have hQval : Q48R = 281474976710656 := by unfold Q48R Q48; norm_num
    rw [hBval, hQval] at hbd
    have hlo : (533676555843403776 : ℝ) ≤ (n48Sub (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) (n48Mul a.re b.re) : ℝ) := by linarith
    have hloN : 533676555843403776 ≤ n48Sub (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) (n48Mul a.re b.re) := by exact_mod_cast hlo
    have h2hi : (n48Mul a.im b.im : ℝ) - B48R ≤ 500 * Q48R := by
      have := h2abs; unfold n48Val at this; rw [abs_div, abs_of_pos Q48R_pos, div_le_iff₀ Q48R_pos, abs_le] at this; exact this.2
    rw [hBval, hQval] at h2hi
    have h2hiN : n48Mul a.im b.im ≤ 1293658992962174976 := by
      have : (n48Mul a.im b.im : ℝ) ≤ ((1293658992962174976 : Nat) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  constructor
  · simp only [CN48.mul, Complex.mul_re, cn48Val_re, cn48Val_im]
    rw [n48Sub_val (by omega)]
    have hring : n48Val (n48Mul a.re b.re) - n48Val (n48Mul a.im b.im) -
        (n48Val a.re * n48Val b.re - n48Val a.im * n48Val b.im) =
        (n48Val (n48Mul a.re b.re) - n48Val a.re * n48Val b.re) -
        (n48Val (n48Mul a.im b.im) - n48Val a.im * n48Val b.im) := by ring
    rw [hring]
    calc _ ≤ |n48Val (n48Mul a.re b.re) - n48Val a.re * n48Val b.re| +
              |n48Val (n48Mul a.im b.im) - n48Val a.im * n48Val b.im| := abs_sub _ _
      _ ≤ 1 / Q48R + 1 / Q48R := add_le_add hp1 hp2
      _ = 2 / Q48R := by ring
  · simp only [CN48.mul, Complex.mul_im, cn48Val_re, cn48Val_im]
    rw [n48Sub_val h31R, h31]
    rw [hsumA, hsumB] at hp3
    have hring : n48Val (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) -
        n48Val (n48Mul a.re b.re) - n48Val (n48Mul a.im b.im) -
        (n48Val a.re * n48Val b.im + n48Val a.im * n48Val b.re) =
        (n48Val (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) -
          (n48Val a.re + n48Val a.im) * (n48Val b.re + n48Val b.im)) -
        (n48Val (n48Mul a.re b.re) - n48Val a.re * n48Val b.re) -
        (n48Val (n48Mul a.im b.im) - n48Val a.im * n48Val b.im) := by ring
    rw [hring]
    have htri1 := abs_sub
      ((n48Val (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) -
          (n48Val a.re + n48Val a.im) * (n48Val b.re + n48Val b.im)) -
        (n48Val (n48Mul a.re b.re) - n48Val a.re * n48Val b.re))
      (n48Val (n48Mul a.im b.im) - n48Val a.im * n48Val b.im)
    have htri2 := abs_sub
      (n48Val (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) -
        (n48Val a.re + n48Val a.im) * (n48Val b.re + n48Val b.im))
      (n48Val (n48Mul a.re b.re) - n48Val a.re * n48Val b.re)
    linarith

theorem CN48_mul_approx_wide {a b : CN48}
    (ha : |n48Val a.re| ≤ 600 ∧ |n48Val a.im| ≤ 600)
    (hb : |n48Val b.re| ≤ 1.05 ∧ |n48Val b.im| ≤ 1.05 ∧ |n48Val b.re + n48Val b.im| ≤ 1.5) :
    |n48Val (a.mul b).re - (cn48Val a * cn48Val b).re| ≤ 2 / Q48R ∧
    |n48Val (a.mul b).im - (cn48Val a * cn48Val b).im| ≤ 3 / Q48R := by
  have hB : B48 = 1152921504606846976 := rfl
  have h59 : (2 ^ 59 : Nat) = 576460752303423488 := rfl
  have haR := n48Val_in_B48_of_abs (x := a.re) (by linarith [ha.1])
  have haI := n48Val_in_B48_of_abs (x := a.im) (by linarith [ha.2])
  have hbR := n48Val_in_B48_of_abs (x := b.re) (by linarith [hb.1])
  have hbI := n48Val_in_B48_of_abs (x := b.im) (by linarith [hb.2.1])
  have hp1 := n48Mul_approx (n48Mul_noUnder_of_abs (x := a.re) (y := b.re)
    ((mul_le_mul ha.1 hb.1 (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have hp2 := n48Mul_approx (n48Mul_noUnder_of_abs (x := a.im) (y := b.im)
    ((mul_le_mul ha.2 hb.2.1 (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have hsumA : n48Val (n48Add a.re a.im) = n48Val a.re + n48Val a.im := n48Add_val (by omega)
  have hsumB : n48Val (n48Add b.re b.im) = n48Val b.re + n48Val b.im := n48Add_val (by omega)
  have habsA : |n48Val (n48Add a.re a.im)| ≤ 1200 := by rw [hsumA]; exact (abs_add_le _ _).trans (by linarith)
  have habsB : |n48Val (n48Add b.re b.im)| ≤ 1.5 := by rw [hsumB]; exact hb.2.2
  have hp3 := n48Mul_approx (n48Mul_noUnder_of_abs (x := n48Add a.re a.im) (y := n48Add b.re b.im)
    ((mul_le_mul habsA habsB (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have hq1 : (1 : ℝ) / Q48R ≤ 1 := by unfold Q48R Q48; norm_num
  have h1abs : |n48Val (n48Mul a.re b.re)| ≤ 631 := by
    have : |n48Val a.re * n48Val b.re| ≤ 630 := by
      rw [abs_mul]; exact (mul_le_mul ha.1 hb.1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith [abs_sub_abs_le_abs_sub (n48Val (n48Mul a.re b.re)) (n48Val a.re * n48Val b.re)]
  have h2abs : |n48Val (n48Mul a.im b.im)| ≤ 631 := by
    have : |n48Val a.im * n48Val b.im| ≤ 630 := by
      rw [abs_mul]; exact (mul_le_mul ha.2 hb.2.1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith [abs_sub_abs_le_abs_sub (n48Val (n48Mul a.im b.im)) (n48Val a.im * n48Val b.im)]
  have h3abs : |n48Val (n48Mul (n48Add a.re a.im) (n48Add b.re b.im))| ≤ 1801 := by
    have : |n48Val (n48Add a.re a.im) * n48Val (n48Add b.re b.im)| ≤ 1800 := by
      rw [abs_mul]; exact (mul_le_mul habsA habsB (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith [abs_sub_abs_le_abs_sub (n48Val (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)))
      (n48Val (n48Add a.re a.im) * n48Val (n48Add b.re b.im))]
  have hp1R := n48Val_in_B48_of_abs (x := n48Mul a.re b.re) (by linarith)
  have hp2R := n48Val_in_B48_of_abs (x := n48Mul a.im b.im) (by linarith)
  have hp3R := n48Val_in_B48_of_abs (x := n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) (by linarith)
  have h31 : n48Val (n48Sub (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) (n48Mul a.re b.re)) =
      n48Val (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) - n48Val (n48Mul a.re b.re) :=
    n48Sub_val (by omega)
  have h31R : n48Mul a.im b.im ≤ n48Sub (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) (n48Mul a.re b.re) + B48 := by
    have hsubAbs : |n48Val (n48Sub (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) (n48Mul a.re b.re))| ≤ 2432 := by
      rw [h31]; exact (abs_sub _ _).trans (by linarith)
    have hbd : -(2432 * Q48R) ≤ ((n48Sub (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) (n48Mul a.re b.re) : ℝ) - B48R) := by
      unfold n48Val at hsubAbs; rw [abs_div, abs_of_pos Q48R_pos, div_le_iff₀ Q48R_pos, abs_le] at hsubAbs; exact hsubAbs.1
    have hBval : B48R = 1152921504606846976 := by unfold B48R B48; norm_num
    have hQval : Q48R = 281474976710656 := by unfold Q48R Q48; norm_num
    rw [hBval, hQval] at hbd
    have hlo : (468374361246531584 : ℝ) ≤ (n48Sub (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) (n48Mul a.re b.re) : ℝ) := by linarith
    have hloN : 468374361246531584 ≤ n48Sub (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) (n48Mul a.re b.re) := by exact_mod_cast hlo
    have h2hi : (n48Mul a.im b.im : ℝ) - B48R ≤ 631 * Q48R := by
      have := h2abs; unfold n48Val at this; rw [abs_div, abs_of_pos Q48R_pos, div_le_iff₀ Q48R_pos, abs_le] at this; exact this.2
    rw [hBval, hQval] at h2hi
    have h2hiN : n48Mul a.im b.im ≤ 1330532214911270912 := by
      have : (n48Mul a.im b.im : ℝ) ≤ ((1330532214911270912 : Nat) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  constructor
  · simp only [CN48.mul, Complex.mul_re, cn48Val_re, cn48Val_im]
    rw [n48Sub_val (by omega)]
    have hring : n48Val (n48Mul a.re b.re) - n48Val (n48Mul a.im b.im) -
        (n48Val a.re * n48Val b.re - n48Val a.im * n48Val b.im) =
        (n48Val (n48Mul a.re b.re) - n48Val a.re * n48Val b.re) -
        (n48Val (n48Mul a.im b.im) - n48Val a.im * n48Val b.im) := by ring
    rw [hring]
    calc _ ≤ |n48Val (n48Mul a.re b.re) - n48Val a.re * n48Val b.re| +
              |n48Val (n48Mul a.im b.im) - n48Val a.im * n48Val b.im| := abs_sub _ _
      _ ≤ 1 / Q48R + 1 / Q48R := add_le_add hp1 hp2
      _ = 2 / Q48R := by ring
  · simp only [CN48.mul, Complex.mul_im, cn48Val_re, cn48Val_im]
    rw [n48Sub_val h31R, h31]
    rw [hsumA, hsumB] at hp3
    have hring : n48Val (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) -
        n48Val (n48Mul a.re b.re) - n48Val (n48Mul a.im b.im) -
        (n48Val a.re * n48Val b.im + n48Val a.im * n48Val b.re) =
        (n48Val (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) -
          (n48Val a.re + n48Val a.im) * (n48Val b.re + n48Val b.im)) -
        (n48Val (n48Mul a.re b.re) - n48Val a.re * n48Val b.re) -
        (n48Val (n48Mul a.im b.im) - n48Val a.im * n48Val b.im) := by ring
    rw [hring]
    have htri1 := abs_sub
      ((n48Val (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) -
          (n48Val a.re + n48Val a.im) * (n48Val b.re + n48Val b.im)) -
        (n48Val (n48Mul a.re b.re) - n48Val a.re * n48Val b.re))
      (n48Val (n48Mul a.im b.im) - n48Val a.im * n48Val b.im)
    have htri2 := abs_sub
      (n48Val (n48Mul (n48Add a.re a.im) (n48Add b.re b.im)) -
        (n48Val a.re + n48Val a.im) * (n48Val b.re + n48Val b.im))
      (n48Val (n48Mul a.re b.re) - n48Val a.re * n48Val b.re)
    linarith

theorem scaleCN48_approx {cs : CN48} {invSq48 : Nat}
    (hcs : |n48Val cs.re| ≤ 2 ∧ |n48Val cs.im| ≤ 2) (hs : invSq48 ≤ Q48) :
    |n48Val (scaleCN48 cs invSq48).re - n48Val cs.re * ((invSq48 : ℝ) / Q48R)| ≤ 1 / Q48R ∧
    |n48Val (scaleCN48 cs invSq48).im - n48Val cs.im * ((invSq48 : ℝ) / Q48R)| ≤ 1 / Q48R := by
  have hsVal : n48Val (Nat.add B48 invSq48) = (invSq48 : ℝ) / Q48R := by
    unfold n48Val B48R; change (((B48 + invSq48 : Nat) : ℝ) - (B48 : ℝ)) / Q48R = _; push_cast; ring
  have hsAbs : |n48Val (Nat.add B48 invSq48)| ≤ 1 := by
    rw [hsVal, abs_of_nonneg (by positivity)]
    exact (div_le_one Q48R_pos).mpr (by exact_mod_cast hs)
  constructor
  · have h := n48Mul_approx (n48Mul_noUnder_of_abs (x := cs.re) (y := Nat.add B48 invSq48)
      ((mul_le_mul hcs.1 hsAbs (abs_nonneg _) (by norm_num)).trans (by norm_num)))
    rwa [hsVal] at h
  · have h := n48Mul_approx (n48Mul_noUnder_of_abs (x := cs.im) (y := Nat.add B48 invSq48)
      ((mul_le_mul hcs.2 hsAbs (abs_nonneg _) (by norm_num)).trans (by norm_num)))
    rwa [hsVal] at h

/-! ### 2. Machine-Checked `Q96` Constants & 64-Entry `cosSinTable64` via `Opt.F128` -/

def checkQ96Const (c96 : Nat) (f : F128) : Bool :=
  let diff : Int := ((c96 : Int) <<< 32) - f.c
  Nat.ble (diff.natAbs + f.r) (1 <<< 32)

theorem checkQ96Const_sound {c96 : Nat} {f : F128} {x : ℝ}
    (hf : f.Encloses x) (h : checkQ96Const c96 f = true) :
    |((c96 : ℝ) / Q96R) - x| ≤ 1 / Q96R := by
  unfold checkQ96Const at h
  have hle : (((c96 : Int) <<< 32) - f.c).natAbs + f.r ≤ 2 ^ 32 := by simpa using Nat.le_of_ble_eq_true h
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have hQeq : (Q : ℝ) = Q96R * ((2 ^ 32 : Nat) : ℝ) := by unfold Q BITS Q96R; norm_num
  have h1 : |((c96 : ℝ) / Q96R) - (f.c : ℝ) / (Q : Nat)| =
      (((((c96 : Int) <<< 32) - f.c).natAbs : Nat) : ℝ) / (Q : Nat) := by
    rw [show (c96 : ℝ) / Q96R = (((c96 : Int) <<< 32 : Int) : ℝ) / (Q : Nat) by
      rw [Int.shiftLeft_eq, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, hQeq]
      have h32 : ((2 ^ 32 : Nat) : ℝ) = (2 : ℝ) ^ 32 := by norm_num
      rw [h32]
      exact (mul_div_mul_right (c96 : ℝ) Q96R (by positivity : (2 : ℝ) ^ 32 ≠ 0)).symm]
    rw [← sub_div, abs_div, abs_of_pos hQR, ← Int.cast_sub, ← Int.cast_abs, ← Nat.cast_natAbs]
  have h2 := abs_sub_le ((c96 : ℝ) / Q96R) ((f.c : ℝ) / (Q : Nat)) x
  have h3 : |(f.c : ℝ) / (Q : Nat) - x| ≤ (f.r : ℝ) / (Q : Nat) := by rw [abs_sub_comm]; exact hf
  have hsum : (((((c96 : Int) <<< 32) - f.c).natAbs : Nat) : ℝ) / (Q : Nat) + (f.r : ℝ) / (Q : Nat) ≤ 1 / Q96R := by
    rw [← add_div, ← Nat.cast_add, hQeq, div_le_iff₀ (mul_pos Q96R_pos (by positivity)),
      ← mul_assoc, one_div_mul_cancel Q96R_pos.ne', one_mul]
    exact_mod_cast hle
  linarith

/-- Fast `O(64)` `cosSinTable64` verifier using ONE `cosSin128` call + `63` `C128.rotate` steps (`< 0.5 s`!). -/
def checkCS64Step (j : Nat) (cs : F128 × F128) : Bool :=
  let tab := cosSinTable64.get j
  let dc : Int := ((tab.re : Int) <<< 80) - cs.1.c
  let ds : Int := ((tab.im : Int) <<< 80) - cs.2.c
  Nat.ble (dc.natAbs + cs.1.r) (1 <<< 80) && Nat.ble (ds.natAbs + cs.2.r) (1 <<< 80)

def checkCS64RotAux (step : F128 × F128) : Nat → Nat → F128 × F128 → Bool
  | 0, _, _ => true
  | rem + 1, j, cur => checkCS64Step j cur && checkCS64RotAux step rem (j + 1) (C128.rotate cur step)

def checkCS64RotOf (stepF : F128) : Bool :=
  match cosSin128 stepF with
  | none => false
  | some step => checkCS64RotAux step 64 0 (F128.ofInt 1, F128.zero)

def checkCS64Rot : Bool := checkCS64RotOf (halfPiF.divPow2 6)

private def allBool : List Bool → Bool
  | [] => true
  | b :: bs => b && allBool bs

private theorem allBool_cons {b : Bool} {bs : List Bool} (h : allBool (b :: bs) = true) :
    b = true ∧ allBool bs = true := by
  simpa [allBool, Bool.and_eq_true] using h

def checkLog1pQ96 (c96 : Nat) (base : F128) (D N : Nat) (x : F128) : Bool :=
  match log1p128 D N x with
  | none => false
  | some d => checkQ96Const c96 (base.add d)

private theorem checkLog1pQ96_sound {c96 D N : Nat} {base x : F128} {bR xR target : ℝ}
    (hb : base.Encloses bR) (hx : x.Encloses xR)
    (heq : bR + Real.log (1 + xR) = target)
    (h : checkLog1pQ96 c96 base D N x = true) :
    |((c96 : ℝ) / Q96R) - target| ≤ 1 / Q96R := by
  unfold checkLog1pQ96 at h
  cases hd : log1p128 D N x with
  | none => simp [hd] at h
  | some d =>
    simp only [hd] at h
    rw [← heq]
    exact checkQ96Const_sound (F128.add_encloses hb (log1p128_encloses hx hd)) h

def checkInvPosQ96 (c96 : Nat) (x : F128) : Bool :=
  match x.invPos with
  | none => false
  | some invX => checkQ96Const c96 invX

private theorem checkInvPosQ96_sound {c96 : Nat} {x : F128} {xR : ℝ}
    (hx : x.Encloses xR) (h : checkInvPosQ96 c96 x = true) :
    |((c96 : ℝ) / Q96R) - xR⁻¹| ≤ 1 / Q96R := by
  unfold checkInvPosQ96 at h
  cases hi : x.invPos with
  | none => simp [hi] at h
  | some invX =>
    simp only [hi] at h
    exact checkQ96Const_sound (F128.invPos_encloses hx hi) h

def checkScalarQ96Consts : Bool :=
  let stepF := halfPiF.divPow2 6
  allBool [
    checkQ96Const halfPi96N halfPiF,
    checkQ96Const pi96N piF,
    checkQ96Const twoPi96N twoPiF,
    checkQ96Const invTwoPi96N invTwoPiF,
    checkQ96Const onePlusLogPi96N ((F128.ofInt 1).add logPiF),
    checkQ96Const stepPi128_96N stepF,
    checkInvPosQ96 invStepPi128_96N stepF,
    checkQ96Const log2_96 log2F,
    checkQ96Const log3_96 log3F,
    checkLog1pQ96 log5_96 (log2F.smul 2) 3 82 (F128.ofRat false 1 4),
    checkLog1pQ96 log7_96 (log2F.smul 3) 7 46 (F128.ofRat true 1 8),
    checkLog1pQ96 log11_96 ((log2F.smul 2).add log3F) 11 40 (F128.ofRat true 1 12),
    checkLog1pQ96 log13_96 ((log2F.smul 2).add log3F) 11 40 (F128.ofRat false 1 12),
    checkLog1pQ96 log17_96 (log2F.smul 4) 15 35 (F128.ofRat false 1 16),
    checkLog1pQ96 log19_96 (log2F.add (log3F.smul 2)) 17 34 (F128.ofRat false 1 18),
    checkLog1pQ96 log23_96 ((log2F.smul 3).add log3F) 23 30 (F128.ofRat true 1 24),
    checkLog1pQ96 log29_96 (log3F.smul 3) 13 36 (F128.ofRat false 2 27),
    checkLog1pQ96 log31_96 (log2F.smul 5) 31 27 (F128.ofRat true 1 32)
  ]

private theorem checkScalarQ96Consts_ok : checkScalarQ96Consts = true := by decide +kernel
private theorem checkCS64Rot_ok : checkCS64Rot = true := by decide +kernel

private theorem checkCS64Step_sound {j : Nat} {cs : F128 × F128}
    (hcsE : cs.1.Encloses (Real.cos ((j : ℝ) * (Real.pi / 128))) ∧
            cs.2.Encloses (Real.sin ((j : ℝ) * (Real.pi / 128))))
    (h : checkCS64Step j cs = true) :
    |((cosSinTable64.get j).re : ℝ) / Q48R - Real.cos ((j : ℝ) * (Real.pi / 128))| ≤ 1 / Q48R ∧
    |((cosSinTable64.get j).im : ℝ) / Q48R - Real.sin ((j : ℝ) * (Real.pi / 128))| ≤ 1 / Q48R := by
  unfold checkCS64Step at h
  generalize cosSinTable64.get j = tab at h ⊢
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have hQeq : (Q : ℝ) = Q48R * ((2 ^ 80 : Nat) : ℝ) := by unfold Q BITS Q48R Q48; norm_num
  have helper : ∀ (v : Nat) (f : F128) (x : ℝ), f.Encloses x →
      Nat.ble ((((v : Int) <<< 80) - f.c).natAbs + f.r) (1 <<< 80) = true →
      |(v : ℝ) / Q48R - x| ≤ 1 / Q48R := by
    intro v f x hf hleB
    have hle : (((v : Int) <<< 80) - f.c).natAbs + f.r ≤ 2 ^ 80 := by simpa using Nat.le_of_ble_eq_true hleB
    have h1 : |(v : ℝ) / Q48R - (f.c : ℝ) / (Q : Nat)| =
        (((((v : Int) <<< 80) - f.c).natAbs : Nat) : ℝ) / (Q : Nat) := by
      rw [show (v : ℝ) / Q48R = (((v : Int) <<< 80 : Int) : ℝ) / (Q : Nat) by
        rw [Int.shiftLeft_eq, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, hQeq]
        have h80 : ((2 ^ 80 : Nat) : ℝ) = (2 : ℝ) ^ 80 := by norm_num
        rw [h80]
        exact (mul_div_mul_right (v : ℝ) Q48R (by positivity : (2 : ℝ) ^ 80 ≠ 0)).symm]
      rw [← sub_div, abs_div, abs_of_pos hQR, ← Int.cast_sub, ← Int.cast_abs, ← Nat.cast_natAbs]
    have h2 := abs_sub_le ((v : ℝ) / Q48R) ((f.c : ℝ) / (Q : Nat)) x
    have h3 : |(f.c : ℝ) / (Q : Nat) - x| ≤ (f.r : ℝ) / (Q : Nat) := by rw [abs_sub_comm]; exact hf
    have hsum : (((((v : Int) <<< 80) - f.c).natAbs : Nat) : ℝ) / (Q : Nat) + (f.r : ℝ) / (Q : Nat) ≤ 1 / Q48R := by
      rw [← add_div, ← Nat.cast_add, hQeq, div_le_iff₀ (mul_pos Q48R_pos (by positivity)),
        ← mul_assoc, one_div_mul_cancel Q48R_pos.ne', one_mul]
      exact_mod_cast hle
    linarith
  exact ⟨helper _ cs.1 _ hcsE.1 h.1, helper _ cs.2 _ hcsE.2 h.2⟩

private theorem checkCS64RotAux_sound {step : F128 × F128}
    (hstep : step.1.Encloses (Real.cos (Real.pi / 128)) ∧ step.2.Encloses (Real.sin (Real.pi / 128))) :
    ∀ rem j cur,
      cur.1.Encloses (Real.cos ((j : ℝ) * (Real.pi / 128))) ∧
      cur.2.Encloses (Real.sin ((j : ℝ) * (Real.pi / 128))) →
      checkCS64RotAux step rem j cur = true →
      ∀ idx, j ≤ idx → idx < j + rem →
        |((cosSinTable64.get idx).re : ℝ) / Q48R - Real.cos ((idx : ℝ) * (Real.pi / 128))| ≤ 1 / Q48R ∧
        |((cosSinTable64.get idx).im : ℝ) / Q48R - Real.sin ((idx : ℝ) * (Real.pi / 128))| ≤ 1 / Q48R
  | 0, _, _, _, _, _, hlo, hhi => by omega
  | rem + 1, j, cur, hcur, h, idx, hlo, hhi => by
    simp only [checkCS64RotAux, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact checkCS64Step_sound hcur h.1
    · have hnext : (C128.rotate cur step).1.Encloses (Real.cos (((j + 1 : Nat) : ℝ) * (Real.pi / 128))) ∧
          (C128.rotate cur step).2.Encloses (Real.sin (((j + 1 : Nat) : ℝ) * (Real.pi / 128))) := by
        have hrot := C128.rotate_encloses hcur hstep
        simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hrot
      exact checkCS64RotAux_sound hstep rem (j + 1) _ hnext h.2 idx (by omega) (by omega)

structure VerifiedQ96Consts : Prop where
  halfPi : |(halfPi96N : ℝ) / Q96R - Real.pi / 2| ≤ 1 / Q96R
  pi : |(pi96N : ℝ) / Q96R - Real.pi| ≤ 1 / Q96R
  twoPi : |(twoPi96N : ℝ) / Q96R - 2 * Real.pi| ≤ 1 / Q96R
  invTwoPi : |(invTwoPi96N : ℝ) / Q96R - (2 * Real.pi)⁻¹| ≤ 1 / Q96R
  onePlusLogPi : |(onePlusLogPi96N : ℝ) / Q96R - (1 + Real.log Real.pi)| ≤ 1 / Q96R
  stepPi128 : |(stepPi128_96N : ℝ) / Q96R - Real.pi / 128| ≤ 1 / Q96R
  invStepPi128 : |(invStepPi128_96N : ℝ) / Q96R - (Real.pi / 128)⁻¹| ≤ 1 / Q96R
  log2 : |(log2_96 : ℝ) / Q96R - Real.log 2| ≤ 1 / Q96R
  log3 : |(log3_96 : ℝ) / Q96R - Real.log 3| ≤ 1 / Q96R
  log5 : |(log5_96 : ℝ) / Q96R - Real.log 5| ≤ 1 / Q96R
  log7 : |(log7_96 : ℝ) / Q96R - Real.log 7| ≤ 1 / Q96R
  log11 : |(log11_96 : ℝ) / Q96R - Real.log 11| ≤ 1 / Q96R
  log13 : |(log13_96 : ℝ) / Q96R - Real.log 13| ≤ 1 / Q96R
  log17 : |(log17_96 : ℝ) / Q96R - Real.log 17| ≤ 1 / Q96R
  log19 : |(log19_96 : ℝ) / Q96R - Real.log 19| ≤ 1 / Q96R
  log23 : |(log23_96 : ℝ) / Q96R - Real.log 23| ≤ 1 / Q96R
  log29 : |(log29_96 : ℝ) / Q96R - Real.log 29| ≤ 1 / Q96R
  log31 : |(log31_96 : ℝ) / Q96R - Real.log 31| ≤ 1 / Q96R
  cs64 : ∀ j < 64,
    |((cosSinTable64.get j).re : ℝ) / Q48R - Real.cos ((j : ℝ) * (Real.pi / 128))| ≤ 1 / Q48R ∧
    |((cosSinTable64.get j).im : ℝ) / Q48R - Real.sin ((j : ℝ) * (Real.pi / 128))| ≤ 1 / Q48R

private theorem checkCS64RotOf_sound {stepF : F128}
    (hstepE : stepF.Encloses (Real.pi / 128)) (hr : checkCS64RotOf stepF = true) :
    ∀ j < 64,
      |((cosSinTable64.get j).re : ℝ) / Q48R - Real.cos ((j : ℝ) * (Real.pi / 128))| ≤ 1 / Q48R ∧
      |((cosSinTable64.get j).im : ℝ) / Q48R - Real.sin ((j : ℝ) * (Real.pi / 128))| ≤ 1 / Q48R := by
  unfold checkCS64RotOf at hr
  cases hs : cosSin128 stepF with
  | none => simp [hs] at hr
  | some step =>
    rw [hs] at hr
    have hcsStep := cosSin128_encloses hstepE hs
    have h0 : (F128.ofInt 1).Encloses (Real.cos ((0 : Nat) * (Real.pi / 128))) ∧
        F128.zero.Encloses (Real.sin ((0 : Nat) * (Real.pi / 128))) := by
      simpa using ⟨by simpa using F128.ofInt_encloses 1, F128.zero_encloses⟩
    intro j hj
    exact checkCS64RotAux_sound hcsStep 64 0 (F128.ofInt 1, F128.zero) h0 hr j (Nat.zero_le j) (by omega)

theorem verifiedQ96Consts : VerifiedQ96Consts := by
  have hstepE : (halfPiF.divPow2 6).Encloses (Real.pi / 128) := by
    convert F128.divPow2_encloses 6 halfPiF_encloses using 1; ring
  have hcs64 := checkCS64RotOf_sound hstepE checkCS64Rot_ok
  have h0 : allBool [
      checkQ96Const halfPi96N halfPiF,
      checkQ96Const pi96N piF,
      checkQ96Const twoPi96N twoPiF,
      checkQ96Const invTwoPi96N invTwoPiF,
      checkQ96Const onePlusLogPi96N ((F128.ofInt 1).add logPiF),
      checkQ96Const stepPi128_96N (halfPiF.divPow2 6),
      checkInvPosQ96 invStepPi128_96N (halfPiF.divPow2 6),
      checkQ96Const log2_96 log2F,
      checkQ96Const log3_96 log3F,
      checkLog1pQ96 log5_96 (log2F.smul 2) 3 82 (F128.ofRat false 1 4),
      checkLog1pQ96 log7_96 (log2F.smul 3) 7 46 (F128.ofRat true 1 8),
      checkLog1pQ96 log11_96 ((log2F.smul 2).add log3F) 11 40 (F128.ofRat true 1 12),
      checkLog1pQ96 log13_96 ((log2F.smul 2).add log3F) 11 40 (F128.ofRat false 1 12),
      checkLog1pQ96 log17_96 (log2F.smul 4) 15 35 (F128.ofRat false 1 16),
      checkLog1pQ96 log19_96 (log2F.add (log3F.smul 2)) 17 34 (F128.ofRat false 1 18),
      checkLog1pQ96 log23_96 ((log2F.smul 3).add log3F) 23 30 (F128.ofRat true 1 24),
      checkLog1pQ96 log29_96 (log3F.smul 3) 13 36 (F128.ofRat false 2 27),
      checkLog1pQ96 log31_96 (log2F.smul 5) 31 27 (F128.ofRat true 1 32)
    ] = true := checkScalarQ96Consts_ok
  have ⟨hHalfPi, h1⟩ := allBool_cons h0
  have ⟨hPi, h2⟩ := allBool_cons h1
  have ⟨hTwoPi, h3⟩ := allBool_cons h2
  have ⟨hInvTwoPi, h4⟩ := allBool_cons h3
  have ⟨hOneLogPi, h5⟩ := allBool_cons h4
  have ⟨hStep, h6⟩ := allBool_cons h5
  have ⟨hInvStep, h7⟩ := allBool_cons h6
  have ⟨hLog2, h8⟩ := allBool_cons h7
  have ⟨hLog3, h9⟩ := allBool_cons h8
  have ⟨hLog5, h10⟩ := allBool_cons h9
  have ⟨hLog7, h11⟩ := allBool_cons h10
  have ⟨hLog11, h12⟩ := allBool_cons h11
  have ⟨hLog13, h13⟩ := allBool_cons h12
  have ⟨hLog17, h14⟩ := allBool_cons h13
  have ⟨hLog19, h15⟩ := allBool_cons h14
  have ⟨hLog23, h16⟩ := allBool_cons h15
  have ⟨hLog29, h17⟩ := allBool_cons h16
  have ⟨hLog31, _⟩ := allBool_cons h17
  have h1lE : ((F128.ofInt 1).add logPiF).Encloses (1 + Real.log Real.pi) :=
    F128.add_encloses (by simpa using F128.ofInt_encloses 1) logPiF_encloses
  have hl2 := log2F_encloses
  have hl3 := log3F_encloses
  have hl5 := checkLog1pQ96_sound (c96 := log5_96) (base := log2F.smul 2) (D := 3) (N := 82)
    (x := F128.ofRat false 1 4) (target := Real.log 5)
    (F128.smul_encloses 2 hl2) (F128.ofRat_encloses (a := 1) (b := 4) (by decide) false)
    (by rw [show (5 : ℝ) = 2 ^ 2 * (1 + sfrac false 1 4) by norm_num [sfrac],
      Real.log_mul (by positivity) (by norm_num [sfrac]), Real.log_pow]; norm_num)
    hLog5
  have hl7 := checkLog1pQ96_sound (c96 := log7_96) (base := log2F.smul 3) (D := 7) (N := 46)
    (x := F128.ofRat true 1 8) (target := Real.log 7)
    (F128.smul_encloses 3 hl2) (F128.ofRat_encloses (a := 1) (b := 8) (by decide) true)
    (by rw [show (7 : ℝ) = 2 ^ 3 * (1 + sfrac true 1 8) by norm_num [sfrac],
      Real.log_mul (by positivity) (by norm_num [sfrac]), Real.log_pow]; norm_num)
    hLog7
  have hl11 := checkLog1pQ96_sound (c96 := log11_96) (base := (log2F.smul 2).add log3F) (D := 11) (N := 40)
    (x := F128.ofRat true 1 12) (target := Real.log 11)
    (F128.add_encloses (F128.smul_encloses 2 hl2) hl3) (F128.ofRat_encloses (a := 1) (b := 12) (by decide) true)
    (by rw [show (11 : ℝ) = (2 ^ 2 * 3) * (1 + sfrac true 1 12) by norm_num [sfrac],
      Real.log_mul (by positivity) (by norm_num [sfrac]), Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num)
    hLog11
  have hl13 := checkLog1pQ96_sound (c96 := log13_96) (base := (log2F.smul 2).add log3F) (D := 11) (N := 40)
    (x := F128.ofRat false 1 12) (target := Real.log 13)
    (F128.add_encloses (F128.smul_encloses 2 hl2) hl3) (F128.ofRat_encloses (a := 1) (b := 12) (by decide) false)
    (by rw [show (13 : ℝ) = (2 ^ 2 * 3) * (1 + sfrac false 1 12) by norm_num [sfrac],
      Real.log_mul (by positivity) (by norm_num [sfrac]), Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num)
    hLog13
  have hl17 := checkLog1pQ96_sound (c96 := log17_96) (base := log2F.smul 4) (D := 15) (N := 35)
    (x := F128.ofRat false 1 16) (target := Real.log 17)
    (F128.smul_encloses 4 hl2) (F128.ofRat_encloses (a := 1) (b := 16) (by decide) false)
    (by rw [show (17 : ℝ) = 2 ^ 4 * (1 + sfrac false 1 16) by norm_num [sfrac],
      Real.log_mul (by positivity) (by norm_num [sfrac]), Real.log_pow]; norm_num)
    hLog17
  have hl19 := checkLog1pQ96_sound (c96 := log19_96) (base := log2F.add (log3F.smul 2)) (D := 17) (N := 34)
    (x := F128.ofRat false 1 18) (target := Real.log 19)
    (F128.add_encloses hl2 (F128.smul_encloses 2 hl3)) (F128.ofRat_encloses (a := 1) (b := 18) (by decide) false)
    (by rw [show (19 : ℝ) = (2 * 3 ^ 2) * (1 + sfrac false 1 18) by norm_num [sfrac],
      Real.log_mul (by positivity) (by norm_num [sfrac]), Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num)
    hLog19
  have hl23 := checkLog1pQ96_sound (c96 := log23_96) (base := (log2F.smul 3).add log3F) (D := 23) (N := 30)
    (x := F128.ofRat true 1 24) (target := Real.log 23)
    (F128.add_encloses (F128.smul_encloses 3 hl2) hl3) (F128.ofRat_encloses (a := 1) (b := 24) (by decide) true)
    (by rw [show (23 : ℝ) = (2 ^ 3 * 3) * (1 + sfrac true 1 24) by norm_num [sfrac],
      Real.log_mul (by positivity) (by norm_num [sfrac]), Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num)
    hLog23
  have hl29 := checkLog1pQ96_sound (c96 := log29_96) (base := log3F.smul 3) (D := 13) (N := 36)
    (x := F128.ofRat false 2 27) (target := Real.log 29)
    (F128.smul_encloses 3 hl3) (F128.ofRat_encloses (a := 2) (b := 27) (by decide) false)
    (by rw [show (29 : ℝ) = 3 ^ 3 * (1 + sfrac false 2 27) by norm_num [sfrac],
      Real.log_mul (by positivity) (by norm_num [sfrac]), Real.log_pow]; norm_num)
    hLog29
  have hl31 := checkLog1pQ96_sound (c96 := log31_96) (base := log2F.smul 5) (D := 31) (N := 27)
    (x := F128.ofRat true 1 32) (target := Real.log 31)
    (F128.smul_encloses 5 hl2) (F128.ofRat_encloses (a := 1) (b := 32) (by decide) true)
    (by rw [show (31 : ℝ) = 2 ^ 5 * (1 + sfrac true 1 32) by norm_num [sfrac],
      Real.log_mul (by positivity) (by norm_num [sfrac]), Real.log_pow]; norm_num)
    hLog31
  exact {
    halfPi := checkQ96Const_sound halfPiF_encloses hHalfPi
    pi := checkQ96Const_sound piF_encloses hPi
    twoPi := checkQ96Const_sound twoPiF_encloses hTwoPi
    invTwoPi := checkQ96Const_sound invTwoPiF_encloses hInvTwoPi
    onePlusLogPi := checkQ96Const_sound h1lE hOneLogPi
    stepPi128 := checkQ96Const_sound hstepE hStep
    invStepPi128 := checkInvPosQ96_sound hstepE hInvStep
    log2 := checkQ96Const_sound hl2 hLog2
    log3 := checkQ96Const_sound hl3 hLog3
    log5 := hl5
    log7 := hl7
    log11 := hl11
    log13 := hl13
    log17 := hl17
    log19 := hl19
    log23 := hl23
    log29 := hl29
    log31 := hl31
    cs64 := hcs64
  }

/-! ### 3. Pure-`Nat` 1-Mul `264`-bit Complex Kronecker Polynomial Identity -/

def polyVal (base : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + base * polyVal base xs

theorem polyVal_eq_sum (base : Nat) (xs : List Nat) :
    polyVal base xs = ∑ i ∈ range xs.length, xs.getD i 0 * base ^ i := by
  induction xs with
  | nil => simp [polyVal]
  | cons x xs ih =>
    simp only [polyVal, List.length_cons, sum_range_succ', pow_zero, mul_one,
      List.getD_cons_zero, List.getD_cons_succ, ih, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']; ring

theorem polyVal_pairStep (sh : Nat) :
    ∀ xs : List Nat, polyVal (2 ^ (sh + sh)) (pairStep sh xs) = polyVal (2 ^ sh) xs
  | [] => rfl
  | [a] => by simp [pairStep, polyVal]
  | a :: b :: rest => by
    simp only [pairStep, polyVal]
    rw [polyVal_pairStep sh rest, nat_shiftLeft_mul, Nat.pow_add]
    change a + b * 2 ^ sh + 2 ^ sh * 2 ^ sh * polyVal (2 ^ sh) rest =
      a + 2 ^ sh * (b + 2 ^ sh * polyVal (2 ^ sh) rest)
    ring

theorem pairStep_length_le : ∀ sh (xs : List Nat), 2 * (pairStep sh xs).length ≤ xs.length + 1
  | _, [] => by simp [pairStep]
  | _, [_] => by simp [pairStep]
  | sh, _ :: _ :: rest => by
    simp only [pairStep, List.length_cons]
    have h := pairStep_length_le sh rest
    omega

theorem packBottomUpAux_eq :
    ∀ fuel sh (xs : List Nat), xs.length ≤ 2 ^ fuel →
      packBottomUpAux fuel sh xs = polyVal (2 ^ sh) xs
  | 0, sh, [], _ => rfl
  | 0, sh, [a], _ => by simp [packBottomUpAux, polyVal]
  | 0, _, _ :: _ :: _, h => by simp at h
  | fuel + 1, sh, [], _ => rfl
  | fuel + 1, sh, [a], _ => by simp [packBottomUpAux, polyVal]
  | fuel + 1, sh, a :: b :: rest, h => by
    simp only [packBottomUpAux]
    have hlen : (pairStep sh (a :: b :: rest)).length ≤ 2 ^ fuel := by
      have hp := pairStep_length_le sh (a :: b :: rest)
      rw [Nat.pow_succ] at h; omega
    rw [packBottomUpAux_eq fuel (Nat.add sh sh) (pairStep sh (a :: b :: rest)) hlen]
    exact polyVal_pairStep sh (a :: b :: rest)

theorem sum_lt_pow_of_lt {base : Nat} (hb : 0 < base) {f : Nat → Nat} :
    ∀ n, (∀ i < n, f i < base) → ∑ i ∈ range n, f i * base ^ i < base ^ n
  | 0, _ => by simp
  | n + 1, hf => by
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := sum_lt_pow_of_lt hb n (fun i hi => hf i (by omega))
    have h2 : f n ≤ base - 1 := Nat.le_sub_one_of_lt (hf n (by omega))
    calc ∑ i ∈ range n, f i * base ^ i + f n * base ^ n
        < base ^ n + f n * base ^ n := Nat.add_lt_add_right h1 _
      _ ≤ base ^ n + (base - 1) * base ^ n := Nat.add_le_add_left (Nat.mul_le_mul_right _ h2) _
      _ = base ^ n * base := by
          have : 1 + (base - 1) = base := by omega
          calc base ^ n + (base - 1) * base ^ n = (1 + (base - 1)) * base ^ n := by ring
            _ = base * base ^ n := by rw [this]
            _ = base ^ n * base := mul_comm _ _

theorem poly_extract_slot {base : Nat} (hb : 0 < base) {N s : Nat} {c : Nat → Nat}
    (hs : s < N) (hc : ∀ i < N, c i < base) :
    ((∑ i ∈ range N, c i * base ^ i) / base ^ s) % base = c s := by
  have hsplit : ∑ i ∈ range N, c i * base ^ i =
      (∑ i ∈ range s, c i * base ^ i) + c s * base ^ s +
      (∑ i ∈ range (N - (s + 1)), c (s + 1 + i) * base ^ i) * base ^ (s + 1) := by
    have h1 : N = s + (N - s) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add]
    have h2 : N - s = 1 + (N - (s + 1)) := by omega
    rw [h2, Finset.sum_range_add]
    simp only [Finset.sum_range_one, add_zero, add_assoc]
    congr 1; congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show s + (1 + i) = s + 1 + i by omega, pow_add]; ring
  rw [hsplit]
  set lo := ∑ i ∈ range s, c i * base ^ i
  set hi := ∑ i ∈ range (N - (s + 1)), c (s + 1 + i) * base ^ i
  have hlo : lo < base ^ s := sum_lt_pow_of_lt hb s (fun i hi => hc i (by omega))
  have hpos : 0 < base ^ s := Nat.pow_pos hb
  have hgroup : lo + c s * base ^ s + hi * base ^ (s + 1) = lo + (c s + hi * base) * base ^ s := by
    rw [pow_succ]; ring
  rw [hgroup, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hc s hs)]

theorem poly_mul_eq_conv (base K L : Nat) (a c : Nat → Nat) :
    (∑ k ∈ range K, a k * base ^ k) * (∑ j ∈ range L, c j * base ^ j) =
      ∑ s ∈ range (K + L), (∑ k ∈ range K, if k ≤ s ∧ s - k < L then a k * c (s - k) else 0) * base ^ s := by
  rw [Finset.sum_mul]
  trans ∑ k ∈ range K, ∑ j ∈ range L, a k * c j * base ^ (k + j)
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  · simp_rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkK : k < K := Finset.mem_range.mp hk
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun j => k + j) ?_ ?_ ?_ ?_
    · intro j hj
      have hjL : j < L := Finset.mem_range.mp hj
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, by omega⟩
    · intro j₁ _ j₂ _ h; dsimp only at h; omega
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs
      exact ⟨s - k, Finset.mem_coe.mpr (Finset.mem_range.mpr hs.2.2), by dsimp only; omega⟩
    · intro j _
      simp only [Nat.add_sub_cancel_left]

theorem nat_land_mask (x B : Nat) : Nat.land x (2 ^ B - 1) = x % 2 ^ B :=
  Nat.and_two_pow_sub_one_eq_mod x B

theorem kron_slot_extract {K M m : Nat} {aRe aIm cRe cIm : Nat → Nat}
    (hK : 1 ≤ K) (hKmax : K ≤ 65536) (hm : m < M)
    (haR : ∀ k < K, aRe k ≤ KRON_BA2) (haI : ∀ k < K, aIm k ≤ KRON_BA2)
    (hcR : ∀ j < K + M - 1, cRe j ≤ KRON_BC2) (hcI : ∀ j < K + M - 1, cIm j ≤ KRON_BC2) :
    let L := K + M - 1
    let A := ∑ k ∈ range K, (aRe k + aIm k * 2 ^ 88) * (2 ^ 264) ^ k
    let C := ∑ j ∈ range L, (cRe j + cIm j * 2 ^ 88) * (2 ^ 264) ^ j
    let s := m + K - 1
    let raw := Nat.land (Nat.shiftRight (Nat.mul A C) (s * 264)) KRON_MASK264
    Nat.land raw KRON_MASK88 = ∑ k ∈ range K, aRe k * cRe (s - k) ∧
    Nat.land (Nat.shiftRight raw KRON_SUB) KRON_MASK88 =
      ∑ k ∈ range K, (aRe k * cIm (s - k) + aIm k * cRe (s - k)) ∧
    Nat.shiftRight raw 176 = ∑ k ∈ range K, aIm k * cIm (s - k) := by
  intro L A C s raw
  have hLpos : 0 < L := by omega
  have hsLt : s < K + L := by omega
  have hrr_lt : ∀ t < K + L,
      (∑ k ∈ range K, if k ≤ t ∧ t - k < L then aRe k * cRe (t - k) else 0) < 2 ^ 88 := by
    intro t _
    calc ∑ k ∈ range K, (if k ≤ t ∧ t - k < L then aRe k * cRe (t - k) else 0)
        ≤ ∑ _k ∈ range K, KRON_BA2 * KRON_BC2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          split_ifs with hc
          · exact Nat.mul_le_mul (haR k (Finset.mem_range.mp hk)) (hcR (t - k) hc.2)
          · exact Nat.zero_le _
      _ = K * (KRON_BA2 * KRON_BC2) := by simp
      _ ≤ 65536 * (KRON_BA2 * KRON_BC2) := Nat.mul_le_mul_right _ hKmax
      _ < 2 ^ 88 := by unfold KRON_BA2 KRON_BC2; norm_num
  have hri_lt : ∀ t < K + L,
      (∑ k ∈ range K, if k ≤ t ∧ t - k < L then aRe k * cIm (t - k) + aIm k * cRe (t - k) else 0) < 2 ^ 88 := by
    intro t _
    calc ∑ k ∈ range K, (if k ≤ t ∧ t - k < L then aRe k * cIm (t - k) + aIm k * cRe (t - k) else 0)
        ≤ ∑ _k ∈ range K, (KRON_BA2 * KRON_BC2 + KRON_BA2 * KRON_BC2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          split_ifs with hc
          · exact Nat.add_le_add
              (Nat.mul_le_mul (haR k (Finset.mem_range.mp hk)) (hcI (t - k) hc.2))
              (Nat.mul_le_mul (haI k (Finset.mem_range.mp hk)) (hcR (t - k) hc.2))
          · exact Nat.zero_le _
      _ = K * (KRON_BA2 * KRON_BC2 + KRON_BA2 * KRON_BC2) := by simp
      _ ≤ 65536 * (KRON_BA2 * KRON_BC2 + KRON_BA2 * KRON_BC2) := Nat.mul_le_mul_right _ hKmax
      _ < 2 ^ 88 := by unfold KRON_BA2 KRON_BC2; norm_num
  have hii_lt : ∀ t < K + L,
      (∑ k ∈ range K, if k ≤ t ∧ t - k < L then aIm k * cIm (t - k) else 0) < 2 ^ 88 := by
    intro t _
    calc ∑ k ∈ range K, (if k ≤ t ∧ t - k < L then aIm k * cIm (t - k) else 0)
        ≤ ∑ _k ∈ range K, KRON_BA2 * KRON_BC2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          split_ifs with hc
          · exact Nat.mul_le_mul (haI k (Finset.mem_range.mp hk)) (hcI (t - k) hc.2)
          · exact Nat.zero_le _
      _ = K * (KRON_BA2 * KRON_BC2) := by simp
      _ ≤ 65536 * (KRON_BA2 * KRON_BC2) := Nat.mul_le_mul_right _ hKmax
      _ < 2 ^ 88 := by unfold KRON_BA2 KRON_BC2; norm_num
  have hslot_eq : ∀ t,
      (∑ k ∈ range K, if k ≤ t ∧ t - k < L then (aRe k + aIm k * 2 ^ 88) * (cRe (t - k) + cIm (t - k) * 2 ^ 88) else 0) =
      (∑ k ∈ range K, if k ≤ t ∧ t - k < L then aRe k * cRe (t - k) else 0) +
      (∑ k ∈ range K, if k ≤ t ∧ t - k < L then aRe k * cIm (t - k) + aIm k * cRe (t - k) else 0) * 2 ^ 88 +
      (∑ k ∈ range K, if k ≤ t ∧ t - k < L then aIm k * cIm (t - k) else 0) * 2 ^ 176 := by
    intro t
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have hslot_lt : ∀ t < K + L,
      (∑ k ∈ range K, if k ≤ t ∧ t - k < L then (aRe k + aIm k * 2 ^ 88) * (cRe (t - k) + cIm (t - k) * 2 ^ 88) else 0) < 2 ^ 264 := by
    intro t ht
    rw [hslot_eq t]
    have h1 := hrr_lt t ht; have h2 := hri_lt t ht; have h3 := hii_lt t ht
    have h176 : (2 ^ 176 : Nat) = 2 ^ 88 * 2 ^ 88 := by norm_num
    have h264 : (2 ^ 264 : Nat) = 2 ^ 88 * 2 ^ 176 := by norm_num
    nlinarith only [h1, h2, h3, h176, h264]
  have hraw : raw =
      (∑ k ∈ range K, aRe k * cRe (s - k)) +
      (∑ k ∈ range K, (aRe k * cIm (s - k) + aIm k * cRe (s - k))) * 2 ^ 88 +
      (∑ k ∈ range K, aIm k * cIm (s - k)) * 2 ^ 176 := by
    have hmask : KRON_MASK264 = 2 ^ 264 - 1 := by unfold KRON_MASK264; norm_num
    have hmul : Nat.mul A C =
        ∑ t ∈ range (K + L), (∑ k ∈ range K, if k ≤ t ∧ t - k < L then (aRe k + aIm k * 2 ^ 88) * (cRe (t - k) + cIm (t - k) * 2 ^ 88) else 0) * (2 ^ 264) ^ t :=
      poly_mul_eq_conv (2 ^ 264) K L _ _
    have hpow : (2 ^ 264) ^ s = 2 ^ (s * 264) := by rw [← Nat.pow_mul, mul_comm]
    dsimp only [raw]
    rw [hmask, nat_land_mask, nat_shiftRight_div, ← hpow, hmul,
      poly_extract_slot (Nat.pow_pos (by decide : 0 < 2)) hsLt hslot_lt, hslot_eq s]
    have hcond : ∀ k ∈ range K, k ≤ s ∧ s - k < L := fun k hk => by
      have := Finset.mem_range.mp hk; omega
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (congrArg (· * 2 ^ 88) ?_)) (congrArg (· * 2 ^ 176) ?_)
    · refine Finset.sum_congr rfl fun k hk => by simp [hcond k hk]
    · refine Finset.sum_congr rfl fun k hk => by simp [hcond k hk]
    · refine Finset.sum_congr rfl fun k hk => by simp [hcond k hk]
  set rr := ∑ k ∈ range K, aRe k * cRe (s - k)
  set ri := ∑ k ∈ range K, (aRe k * cIm (s - k) + aIm k * cRe (s - k))
  set ii := ∑ k ∈ range K, aIm k * cIm (s - k)
  have hrr : rr < 2 ^ 88 := by
    have := hrr_lt s hsLt
    convert this using 1; refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk; simp [show k ≤ s ∧ s - k < L by omega]
  have hri : ri < 2 ^ 88 := by
    have := hri_lt s hsLt
    convert this using 1; refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk; simp [show k ≤ s ∧ s - k < L by omega]
  have hm88 : KRON_MASK88 = 2 ^ 88 - 1 := by unfold KRON_MASK88; norm_num
  have h176 : (2 ^ 176 : Nat) = 2 ^ 88 * 2 ^ 88 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hm88, nat_land_mask, hraw]
    rw [show rr + ri * 2 ^ 88 + ii * 2 ^ 176 = rr + (ri + ii * 2 ^ 88) * 2 ^ 88 by rw [h176]; ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrr]
  · rw [hm88, nat_land_mask, nat_shiftRight_div, show KRON_SUB = 88 from rfl, hraw]
    rw [show rr + ri * 2 ^ 88 + ii * 2 ^ 176 = rr + (ri + ii * 2 ^ 88) * 2 ^ 88 by rw [h176]; ring,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hrr, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hri]
  · rw [nat_shiftRight_div, hraw]
    have hlt176 : rr + ri * 2 ^ 88 < 2 ^ 176 := by rw [h176]; nlinarith only [hrr, hri]
    rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hlt176, zero_add]

theorem onesK_eq_sum (K : Nat) :
    Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul K KRON_SLOT)) 1) KRON_MASK264 =
      ∑ k ∈ range K, (2 ^ 264) ^ k := by
  have hgeom : ∀ (B n : Nat), 1 ≤ B → (∑ k ∈ range n, B ^ k) * (B - 1) = B ^ n - 1 := by
    intro B n hB
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      have h1 : 1 ≤ B ^ m := Nat.one_le_pow _ _ hB
      have h2 : B ^ m * (B - 1) = B ^ m * B - B ^ m := Nat.mul_sub_left_distrib (B ^ m) B 1 |>.trans (by simp)
      rw [h2]
      have h3 : B ^ m ≤ B ^ m * B := Nat.le_mul_of_pos_right _ hB
      omega
  have hmask : KRON_MASK264 = 2 ^ 264 - 1 := by unfold KRON_MASK264; norm_num
  have hsh : Nat.shiftLeft 1 (Nat.mul K KRON_SLOT) = (2 ^ 264) ^ K := by
    rw [nat_shiftLeft_mul, one_mul, ← Nat.pow_mul, mul_comm]; rfl
  have hB1 : 1 ≤ (2 ^ 264 : Nat) := Nat.one_le_pow 264 2 (by decide)
  have hpos : 0 < 2 ^ 264 - 1 := by norm_num
  change ((Nat.shiftLeft 1 (Nat.mul K KRON_SLOT)) - 1) / KRON_MASK264 = _
  rw [hmask, hsh, ← hgeom (2 ^ 264) K hB1, Nat.mul_div_cancel _ hpos]

theorem kron_ones_extract {K M m : Nat} {cRe cIm : Nat → Nat}
    (hK : 1 ≤ K) (hKmax : K ≤ 65536) (hm : m < M)
    (hcR : ∀ j < K + M - 1, cRe j ≤ KRON_BC2) (hcI : ∀ j < K + M - 1, cIm j ≤ KRON_BC2) :
    let L := K + M - 1
    let onesK := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul K KRON_SLOT)) 1) KRON_MASK264
    let C := ∑ j ∈ range L, (cRe j + cIm j * 2 ^ 88) * (2 ^ 264) ^ j
    let s := m + K - 1
    let wRaw := Nat.land (Nat.shiftRight (Nat.mul onesK C) (s * 264)) KRON_MASK264
    Nat.land wRaw KRON_MASK88 = ∑ k ∈ range K, cRe (s - k) ∧
    Nat.shiftRight wRaw KRON_SUB = ∑ k ∈ range K, cIm (s - k) := by
  intro L onesK C s wRaw
  have hones : onesK = ∑ k ∈ range K, ((1 : Nat) + 0 * 2 ^ 88) * (2 ^ 264) ^ k :=
    (onesK_eq_sum K).trans (Finset.sum_congr rfl fun _ _ => by simp)
  have h := kron_slot_extract (aRe := fun _ => 1) (aIm := fun _ => 0) (cRe := cRe) (cIm := cIm)
    hK hKmax hm (fun _ _ => by unfold KRON_BA2; decide) (fun _ _ => Nat.zero_le _) hcR hcI
  dsimp only at h
  have hwEq : Nat.land (Nat.shiftRight (Nat.mul (∑ k ∈ range K, (1 + 0 * 2 ^ 88) * (2 ^ 264) ^ k) C) (s * 264)) KRON_MASK264 = wRaw := by
    dsimp only [wRaw]; rw [hones]
  have hrr := h.1; have hri := h.2.1; have hii := h.2.2
  rw [hwEq] at hrr hri hii
  simp only [one_mul, zero_mul, add_zero, Finset.sum_const_zero] at hrr hri hii
  refine ⟨hrr, ?_⟩
  have hm88 : KRON_MASK88 = 2 ^ 88 - 1 := by unfold KRON_MASK88; norm_num
  have hsh : Nat.shiftRight wRaw 176 = Nat.shiftRight (Nat.shiftRight wRaw KRON_SUB) 88 := by
    rw [nat_shiftRight_div, nat_shiftRight_div, nat_shiftRight_div, show KRON_SUB = 88 from rfl,
      Nat.div_div_eq_div_mul, ← pow_add]
  have hlt : Nat.shiftRight wRaw KRON_SUB < 2 ^ 88 := by
    rw [hsh, nat_shiftRight_div] at hii
    exact (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide : 0 < 2))).mp hii
  rw [hm88, nat_land_mask, Nat.mod_eq_of_lt hlt] at hri
  exact hri

/-- Exact algebraic unbiasing of `decodeSlotCN48`! -/
theorem decodeSlotCN48_spec {K : Nat} {aRe aIm cRe cIm : Nat → Nat}
    (hBound : |∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) * ((cRe k : ℝ) - (KRON_BC : ℝ)) -
        ((aIm k : ℝ) - (KRON_BA : ℝ)) * ((cIm k : ℝ) - (KRON_BC : ℝ)))| ≤ 2048 * Q60R ∧
      |∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) * ((cIm k : ℝ) - (KRON_BC : ℝ)) +
        ((aIm k : ℝ) - (KRON_BA : ℝ)) * ((cRe k : ℝ) - (KRON_BC : ℝ)))| ≤ 2048 * Q60R)
    {raw264 : Nat}
    (hrr : Nat.land raw264 KRON_MASK88 = ∑ k ∈ range K, aRe k * cRe k)
    (hri : Nat.land (Nat.shiftRight raw264 KRON_SUB) KRON_MASK88 =
      ∑ k ∈ range K, (aRe k * cIm k + aIm k * cRe k))
    (hii : Nat.shiftRight raw264 176 = ∑ k ∈ range K, aIm k * cIm k) :
    let sumARe := ∑ k ∈ range K, aRe k
    let sumAIm := ∑ k ∈ range K, aIm k
    let wRe := ∑ k ∈ range K, cRe k
    let wIm := ∑ k ∈ range K, cIm k
    let kBaBc2 := Nat.mul (Nat.mul (Nat.mul 2 K) KRON_BA) KRON_BC
    let res := decodeSlotCN48 kBaBc2 sumARe sumAIm wRe wIm raw264
    let exactRe := (∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) / Q30R * (((cRe k : ℝ) - (KRON_BC : ℝ)) / Q30R) -
        ((aIm k : ℝ) - (KRON_BA : ℝ)) / Q30R * (((cIm k : ℝ) - (KRON_BC : ℝ)) / Q30R)))
    let exactIm := (∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) / Q30R * (((cIm k : ℝ) - (KRON_BC : ℝ)) / Q30R) +
        ((aIm k : ℝ) - (KRON_BA : ℝ)) / Q30R * (((cRe k : ℝ) - (KRON_BC : ℝ)) / Q30R)))
    |n48Val res.re - exactRe| ≤ 1 / Q48R ∧ |n48Val res.im - exactIm| ≤ 1 / Q48R := by
  intro sumARe sumAIm wRe wIm kBaBc2 res exactRe exactIm
  have hQ60 : Q60R = Q30R * Q30R := by unfold Q60R Q30R; norm_num
  have hBQ : (B48_Q60 : ℝ) = B48R * ((2 ^ 12 : Nat) : ℝ) := by unfold B48_Q60 B48R B48; norm_num
  have hQ48_12 : Q48R * ((2 ^ 12 : Nat) : ℝ) = Q60R := by unfold Q48R Q48 Q60R; norm_num
  have hreId : (((Nat.land raw264 KRON_MASK88 : Nat) : ℝ) + (KRON_BC : ℝ) * (sumAIm : ℝ) +
      (KRON_BA : ℝ) * (wIm : ℝ)) -
      (((Nat.shiftRight raw264 176 : Nat) : ℝ) + (KRON_BC : ℝ) * (sumARe : ℝ) +
      (KRON_BA : ℝ) * (wRe : ℝ)) =
      ∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) * ((cRe k : ℝ) - (KRON_BC : ℝ)) -
        ((aIm k : ℝ) - (KRON_BA : ℝ)) * ((cIm k : ℝ) - (KRON_BC : ℝ))) := by
    rw [hrr, hii]
    simp only [sumARe, sumAIm, wRe, wIm, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have himId : (((Nat.land (Nat.shiftRight raw264 KRON_SUB) KRON_MASK88 : Nat) : ℝ) + (kBaBc2 : ℝ)) -
      ((KRON_BC : ℝ) * ((sumARe : ℝ) + (sumAIm : ℝ)) + (KRON_BA : ℝ) * ((wRe : ℝ) + (wIm : ℝ))) =
      ∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) * ((cIm k : ℝ) - (KRON_BC : ℝ)) +
        ((aIm k : ℝ) - (KRON_BA : ℝ)) * ((cRe k : ℝ) - (KRON_BC : ℝ))) := by
    rw [hri]
    have hk2 : (kBaBc2 : ℝ) = ∑ _k ∈ range K, 2 * (KRON_BA : ℝ) * (KRON_BC : ℝ) := by
      dsimp only [kBaBc2]; simp only [nat_mul_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    rw [hk2]
    simp only [sumARe, sumAIm, wRe, wIm, Nat.cast_sum, Nat.cast_add, Nat.cast_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h2048 : (2048 : ℝ) * Q60R ≤ (B48_Q60 : ℝ) := by unfold Q60R B48_Q60; norm_num
  have hre_ge : (Nat.add (Nat.add (Nat.shiftRight raw264 176) (Nat.mul KRON_BC sumARe)) (Nat.mul KRON_BA wRe)) ≤
      Nat.add (Nat.add (Nat.add (Nat.land raw264 KRON_MASK88) (Nat.mul KRON_BC sumAIm)) (Nat.mul KRON_BA wIm)) B48_Q60 := by
    have hR : ((Nat.add (Nat.add (Nat.shiftRight raw264 176) (Nat.mul KRON_BC sumARe)) (Nat.mul KRON_BA wRe) : Nat) : ℝ) ≤
        ((Nat.add (Nat.add (Nat.add (Nat.land raw264 KRON_MASK88) (Nat.mul KRON_BC sumAIm)) (Nat.mul KRON_BA wIm)) B48_Q60 : Nat) : ℝ) := by
      simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul]
      have := (abs_le.mp hBound.1).1
      linarith only [hreId, h2048, this]
    exact_mod_cast hR
  have him_ge : Nat.add (Nat.mul KRON_BC (Nat.add sumARe sumAIm)) (Nat.mul KRON_BA (Nat.add wRe wIm)) ≤
      Nat.add (Nat.add (Nat.land (Nat.shiftRight raw264 KRON_SUB) KRON_MASK88) kBaBc2) B48_Q60 := by
    have hR : ((Nat.add (Nat.mul KRON_BC (Nat.add sumARe sumAIm)) (Nat.mul KRON_BA (Nat.add wRe wIm)) : Nat) : ℝ) ≤
        ((Nat.add (Nat.add (Nat.land (Nat.shiftRight raw264 KRON_SUB) KRON_MASK88) kBaBc2) B48_Q60 : Nat) : ℝ) := by
      simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul]
      have := (abs_le.mp hBound.2).1
      linarith only [himId, h2048, this]
    exact_mod_cast hR
  have hexRe : exactRe = (∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) * ((cRe k : ℝ) - (KRON_BC : ℝ)) -
      ((aIm k : ℝ) - (KRON_BA : ℝ)) * ((cIm k : ℝ) - (KRON_BC : ℝ)))) / Q60R := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by rw [hQ60]; ring
  have hexIm : exactIm = (∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) * ((cIm k : ℝ) - (KRON_BC : ℝ)) +
      ((aIm k : ℝ) - (KRON_BA : ℝ)) * ((cRe k : ℝ) - (KRON_BC : ℝ)))) / Q60R := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by rw [hQ60]; ring
  have hQ60ne : Q60R ≠ 0 := by unfold Q60R; positivity
  constructor
  · set diffR := Nat.sub
      (Nat.add (Nat.add (Nat.add (Nat.land raw264 KRON_MASK88) (Nat.mul KRON_BC sumAIm)) (Nat.mul KRON_BA wIm)) B48_Q60)
      (Nat.add (Nat.add (Nat.shiftRight raw264 176) (Nat.mul KRON_BC sumARe)) (Nat.mul KRON_BA wRe))
    have hdiffR : (diffR : ℝ) = (B48_Q60 : ℝ) + exactRe * Q60R := by
      have hc := Nat.cast_sub (R := ℝ) hre_ge
      have hcast : (diffR : ℝ) = ((Nat.add (Nat.add (Nat.add (Nat.land raw264 KRON_MASK88) (Nat.mul KRON_BC sumAIm)) (Nat.mul KRON_BA wIm)) B48_Q60 : Nat) : ℝ) -
          ((Nat.add (Nat.add (Nat.shiftRight raw264 176) (Nat.mul KRON_BC sumARe)) (Nat.mul KRON_BA wRe) : Nat) : ℝ) := hc
      rw [hcast]
      simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul]
      have hmul : exactRe * Q60R = ∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) * ((cRe k : ℝ) - (KRON_BC : ℝ)) -
          ((aIm k : ℝ) - (KRON_BA : ℝ)) * ((cIm k : ℝ) - (KRON_BC : ℝ))) := by
        rw [hexRe, div_mul_cancel₀ _ hQ60ne]
      rw [hmul, ← hreId]; ring
    have hb := abs_nat_shiftRight_sub_le diffR 12
    have hval : n48Val res.re - exactRe = (((Nat.shiftRight diffR 12 : Nat) : ℝ) - (diffR : ℝ) / ((2 ^ 12 : Nat) : ℝ)) / Q48R := by
      change (((Nat.shiftRight diffR 12 : Nat) : ℝ) - B48R) / Q48R - exactRe = _
      rw [hdiffR, hBQ, ← hQ48_12]; field_simp [Q48R_pos.ne']; ring
    rw [hval, abs_div, abs_of_pos Q48R_pos]
    exact div_le_div_of_nonneg_right hb Q48R_pos.le
  · set diffI := Nat.sub
      (Nat.add (Nat.add (Nat.land (Nat.shiftRight raw264 KRON_SUB) KRON_MASK88) kBaBc2) B48_Q60)
      (Nat.add (Nat.mul KRON_BC (Nat.add sumARe sumAIm)) (Nat.mul KRON_BA (Nat.add wRe wIm)))
    have hdiffI : (diffI : ℝ) = (B48_Q60 : ℝ) + exactIm * Q60R := by
      have hc := Nat.cast_sub (R := ℝ) him_ge
      have hcast : (diffI : ℝ) = ((Nat.add (Nat.add (Nat.land (Nat.shiftRight raw264 KRON_SUB) KRON_MASK88) kBaBc2) B48_Q60 : Nat) : ℝ) -
          ((Nat.add (Nat.mul KRON_BC (Nat.add sumARe sumAIm)) (Nat.mul KRON_BA (Nat.add wRe wIm)) : Nat) : ℝ) := hc
      rw [hcast]
      simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul]
      have hmul : exactIm * Q60R = ∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) * ((cIm k : ℝ) - (KRON_BC : ℝ)) +
          ((aIm k : ℝ) - (KRON_BA : ℝ)) * ((cRe k : ℝ) - (KRON_BC : ℝ))) := by
        rw [hexIm, div_mul_cancel₀ _ hQ60ne]
      rw [hmul, ← himId]; ring
    have hb := abs_nat_shiftRight_sub_le diffI 12
    have hval : n48Val res.im - exactIm = (((Nat.shiftRight diffI 12 : Nat) : ℝ) - (diffI : ℝ) / ((2 ^ 12 : Nat) : ℝ)) / Q48R := by
      change (((Nat.shiftRight diffI 12 : Nat) : ℝ) - B48R) / Q48R - exactIm = _
      rw [hdiffI, hBQ, ← hQ48_12]; field_simp [Q48R_pos.ne']; ring
    rw [hval, abs_div, abs_of_pos Q48R_pos]
    exact div_le_div_of_nonneg_right hb Q48R_pos.le

/-! ### 4. `IdxTree` Chunk-Splitting Invariant (`buildSampleIdxTree` & `extAndCheckTree`) -/

inductive IdxTree.Covers (kM1 : Nat) : Nat → Nat → List Nat → IdxTree → Prop
  | empty (lo w : Nat) : IdxTree.Covers kM1 lo w [] .empty
  | leaf (lo w : Nat) (ms : List Nat) (hw : 64 ≤ w)
      (hBounds : ∀ m ∈ ms, lo ≤ m + kM1 ∧ m + kM1 < lo + 64) :
      IdxTree.Covers kM1 lo w ms (.leaf lo ms)
  | node (lo wL wR : Nat) (msL msR : List Nat) (l r : IdxTree)
      (hl : IdxTree.Covers kM1 lo wL msL l)
      (hr : IdxTree.Covers kM1 (lo + wL) wR msR r) :
      IdxTree.Covers kM1 lo (wL + wR) (msL ++ msR) (.node (wL * KRON_SLOT) l r)

theorem IdxTree.Covers.widen {kM1 lo w w' : Nat} {ms : List Nat} {t : IdxTree}
    (h : IdxTree.Covers kM1 lo w ms t) (hle : w ≤ w') : IdxTree.Covers kM1 lo w' ms t := by
  induction h generalizing w' with
  | empty lo w => exact .empty lo w'
  | leaf lo w ms hw hB => exact .leaf lo w' ms (hw.trans hle) hB
  | node lo wL wR msL msR l r hl hr _ ihR =>
    have hsplit : w' = wL + (w' - wL) := by omega
    rw [hsplit]
    exact .node lo wL (w' - wL) msL msR l r hl (ihR (by omega))

theorem shift_slice_lo (big sh pos : Nat) (h : pos + KRON_SLOT ≤ sh) :
    let hi := Nat.shiftRight big sh
    let lo := Nat.sub big (Nat.shiftLeft hi sh)
    Nat.land (Nat.shiftRight lo pos) KRON_MASK264 = Nat.land (Nat.shiftRight big pos) KRON_MASK264 := by
  intro hi lo
  have hm : KRON_MASK264 = 2 ^ 264 - 1 := by unfold KRON_MASK264; norm_num
  have hloEq : lo = big % 2 ^ sh := by
    dsimp only [lo, hi]
    rw [nat_sub_eq, nat_shiftLeft_mul, nat_shiftRight_div]
    have h1 := Nat.div_add_mod big (2 ^ sh)
    rw [mul_comm (big / 2 ^ sh) (2 ^ sh)]
    omega
  rw [hm, nat_land_mask, nat_land_mask, nat_shiftRight_div, nat_shiftRight_div, hloEq]
  have hsplit : sh = pos + (264 + (sh - pos - 264)) := by unfold KRON_SLOT at h; omega
  have hdivMod : (big % 2 ^ sh) / 2 ^ pos = (big / 2 ^ pos) % 2 ^ (264 + (sh - pos - 264)) := by
    set p := 2 ^ pos
    set q := 2 ^ (264 + (sh - pos - 264))
    have hp : 0 < p := by positivity
    have hq : 0 < q := by positivity
    have hshEq : 2 ^ sh = p * q := by rw [hsplit, Nat.pow_add]
    rw [hshEq]
    have h1 := Nat.div_add_mod big (p * q)
    have h2 := Nat.div_add_mod (big % (p * q)) p
    have hlt1 : big % (p * q) < p * q := Nat.mod_lt big (Nat.mul_pos hp hq)
    have hlt2 : big % (p * q) % p < p := Nat.mod_lt _ hp
    have hdivLt : big % (p * q) / p < q := (Nat.div_lt_iff_lt_mul hp).mpr (hlt1.trans_eq (mul_comm p q))
    have hbig : big = p * (q * (big / (p * q)) + big % (p * q) / p) + big % (p * q) % p := by
      have : big = p * q * (big / (p * q)) + (p * (big % (p * q) / p) + big % (p * q) % p) := by linarith
      linarith
    have hbp : big / p = q * (big / (p * q)) + big % (p * q) / p := by
      conv_lhs => rw [hbig]
      rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hlt2, Nat.add_zero]
    rw [hbp, Nat.mul_add_mod, Nat.mod_eq_of_lt hdivLt]
  rw [hdivMod, Nat.pow_add]
  exact Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)

theorem shift_slice_hi (big sh pos : Nat) :
    Nat.land (Nat.shiftRight (Nat.shiftRight big sh) pos) KRON_MASK264 =
      Nat.land (Nat.shiftRight big (sh + pos)) KRON_MASK264 := by
  rw [nat_shiftRight_div, nat_shiftRight_div, nat_shiftRight_div,
    Nat.div_div_eq_div_mul, ← Nat.pow_add]

private def mkIdxLeaf (lo : Nat) : List Nat → IdxTree
  | [] => .empty
  | xs => .leaf lo xs.reverse

private theorem mkIdxLeaf_eq (lo : Nat) (xs : List Nat) :
    (match xs with | [] => IdxTree.empty | _ => IdxTree.leaf lo xs.reverse) = mkIdxLeaf lo xs := by
  cases xs <;> rfl

private theorem groupChunks64Aux_covers (kM1 : Nat) :
    ∀ fuel chunkIdx numChunksLeft curRev ms acc,
      (numChunksLeft = 0 → curRev = []) →
      (∀ m ∈ curRev, 64 * chunkIdx ≤ m + kM1 ∧ m + kM1 < 64 * chunkIdx + 64) →
      (∀ m ∈ ms, 64 * chunkIdx ≤ m + kM1 ∧ m + kM1 < 64 * (chunkIdx + numChunksLeft)) →
      List.Pairwise (· < ·) ms →
      numChunksLeft + ms.length < fuel →
      ∃ outChunks : List (List Nat × IdxTree),
        groupChunks64Aux kM1 chunkIdx (64 * chunkIdx) numChunksLeft curRev fuel ms acc =
          acc.reverse ++ outChunks.map Prod.snd ∧
        outChunks.length = numChunksLeft ∧
        (outChunks.map Prod.fst).flatten = curRev.reverse ++ ms ∧
        ∀ idx, (hi : idx < outChunks.length) →
          IdxTree.Covers kM1 (64 * (chunkIdx + idx)) 64 (outChunks[idx]).1 (outChunks[idx]).2
  | 0, _, _, _, _, _, _, _, _, _, hfuel => by omega
  | fuel + 1, chunkIdx, numChunksLeft, curRev, ms, acc, hcur0, hcur, hms, hsort, hfuel => by
    unfold groupChunks64Aux
    by_cases h0 : numChunksLeft = 0
    · have hbeq : Nat.beq numChunksLeft 0 = true := Nat.beq_eq.mpr h0
      simp only [hbeq, ite_true]
      have hmsNil : ms = [] := by
        cases ms with
        | nil => rfl
        | cons m _ => have hb := hms m (.head _); subst h0; omega
      have hcurNil : curRev = [] := hcur0 h0
      subst hmsNil hcurNil
      exact ⟨[], by simp, by simp [h0], by simp, fun _ hi => by simp at hi⟩
    · have hbeq : Nat.beq numChunksLeft 0 = false :=
        Bool.eq_false_iff.mpr fun h => h0 (Nat.eq_of_beq_eq_true h)
      simp only [hbeq, Bool.false_eq_true, ite_false]
      cases ms with
      | nil =>
        have hleafCov : IdxTree.Covers kM1 (64 * chunkIdx) 64 curRev.reverse (mkIdxLeaf (64 * chunkIdx) curRev) := by
          cases curRev with
          | nil => exact .empty _ _
          | cons c cs => exact .leaf _ _ _ le_rfl fun m hm => hcur m (List.mem_reverse.mp hm)
        have hrec := groupChunks64Aux_covers kM1 fuel (chunkIdx + 1) (numChunksLeft - 1) [] [] (mkIdxLeaf (64 * chunkIdx) curRev :: acc)
          (fun _ => rfl) (by simp) (by simp) .nil (by omega)
        obtain ⟨outR, hEq, hLen, hFlat, hCov⟩ := hrec
        refine ⟨(curRev.reverse, mkIdxLeaf (64 * chunkIdx) curRev) :: outR, ?_, by simp [hLen]; omega, by simp [hFlat], ?_⟩
        · simp only [nat_add_eq, nat_sub_eq]
          rw [show 64 * chunkIdx + 64 = 64 * (chunkIdx + 1) by ring]
          cases curRev with
          | nil =>
            simp only [mkIdxLeaf, List.reverse_nil] at hEq ⊢
            rw [hEq, List.reverse_cons, List.append_assoc]; simp
          | cons c cs =>
            simp only [mkIdxLeaf] at hEq ⊢
            rw [hEq, List.reverse_cons, List.append_assoc]; simp
        · intro idx hi
          cases idx with
          | zero => simpa using hleafCov
          | succ j =>
            have hj : j < outR.length := by simp at hi; omega
            have hcj := hCov j hj
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcj
      | cons m rest =>
        dsimp only
        by_cases hsame : Nat.shiftRight (Nat.add m kM1) 6 = chunkIdx
        · have hb : Nat.beq (Nat.shiftRight (Nat.add m kM1) 6) chunkIdx = true := Nat.beq_eq.mpr hsame
          simp only [hb, ite_true]
          have hmChunk : 64 * chunkIdx ≤ m + kM1 ∧ m + kM1 < 64 * chunkIdx + 64 := by
            have hd : (m + kM1) / 64 = chunkIdx := by
              rw [nat_shiftRight_div, nat_add_eq] at hsame; exact hsame
            omega
          have hrec := groupChunks64Aux_covers kM1 fuel chunkIdx numChunksLeft (m :: curRev) rest acc
            (fun h => (h0 h).elim)
            (fun x hx => by cases hx with | head => exact hmChunk | tail _ ht => exact hcur x ht)
            (fun x hx => hms x (.tail _ hx))
            (List.pairwise_cons.mp hsort).2
            (by simp at hfuel; omega)
          obtain ⟨outR, hEq, hLen, hFlat, hCov⟩ := hrec
          exact ⟨outR, hEq, hLen, by simpa [List.reverse_cons, List.append_assoc] using hFlat, hCov⟩
        · have hb : Nat.beq (Nat.shiftRight (Nat.add m kM1) 6) chunkIdx = false :=
            Bool.eq_false_iff.mpr fun h => hsame (Nat.eq_of_beq_eq_true h)
          simp only [hb, Bool.false_eq_true, ite_false]
          have hleafCov : IdxTree.Covers kM1 (64 * chunkIdx) 64 curRev.reverse (mkIdxLeaf (64 * chunkIdx) curRev) := by
            cases curRev with
            | nil => exact .empty _ _
            | cons c cs => exact .leaf _ _ _ le_rfl fun x hx => hcur x (List.mem_reverse.mp hx)
          have hmGe : 64 * (chunkIdx + 1) ≤ m + kM1 := by
            have hge := (hms m (.head _)).1
            have hd : (m + kM1) / 64 ≠ chunkIdx := by
              rw [nat_shiftRight_div, nat_add_eq] at hsame; exact hsame
            omega
          have hmsNext : ∀ x ∈ m :: rest,
              64 * (chunkIdx + 1) ≤ x + kM1 ∧ x + kM1 < 64 * (chunkIdx + 1 + (numChunksLeft - 1)) := by
            intro x hx
            have hxb := hms x hx
            refine ⟨?_, by omega⟩
            cases hx with
            | head => exact hmGe
            | tail _ hxt =>
              have hlt := (List.pairwise_cons.mp hsort).1 x hxt
              omega
          have hrec := groupChunks64Aux_covers kM1 fuel (chunkIdx + 1) (numChunksLeft - 1) [] (m :: rest) (mkIdxLeaf (64 * chunkIdx) curRev :: acc)
            (fun _ => rfl) (by simp) hmsNext hsort (by simp only [List.length_cons] at hfuel ⊢; omega)
          obtain ⟨outR, hEq, hLen, hFlat, hCov⟩ := hrec
          refine ⟨(curRev.reverse, mkIdxLeaf (64 * chunkIdx) curRev) :: outR, ?_, by simp [hLen]; omega, by simp [hFlat], ?_⟩
          · simp only [nat_add_eq, nat_sub_eq]
            rw [show 64 * chunkIdx + 64 = 64 * (chunkIdx + 1) by ring]
            cases curRev with
            | nil =>
              simp only [mkIdxLeaf, List.reverse_nil] at hEq ⊢
              rw [hEq, List.reverse_cons, List.append_assoc]; simp
            | cons c cs =>
              simp only [mkIdxLeaf] at hEq ⊢
              rw [hEq, List.reverse_cons, List.append_assoc]; simp
          · intro idx hi
            cases idx with
            | zero => simpa using hleafCov
            | succ j =>
              have hj : j < outR.length := by simp at hi; omega
              have hcj := hCov j hj
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcj

private theorem mergeIdxStep_covers (kM1 w : Nat) :
    ∀ (base : Nat) (xs : List (List Nat × IdxTree)),
      (∀ i, (hi : i < xs.length) → IdxTree.Covers kM1 (base + i * w) w (xs[i]).1 (xs[i]).2) →
      ∃ ys : List (List Nat × IdxTree),
        mergeIdxStep (w * KRON_SLOT) (xs.map Prod.snd) = ys.map Prod.snd ∧
        2 * ys.length ≤ xs.length + 1 ∧
        (ys.map Prod.fst).flatten = (xs.map Prod.fst).flatten ∧
        ∀ i, (hi : i < ys.length) → IdxTree.Covers kM1 (base + i * (w + w)) (w + w) (ys[i]).1 (ys[i]).2
  | _, [], _ => ⟨[], rfl, by simp, rfl, fun _ hi => by simp at hi⟩
  | base, [(ms, t)], hcov => by
    have h0 := hcov 0 (by simp)
    simp only [Nat.zero_mul, Nat.add_zero] at h0
    refine ⟨[(ms, t)], by simp [mergeIdxStep], by simp, by simp, ?_⟩
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simpa using IdxTree.Covers.widen h0 (by omega)
  | base, (msA, tA) :: (msB, tB) :: rest, hcov => by
    have hA : IdxTree.Covers kM1 base w msA tA := by
      have h := hcov 0 (by simp)
      simp only [Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero] at h; exact h
    have hB : IdxTree.Covers kM1 (base + w) w msB tB := by
      have h := hcov 1 (by simp)
      simp only [Nat.one_mul, List.getElem_cons_succ, List.getElem_cons_zero] at h; exact h
    have hRestCov : ∀ i, (hi : i < rest.length) →
        IdxTree.Covers kM1 (base + (w + w) + i * w) w (rest[i]).1 (rest[i]).2 := by
      intro i hi
      have h := hcov (i + 2) (by simp; omega)
      simp only [List.getElem_cons_succ] at h
      have heq : base + (w + w) + i * w = base + (i + 2) * w := by ring
      rwa [heq]
    obtain ⟨ysR, hEqR, hLenR, hFlatR, hCovR⟩ := mergeIdxStep_covers kM1 w (base + (w + w)) rest hRestCov
    by_cases hBoth : tA = .empty ∧ tB = .empty
    · rcases hBoth with ⟨rfl, rfl⟩
      cases hA; cases hB
      refine ⟨([], .empty) :: ysR, ?_, by simp; omega, by simp [hFlatR], ?_⟩
      · simpa [mergeIdxStep] using hEqR
      · intro i hi
        cases i with
        | zero => simpa using IdxTree.Covers.empty base (w + w)
        | succ j =>
          have hj : j < ysR.length := by simp at hi; omega
          have h := hCovR j hj
          simp only [List.getElem_cons_succ]
          have heq : base + (j + 1) * (w + w) = base + (w + w) + j * (w + w) := by ring
          rwa [heq]
    · have hStep : mergeIdxStep (w * KRON_SLOT) (tA :: tB :: rest.map Prod.snd) =
          .node (w * KRON_SLOT) tA tB :: mergeIdxStep (w * KRON_SLOT) (rest.map Prod.snd) := by
        cases tA <;> cases tB <;> simp_all [mergeIdxStep]
      refine ⟨(msA ++ msB, .node (w * KRON_SLOT) tA tB) :: ysR, ?_, by simp; omega,
        by simp [hFlatR, List.append_assoc], ?_⟩
      · simp only [List.map_cons, hStep, hEqR]
      · intro i hi
        cases i with
        | zero => simpa using IdxTree.Covers.node base w w msA msB tA tB hA hB
        | succ j =>
          have hj : j < ysR.length := by simp at hi; omega
          have h := hCovR j hj
          simp only [List.getElem_cons_succ]
          have heq : base + (j + 1) * (w + w) = base + (w + w) + j * (w + w) := by ring
          rwa [heq]

private theorem buildIdxTreeBottomUp_covers (kM1 : Nat) :
    ∀ fuel w (xs : List (List Nat × IdxTree)),
      xs.length ≤ 2 ^ fuel →
      (∀ i, (hi : i < xs.length) → IdxTree.Covers kM1 (i * w) w (xs[i]).1 (xs[i]).2) →
      ∃ W, IdxTree.Covers kM1 0 W (xs.map Prod.fst).flatten
        (buildIdxTreeBottomUp fuel (w * KRON_SLOT) (xs.map Prod.snd))
  | _, w, [], _, _ => ⟨w, by simpa [buildIdxTreeBottomUp] using IdxTree.Covers.empty 0 w⟩
  | _, w, [(ms, t)], _, hcov => by
    have h0 := hcov 0 (by simp)
    exact ⟨w, by simpa [buildIdxTreeBottomUp] using h0⟩
  | 0, _, _ :: _ :: _, hlen, _ => by simp at hlen
  | fuel + 1, w, a :: b :: rest, hlen, hcov => by
    have hcov0 : ∀ i, (hi : i < (a :: b :: rest).length) →
        IdxTree.Covers kM1 (0 + i * w) w ((a :: b :: rest)[i]).1 ((a :: b :: rest)[i]).2 := by
      intro i hi; simpa using hcov i hi
    obtain ⟨ys, hEq, hLenY, hFlat, hCovY⟩ := mergeIdxStep_covers kM1 w 0 (a :: b :: rest) hcov0
    have hylen : ys.length ≤ 2 ^ fuel := by rw [Nat.pow_succ] at hlen; omega
    have hCovY0 : ∀ i, (hi : i < ys.length) →
        IdxTree.Covers kM1 (i * (w + w)) (w + w) (ys[i]).1 (ys[i]).2 := by
      intro i hi; simpa using hCovY i hi
    obtain ⟨W, hW⟩ := buildIdxTreeBottomUp_covers kM1 fuel (w + w) ys hylen hCovY0
    refine ⟨W, ?_⟩
    rw [← hFlat]
    simp only [buildIdxTreeBottomUp, List.map_cons]
    have hsh : Nat.add (w * KRON_SLOT) (w * KRON_SLOT) = (w + w) * KRON_SLOT := by
      rw [nat_add_eq]; ring
    rw [hsh]
    have hm : mergeIdxStep (w * KRON_SLOT) (a.2 :: b.2 :: rest.map Prod.snd) = ys.map Prod.snd := hEq
    rw [hm]
    exact hW

theorem buildSampleIdxTree_covers {K totalSlots : Nat} {sampleIdxs : List Nat}
    (_hK : 1 ≤ K) (hSlots : totalSlots ≤ 64 * 2 ^ 16)
    (hMem : ∀ m ∈ sampleIdxs, m + (K - 1) < totalSlots)
    (hSort : List.Pairwise (· < ·) sampleIdxs) :
    ∃ W, IdxTree.Covers (K - 1) 0 W sampleIdxs (buildSampleIdxTree K totalSlots sampleIdxs) := by
  unfold buildSampleIdxTree; dsimp only
  set numChunks := Nat.div (Nat.add totalSlots 63) 64
  have hNumLe : numChunks ≤ 2 ^ 16 := by
    change (totalSlots + 63) / 64 ≤ 2 ^ 16; omega
  have hTotLe : totalSlots ≤ 64 * numChunks := by
    change totalSlots ≤ 64 * ((totalSlots + 63) / 64); omega
  have hBounds : ∀ m ∈ sampleIdxs, 64 * 0 ≤ m + (K - 1) ∧ m + (K - 1) < 64 * (0 + numChunks) :=
    fun m hm => ⟨Nat.zero_le _, lt_of_lt_of_le (hMem m hm) (by simpa using hTotLe)⟩
  obtain ⟨outChunks, hEq, hLen, hFlat, hCov⟩ :=
    groupChunks64Aux_covers (K - 1) (Nat.add (Nat.add numChunks sampleIdxs.length) 1)
      0 numChunks [] sampleIdxs [] (fun _ => rfl) (by simp) hBounds hSort (by simp only [nat_add_eq]; omega)
  simp only [List.reverse_nil, List.nil_append, Nat.mul_zero] at hEq hFlat
  rw [nat_sub_eq, hEq]
  have hCov' : ∀ i, (hi : i < outChunks.length) →
      IdxTree.Covers (K - 1) (i * 64) 64 (outChunks[i]).1 (outChunks[i]).2 := by
    intro i hi; simpa [Nat.zero_add, Nat.mul_comm] using hCov i hi
  obtain ⟨W, hW⟩ := buildIdxTreeBottomUp_covers (K - 1) 16 64 outChunks (by omega) hCov'
  rw [hFlat] at hW
  exact ⟨W, hW⟩

/-! ### 5. Soundness of `cosSinPos48`, `log1pInv96`, `log1pSigned96`, `arctan96Once`, `correctionN48` -/

theorem cos_deg4_err {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 40) :
    |Real.cos r - (1 - r ^ 2 / 2 + r ^ 4 / 24)| ≤ 192 / Q48R := by
  have habs : |r| ≤ 1 / (40 : ℝ) := by rw [abs_of_nonneg hr0]; exact hr1
  have hB : 2 * (1 / (40 : ℝ)) ^ 2 ≤ (2 * (3 : ℝ) + 1) ^ 2 := by norm_num
  have h := Fx.cos_taylor_bound 3 habs hB
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have hnum : (1 : ℝ) / 1474560000000 ≤ 192 / Q48R := by unfold Q48R Q48; norm_num
  have heq : (1 : ℝ) - r ^ 2 / 2 + r ^ 4 / 24 = 1 + -r ^ 2 / 2 + r ^ 4 / 24 := by ring
  rw [heq]; linarith

theorem sin_deg5_err {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 40) :
    |Real.sin r - (r - r ^ 3 / 6 + r ^ 5 / 120)| ≤ 1 / Q48R := by
  have habs : |r| ≤ 1 / (40 : ℝ) := by rw [abs_of_nonneg hr0]; exact hr1
  have hB : 2 * (1 / (40 : ℝ)) ^ 2 ≤ (2 * (3 : ℝ) + 2) ^ 2 := by norm_num
  have h := Fx.sin_taylor_bound 3 habs hB
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have hnum : (1 : ℝ) / 412876800000000 ≤ 1 / Q48R := by unfold Q48R Q48; norm_num
  have heq : r - r ^ 3 / 6 + r ^ 5 / 120 = r + -r ^ 3 / 6 + r ^ 5 / 120 := by ring
  rw [heq]; linarith

private def cosSinQuad (quad rePos imPos : Nat) : CN48 :=
  match quad with
  | 0 => ⟨rePos, imPos⟩
  | 1 => ⟨n48Neg imPos, rePos⟩
  | 2 => ⟨n48Neg rePos, n48Neg imPos⟩
  | _ => ⟨imPos, n48Neg rePos⟩

private def cosSinPolyC0 (r48 : Nat) : Nat :=
  let r2 := Nat.shiftRight (Nat.mul r48 r48) 48
  let r4 := Nat.shiftRight (Nat.mul r2 r2) 48
  Nat.add (Nat.sub Q48 (Nat.shiftRight r2 1)) (Nat.shiftRight (Nat.mul r4 inv24_48N) 48)

private def cosSinPolyS0 (r48 : Nat) : Nat :=
  let r2 := Nat.shiftRight (Nat.mul r48 r48) 48
  let r4 := Nat.shiftRight (Nat.mul r2 r2) 48
  let r3 := Nat.shiftRight (Nat.mul r48 r2) 48
  let r5 := Nat.shiftRight (Nat.mul r48 r4) 48
  Nat.add (Nat.sub r48 (Nat.shiftRight (Nat.mul r3 inv6_48N) 48)) (Nat.shiftRight (Nat.mul r5 inv120_48N) 48)

private def cosSinCombine (qAdj c0 s0 : Nat) : CN48 :=
  let m256 := Nat.land qAdj 255
  let quad := Nat.shiftRight m256 6
  let j := Nat.land m256 63
  let tab := cosSinTable64.get j
  let rePos := Nat.shiftRight (Nat.sub (Nat.add (Nat.mul tab.re c0) B48_Q48) (Nat.mul tab.im s0)) 48
  let imPos := Nat.add B48 (Nat.shiftRight (Nat.add (Nat.mul tab.im c0) (Nat.mul tab.re s0)) 48)
  cosSinQuad quad rePos imPos

private theorem cosSin_reduce_spec {x96 : Nat} (hx : x96 ≤ 2 ^ 140) :
    let q := Nat.shiftRight (Nat.mul x96 invStepPi128_96N) 192
    let qAdj := if Nat.ble (Nat.mul q stepPi128_96N) x96 then q else Nat.sub q 1
    let r96 := Nat.sub x96 (Nat.mul qAdj stepPi128_96N)
    let r48 := Nat.shiftRight r96 48
    (r48 : ℝ) / Q48R ≤ 1 / 40 ∧
    |(x96 : ℝ) / Q96R - ((qAdj : ℝ) * (Real.pi / 128) + (r48 : ℝ) / Q48R)| ≤ 5 / Q48R := by
  intro q qAdj r96 r48
  have hprodLo : (2 ^ 192 : Nat) - 2 ^ 103 ≤ invStepPi128_96N * stepPi128_96N := by
    unfold invStepPi128_96N stepPi128_96N; decide
  have hprodHi : invStepPi128_96N * stepPi128_96N ≤ (2 ^ 192 : Nat) + 2 ^ 103 := by
    unfold invStepPi128_96N stepPi128_96N; decide
  have hqLe : q ≤ 2 ^ 50 := by
    dsimp only [q]; rw [nat_shiftRight_div, nat_mul_eq]
    have hinv : invStepPi128_96N ≤ 2 ^ 102 := by unfold invStepPi128_96N; decide
    have hmul : x96 * invStepPi128_96N ≤ 2 ^ 140 * 2 ^ 102 := Nat.mul_le_mul hx hinv
    have hdiv : 2 ^ 140 * 2 ^ 102 / 2 ^ 192 = 2 ^ 50 := by decide
    exact (Nat.div_le_div_right hmul).trans_eq hdiv
  have hqAdjLe : qAdj ≤ 2 ^ 50 := by
    dsimp only [qAdj]; split_ifs
    · exact hqLe
    · rw [nat_sub_eq]; exact (Nat.sub_le q 1).trans hqLe
  have hqAdjMulLe : qAdj * stepPi128_96N ≤ x96 := by
    dsimp only [qAdj]
    split_ifs with hle
    · rw [nat_mul_eq] at hle; exact Nat.le_of_ble_eq_true hle
    · rw [nat_sub_eq]
      have hgt : x96 < q * stepPi128_96N := by rw [nat_mul_eq, Nat.ble_eq] at hle; omega
      have hqPos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hgt; exact Nat.not_lt_zero _ hgt
      have h1 : q * 2 ^ 192 ≤ x96 * invStepPi128_96N := by
        dsimp only [q]; rw [nat_shiftRight_div, nat_mul_eq]; exact Nat.div_mul_le_self _ _
      have h2 : q * stepPi128_96N * 2 ^ 192 ≤ x96 * (invStepPi128_96N * stepPi128_96N) := by
        calc q * stepPi128_96N * 2 ^ 192 = q * 2 ^ 192 * stepPi128_96N := by ring
          _ ≤ x96 * invStepPi128_96N * stepPi128_96N := Nat.mul_le_mul_right _ h1
          _ = x96 * (invStepPi128_96N * stepPi128_96N) := by ring
      have h3 : x96 * 2 ^ 103 < stepPi128_96N * 2 ^ 192 := by
        have hstep : 2 ^ 90 ≤ stepPi128_96N := by unfold stepPi128_96N; decide
        calc x96 * 2 ^ 103 ≤ 2 ^ 140 * 2 ^ 103 := Nat.mul_le_mul_right _ hx
          _ < 2 ^ 90 * 2 ^ 192 := by decide
          _ ≤ stepPi128_96N * 2 ^ 192 := Nat.mul_le_mul_right _ hstep
      have h4 : (q - 1) * stepPi128_96N * 2 ^ 192 ≤ x96 * 2 ^ 192 := by
        have hsub : (q - 1) * stepPi128_96N * 2 ^ 192 + stepPi128_96N * 2 ^ 192 = q * stepPi128_96N * 2 ^ 192 := by
          have hstep : (q - 1) * stepPi128_96N + stepPi128_96N = q * stepPi128_96N := by
            calc (q - 1) * stepPi128_96N + stepPi128_96N
                = (q - 1) * stepPi128_96N + 1 * stepPi128_96N := by rw [one_mul]
              _ = (q - 1 + 1) * stepPi128_96N := (add_mul _ _ _).symm
              _ = q * stepPi128_96N := by rw [Nat.sub_add_cancel hqPos]
          rw [← add_mul, hstep]
        have h5 : x96 * (invStepPi128_96N * stepPi128_96N) ≤ x96 * 2 ^ 192 + x96 * 2 ^ 103 := by
          calc x96 * (invStepPi128_96N * stepPi128_96N)
              ≤ x96 * (2 ^ 192 + 2 ^ 103) := Nat.mul_le_mul_left _ hprodHi
            _ = x96 * 2 ^ 192 + x96 * 2 ^ 103 := Nat.mul_add _ _ _
        have h6 : (q - 1) * stepPi128_96N * 2 ^ 192 + stepPi128_96N * 2 ^ 192 ≤
            x96 * 2 ^ 192 + stepPi128_96N * 2 ^ 192 := by
          rw [hsub]; exact h2.trans (h5.trans (Nat.add_le_add_left h3.le _))
        exact Nat.le_of_add_le_add_right h6
      exact Nat.le_of_mul_le_mul_right h4 (Nat.pow_pos (by decide : 0 < 2))
  have hr96Le : 40 * r96 ≤ 2 ^ 96 := by
    have hrBound : r96 ≤ stepPi128_96N + 2 ^ 52 := by
      dsimp only [r96, qAdj]
      split_ifs with hle
      · rw [nat_sub_eq, nat_mul_eq]
        have h1 : x96 * invStepPi128_96N < (q + 1) * 2 ^ 192 := by
          dsimp only [q]; rw [nat_shiftRight_div, nat_mul_eq]
          have := Nat.lt_mul_div_succ (x96 * invStepPi128_96N) (Nat.pow_pos (n := 192) (by decide : 0 < 2))
          rwa [mul_comm (2 ^ 192)] at this
        have h2 : x96 * (2 ^ 192 - 2 ^ 103) ≤ (q + 1) * stepPi128_96N * 2 ^ 192 := by
          calc x96 * (2 ^ 192 - 2 ^ 103)
              ≤ x96 * (invStepPi128_96N * stepPi128_96N) := Nat.mul_le_mul_left _ hprodLo
            _ = (x96 * invStepPi128_96N) * stepPi128_96N := by ring
            _ ≤ (q + 1) * 2 ^ 192 * stepPi128_96N := Nat.mul_le_mul_right _ h1.le
            _ = (q + 1) * stepPi128_96N * 2 ^ 192 := by ring
        have h3 : x96 * 2 ^ 103 ≤ 2 ^ 52 * 2 ^ 192 := by
          calc x96 * 2 ^ 103 ≤ 2 ^ 140 * 2 ^ 103 := Nat.mul_le_mul_right _ hx
            _ ≤ 2 ^ 52 * 2 ^ 192 := by decide
        have h4 : x96 * 2 ^ 192 ≤ (q * stepPi128_96N + stepPi128_96N + 2 ^ 52) * 2 ^ 192 := by
          have hsub : x96 * (2 ^ 192 - 2 ^ 103) + x96 * 2 ^ 103 = x96 * 2 ^ 192 := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by decide)]
          have hadd : (q + 1) * stepPi128_96N * 2 ^ 192 + 2 ^ 52 * 2 ^ 192 =
              (q * stepPi128_96N + stepPi128_96N + 2 ^ 52) * 2 ^ 192 := by ring
          have hle := Nat.add_le_add h2 h3
          rw [hsub, hadd] at hle; exact hle
        have h5 := Nat.le_of_mul_le_mul_right h4 (Nat.pow_pos (by decide : 0 < 2))
        omega
      · rw [nat_sub_eq, nat_mul_eq, nat_sub_eq]
        have hgt : x96 < q * stepPi128_96N := by rw [nat_mul_eq, Nat.ble_eq] at hle; omega
        have hqPos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hgt; exact Nat.not_lt_zero _ hgt
        have hsub : (q - 1) * stepPi128_96N + stepPi128_96N = q * stepPi128_96N := by
          calc (q - 1) * stepPi128_96N + stepPi128_96N
              = (q - 1) * stepPi128_96N + 1 * stepPi128_96N := by rw [one_mul]
            _ = (q - 1 + 1) * stepPi128_96N := (add_mul _ _ _).symm
            _ = q * stepPi128_96N := by rw [Nat.sub_add_cancel hqPos]
        have hle : x96 ≤ (q - 1) * stepPi128_96N + stepPi128_96N := by rw [hsub]; exact hgt.le
        omega
    have h40 : 40 * (stepPi128_96N + 2 ^ 52) ≤ 2 ^ 96 := by unfold stepPi128_96N; decide
    exact (Nat.mul_le_mul_left 40 hrBound).trans h40
  have hrRLe : (r48 : ℝ) / Q48R ≤ 1 / 40 := by
    have h1 : (r48 : ℝ) ≤ (r96 : ℝ) / Q48R := by
      have := (nat_shiftRight_bounds r96 48).1
      simpa [r48, show ((2 ^ 48 : Nat) : ℝ) = Q48R by unfold Q48R Q48; norm_num] using this
    have hQ : Q48R * Q48R = Q96R := by unfold Q48R Q48 Q96R; norm_num
    have h2 : (r96 : ℝ) / Q96R ≤ 1 / 40 := by
      rw [div_le_div_iff₀ Q96R_pos (by norm_num : (0 : ℝ) < 40), one_mul]
      have : (40 * r96 : ℝ) ≤ (2 ^ 96 : Nat) := by exact_mod_cast hr96Le
      unfold Q96R; linarith
    calc (r48 : ℝ) / Q48R ≤ ((r96 : ℝ) / Q48R) / Q48R := div_le_div_of_nonneg_right h1 Q48R_pos.le
      _ = (r96 : ℝ) / Q96R := by rw [div_div, hQ]
      _ ≤ 1 / 40 := h2
  have hrDiff : |(r96 : ℝ) / Q96R - (r48 : ℝ) / Q48R| ≤ 1 / Q48R := by
    have hb := abs_nat_shiftRight_sub_le r96 48
    have hQ : Q48R * Q48R = Q96R := by unfold Q48R Q48 Q96R; norm_num
    have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by unfold Q48R Q48; norm_num
    rw [h48] at hb; rw [abs_sub_comm]
    have : (r48 : ℝ) / Q48R - (r96 : ℝ) / Q96R = ((r48 : ℝ) - (r96 : ℝ) / Q48R) / Q48R := by
      rw [← hQ]; field_simp [Q48R_pos.ne']
    rw [this, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hb Q48R_pos.le
  refine ⟨hrRLe, ?_⟩
  have hxSplit : (x96 : ℝ) / Q96R = (qAdj : ℝ) * ((stepPi128_96N : ℝ) / Q96R) + (r96 : ℝ) / Q96R := by
    have hcast : (r96 : ℝ) = (x96 : ℝ) - (qAdj : ℝ) * (stepPi128_96N : ℝ) := by
      dsimp only [r96]; rw [nat_sub_eq, nat_mul_eq, Nat.cast_sub hqAdjMulLe, Nat.cast_mul]
    rw [hcast]; ring
  rw [hxSplit]
  have hring : (qAdj : ℝ) * ((stepPi128_96N : ℝ) / Q96R) + (r96 : ℝ) / Q96R -
      ((qAdj : ℝ) * (Real.pi / 128) + (r48 : ℝ) / Q48R) =
      (qAdj : ℝ) * ((stepPi128_96N : ℝ) / Q96R - Real.pi / 128) + ((r96 : ℝ) / Q96R - (r48 : ℝ) / Q48R) := by ring
  rw [hring]
  have hqErr : |(qAdj : ℝ) * ((stepPi128_96N : ℝ) / Q96R - Real.pi / 128)| ≤ 4 / Q48R := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc (qAdj : ℝ) * |(stepPi128_96N : ℝ) / Q96R - Real.pi / 128|
        ≤ ((2 ^ 50 : Nat) : ℝ) * (1 / Q96R) := mul_le_mul (by exact_mod_cast hqAdjLe)
            verifiedQ96Consts.stepPi128 (abs_nonneg _) (by positivity)
      _ = 4 / Q48R := by unfold Q96R Q48R Q48; norm_num
  calc _ ≤ |(qAdj : ℝ) * ((stepPi128_96N : ℝ) / Q96R - Real.pi / 128)| + |(r96 : ℝ) / Q96R - (r48 : ℝ) / Q48R| := abs_add_le _ _
    _ ≤ 4 / Q48R + 1 / Q48R := add_le_add hqErr hrDiff
    _ = 5 / Q48R := by ring

private theorem cosSin_poly_spec {r48 : Nat} (hrRLe : (r48 : ℝ) / Q48R ≤ 1 / 40) :
    |((cosSinPolyC0 r48 : ℝ) / Q48R) - Real.cos ((r48 : ℝ) / Q48R)| ≤ 198 / Q48R ∧
    |((cosSinPolyS0 r48 : ℝ) / Q48R) - Real.sin ((r48 : ℝ) / Q48R)| ≤ 10 / Q48R := by
  set rR : ℝ := (r48 : ℝ) / Q48R
  have hrR0 : 0 ≤ rR := by positivity
  set r2 := Nat.shiftRight (Nat.mul r48 r48) 48
  set r4 := Nat.shiftRight (Nat.mul r2 r2) 48
  set r3 := Nat.shiftRight (Nat.mul r48 r2) 48
  set r5 := Nat.shiftRight (Nat.mul r48 r4) 48
  have hr2Err : |(r2 : ℝ) / Q48R - rR ^ 2| ≤ 1 / Q48R := by
    have hb := abs_nat_shiftRight_sub_le (Nat.mul r48 r48) 48
    have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by unfold Q48R Q48; norm_num
    rw [h48] at hb
    have heq : (r2 : ℝ) / Q48R - rR ^ 2 = ((r2 : ℝ) - ((Nat.mul r48 r48 : Nat) : ℝ) / Q48R) / Q48R := by
      dsimp only [rR]; rw [nat_mul_eq]; push_cast; field_simp [Q48R_pos.ne']
    rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hb Q48R_pos.le
  have hr2Le : (r2 : ℝ) / Q48R ≤ 1 / 1600 := by
    have h1 := (nat_shiftRight_bounds (Nat.mul r48 r48) 48).1
    have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by unfold Q48R Q48; norm_num
    rw [h48, nat_mul_eq] at h1
    have h2 : ((r48 * r48 : Nat) : ℝ) / Q48R / Q48R = rR ^ 2 := by dsimp only [rR]; push_cast; ring
    have h3 : (r2 : ℝ) / Q48R ≤ rR ^ 2 := by
      calc (r2 : ℝ) / Q48R ≤ (((r48 * r48 : Nat) : ℝ) / Q48R) / Q48R := div_le_div_of_nonneg_right h1 Q48R_pos.le
        _ = rR ^ 2 := h2
    exact h3.trans ((pow_le_pow_left₀ hrR0 hrRLe 2).trans (by norm_num))
  have hr4Err : |(r4 : ℝ) / Q48R - rR ^ 4| ≤ 2 / Q48R := by
    have hb := abs_nat_shiftRight_sub_le (Nat.mul r2 r2) 48
    have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by unfold Q48R Q48; norm_num
    rw [h48] at hb
    have hstep1 : |(r4 : ℝ) / Q48R - ((r2 : ℝ) / Q48R) ^ 2| ≤ 1 / Q48R := by
      have heq : (r4 : ℝ) / Q48R - ((r2 : ℝ) / Q48R) ^ 2 = ((r4 : ℝ) - ((Nat.mul r2 r2 : Nat) : ℝ) / Q48R) / Q48R := by
        rw [nat_mul_eq]; push_cast; field_simp [Q48R_pos.ne']
      rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hb Q48R_pos.le
    have hstep2 : |((r2 : ℝ) / Q48R) ^ 2 - rR ^ 4| ≤ 1 / Q48R := by
      rw [show ((r2 : ℝ) / Q48R) ^ 2 - rR ^ 4 = ((r2 : ℝ) / Q48R - rR ^ 2) * ((r2 : ℝ) / Q48R + rR ^ 2) by ring, abs_mul]
      have hsum : |(r2 : ℝ) / Q48R + rR ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        have : rR ^ 2 ≤ 1 / 1600 := (pow_le_pow_left₀ hrR0 hrRLe 2).trans (by norm_num)
        linarith only [hr2Le, this]
      calc _ ≤ (1 / Q48R) * 1 := mul_le_mul hr2Err hsum (abs_nonneg _) (by positivity)
        _ = 1 / Q48R := mul_one _
    linarith [abs_sub_le ((r4 : ℝ) / Q48R) (((r2 : ℝ) / Q48R) ^ 2) (rR ^ 4)]
  have hr3Err : |(r3 : ℝ) / Q48R - rR ^ 3| ≤ 2 / Q48R := by
    have hb := abs_nat_shiftRight_sub_le (Nat.mul r48 r2) 48
    have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by unfold Q48R Q48; norm_num
    rw [h48] at hb
    have hstep1 : |(r3 : ℝ) / Q48R - rR * ((r2 : ℝ) / Q48R)| ≤ 1 / Q48R := by
      have heq : (r3 : ℝ) / Q48R - rR * ((r2 : ℝ) / Q48R) = ((r3 : ℝ) - ((Nat.mul r48 r2 : Nat) : ℝ) / Q48R) / Q48R := by
        dsimp only [rR]; rw [nat_mul_eq]; push_cast; field_simp [Q48R_pos.ne']
      rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hb Q48R_pos.le
    have hstep2 : |rR * ((r2 : ℝ) / Q48R) - rR ^ 3| ≤ 1 / Q48R := by
      rw [show rR * ((r2 : ℝ) / Q48R) - rR ^ 3 = rR * ((r2 : ℝ) / Q48R - rR ^ 2) by ring, abs_mul, abs_of_nonneg hrR0]
      calc rR * |(r2 : ℝ) / Q48R - rR ^ 2| ≤ 1 * (1 / Q48R) := mul_le_mul (by linarith) hr2Err (abs_nonneg _) (by norm_num)
        _ = 1 / Q48R := one_mul _
    linarith [abs_sub_le ((r3 : ℝ) / Q48R) (rR * ((r2 : ℝ) / Q48R)) (rR ^ 3)]
  have hr5Err : |(r5 : ℝ) / Q48R - rR ^ 5| ≤ 2 / Q48R := by
    have hb := abs_nat_shiftRight_sub_le (Nat.mul r48 r4) 48
    have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by unfold Q48R Q48; norm_num
    rw [h48] at hb
    have hstep1 : |(r5 : ℝ) / Q48R - rR * ((r4 : ℝ) / Q48R)| ≤ 1 / Q48R := by
      have heq : (r5 : ℝ) / Q48R - rR * ((r4 : ℝ) / Q48R) = ((r5 : ℝ) - ((Nat.mul r48 r4 : Nat) : ℝ) / Q48R) / Q48R := by
        dsimp only [rR]; rw [nat_mul_eq]; push_cast; field_simp [Q48R_pos.ne']
      rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hb Q48R_pos.le
    have hstep2 : |rR * ((r4 : ℝ) / Q48R) - rR ^ 5| ≤ 1 / Q48R := by
      rw [show rR * ((r4 : ℝ) / Q48R) - rR ^ 5 = rR * ((r4 : ℝ) / Q48R - rR ^ 4) by ring, abs_mul, abs_of_nonneg hrR0]
      calc rR * |(r4 : ℝ) / Q48R - rR ^ 4| ≤ (1 / 40) * (2 / Q48R) := mul_le_mul hrRLe hr4Err (abs_nonneg _) (by norm_num)
        _ ≤ 1 / Q48R := by linarith [Q48R_pos]
    linarith [abs_sub_le ((r5 : ℝ) / Q48R) (rR * ((r4 : ℝ) / Q48R)) (rR ^ 5)]
  constructor
  · have hsubLe : Nat.shiftRight r2 1 ≤ Q48 := by
      have : (r2 : ℝ) ≤ Q48R := (div_le_one Q48R_pos).mp (hr2Le.trans (by norm_num))
      have h2 : r2 ≤ Q48 := by exact_mod_cast this
      rw [nat_shiftRight_div]; omega
    have hinv24 : |(inv24_48N : ℝ) / Q48R - 1 / 24| ≤ 1 / Q48R := by unfold inv24_48N Q48R Q48; norm_num
    have hhalfErr : |((Nat.shiftRight r2 1 : Nat) : ℝ) / Q48R - rR ^ 2 / 2| ≤ 2 / Q48R := by
      have hb := abs_nat_shiftRight_sub_le r2 1
      have h1 : |((Nat.shiftRight r2 1 : Nat) : ℝ) / Q48R - (r2 : ℝ) / Q48R / 2| ≤ 1 / Q48R := by
        have : ((Nat.shiftRight r2 1 : Nat) : ℝ) / Q48R - (r2 : ℝ) / Q48R / 2 =
            (((Nat.shiftRight r2 1 : Nat) : ℝ) - (r2 : ℝ) / ((2 ^ 1 : Nat) : ℝ)) / Q48R := by norm_num; ring
        rw [this, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hb Q48R_pos.le
      have h2 : |(r2 : ℝ) / Q48R / 2 - rR ^ 2 / 2| ≤ 1 / Q48R := by
        rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      linarith [abs_sub_le (((Nat.shiftRight r2 1 : Nat) : ℝ) / Q48R) ((r2 : ℝ) / Q48R / 2) (rR ^ 2 / 2)]
    have h4Err : |((Nat.shiftRight (Nat.mul r4 inv24_48N) 48 : Nat) : ℝ) / Q48R - rR ^ 4 / 24| ≤ 4 / Q48R := by
      have hb := abs_nat_shiftRight_sub_le (Nat.mul r4 inv24_48N) 48
      have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by unfold Q48R Q48; norm_num
      rw [h48] at hb
      have h1 : |((Nat.shiftRight (Nat.mul r4 inv24_48N) 48 : Nat) : ℝ) / Q48R -
          ((r4 : ℝ) / Q48R) * ((inv24_48N : ℝ) / Q48R)| ≤ 1 / Q48R := by
        have heq : ((Nat.shiftRight (Nat.mul r4 inv24_48N) 48 : Nat) : ℝ) / Q48R -
            ((r4 : ℝ) / Q48R) * ((inv24_48N : ℝ) / Q48R) =
            (((Nat.shiftRight (Nat.mul r4 inv24_48N) 48 : Nat) : ℝ) - ((Nat.mul r4 inv24_48N : Nat) : ℝ) / Q48R) / Q48R := by
          rw [nat_mul_eq]; push_cast; field_simp [Q48R_pos.ne']
        rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hb Q48R_pos.le
      have hr4Le : (r4 : ℝ) / Q48R ≤ 1 := by
        have hq : (2 : ℝ) / Q48R ≤ 1 / 2 := by unfold Q48R Q48; norm_num
        have h4 : rR ^ 4 ≤ 1 / 2 := (pow_le_pow_left₀ hrR0 hrRLe 4).trans (by norm_num)
        linarith [(abs_le.mp hr4Err).2]
      have h2 : |((r4 : ℝ) / Q48R) * ((inv24_48N : ℝ) / Q48R) - rR ^ 4 / 24| ≤ 3 / Q48R := by
        have hsp : ((r4 : ℝ) / Q48R) * ((inv24_48N : ℝ) / Q48R) - rR ^ 4 / 24 =
            ((r4 : ℝ) / Q48R) * ((inv24_48N : ℝ) / Q48R - 1 / 24) + ((r4 : ℝ) / Q48R - rR ^ 4) * (1 / 24) := by ring
        rw [hsp]
        calc _ ≤ |((r4 : ℝ) / Q48R) * ((inv24_48N : ℝ) / Q48R - 1 / 24)| + |((r4 : ℝ) / Q48R - rR ^ 4) * (1 / 24)| := abs_add_le _ _
          _ = ((r4 : ℝ) / Q48R) * |(inv24_48N : ℝ) / Q48R - 1 / 24| + |(r4 : ℝ) / Q48R - rR ^ 4| * (1 / 24) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r4 : ℝ) / Q48R),
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 24)]
          _ ≤ 1 * (1 / Q48R) + (2 / Q48R) * (1 / 24) := add_le_add
              (mul_le_mul hr4Le hinv24 (abs_nonneg _) (by norm_num))
              (mul_le_mul_of_nonneg_right hr4Err (by norm_num))
          _ ≤ 3 / Q48R := by linarith [Q48R_pos]
      linarith [abs_sub_le (((Nat.shiftRight (Nat.mul r4 inv24_48N) 48 : Nat) : ℝ) / Q48R)
        (((r4 : ℝ) / Q48R) * ((inv24_48N : ℝ) / Q48R)) (rR ^ 4 / 24)]
    have hc0Cast : (cosSinPolyC0 r48 : ℝ) / Q48R = 1 - ((Nat.shiftRight r2 1 : Nat) : ℝ) / Q48R +
        ((Nat.shiftRight (Nat.mul r4 inv24_48N) 48 : Nat) : ℝ) / Q48R := by
      change ((Q48 - Nat.shiftRight r2 1 + Nat.shiftRight (Nat.mul r4 inv24_48N) 48 : Nat) : ℝ) / Q48R = _
      rw [Nat.cast_add, Nat.cast_sub hsubLe]
      have hq : (Q48 : ℝ) = Q48R := rfl; rw [hq]; field_simp [Q48R_pos.ne']
    have hpoly : |(cosSinPolyC0 r48 : ℝ) / Q48R - (1 - rR ^ 2 / 2 + rR ^ 4 / 24)| ≤ 6 / Q48R := by
      rw [hc0Cast]
      have hsp : (1 - ((Nat.shiftRight r2 1 : Nat) : ℝ) / Q48R +
          ((Nat.shiftRight (Nat.mul r4 inv24_48N) 48 : Nat) : ℝ) / Q48R) - (1 - rR ^ 2 / 2 + rR ^ 4 / 24) =
          -(((Nat.shiftRight r2 1 : Nat) : ℝ) / Q48R - rR ^ 2 / 2) +
          (((Nat.shiftRight (Nat.mul r4 inv24_48N) 48 : Nat) : ℝ) / Q48R - rR ^ 4 / 24) := by ring
      rw [hsp]
      calc _ ≤ |-(((Nat.shiftRight r2 1 : Nat) : ℝ) / Q48R - rR ^ 2 / 2)| +
                |((Nat.shiftRight (Nat.mul r4 inv24_48N) 48 : Nat) : ℝ) / Q48R - rR ^ 4 / 24| := abs_add_le _ _
        _ = |((Nat.shiftRight r2 1 : Nat) : ℝ) / Q48R - rR ^ 2 / 2| +
            |((Nat.shiftRight (Nat.mul r4 inv24_48N) 48 : Nat) : ℝ) / Q48R - rR ^ 4 / 24| := by rw [abs_neg]
        _ ≤ 2 / Q48R + 4 / Q48R := add_le_add hhalfErr h4Err
        _ = 6 / Q48R := by ring
    have htay := cos_deg4_err hrR0 hrRLe; rw [abs_sub_comm] at htay
    linarith [abs_sub_le ((cosSinPolyC0 r48 : ℝ) / Q48R) (1 - rR ^ 2 / 2 + rR ^ 4 / 24) (Real.cos rR)]
  · have hinv6 : |(inv6_48N : ℝ) / Q48R - 1 / 6| ≤ 1 / Q48R := by unfold inv6_48N Q48R Q48; norm_num
    have hinv120 : |(inv120_48N : ℝ) / Q48R - 1 / 120| ≤ 1 / Q48R := by unfold inv120_48N Q48R Q48; norm_num
    have hsubLe : Nat.shiftRight (Nat.mul r3 inv6_48N) 48 ≤ r48 := by
      have h1 : Nat.shiftRight (Nat.mul r3 inv6_48N) 48 ≤ r3 := by
        rw [nat_shiftRight_div, nat_mul_eq]
        have hi : inv6_48N ≤ 2 ^ 48 := by unfold inv6_48N; decide
        calc r3 * inv6_48N / 2 ^ 48 ≤ r3 * 2 ^ 48 / 2 ^ 48 := Nat.div_le_div_right (Nat.mul_le_mul_left _ hi)
          _ = r3 := Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))
      have h2 : r3 ≤ r48 := by
        dsimp only [r3]; rw [nat_shiftRight_div, nat_mul_eq]
        have hr2Q : r2 ≤ 2 ^ 48 := by
          have : (r2 : ℝ) ≤ Q48R := (div_le_one Q48R_pos).mp (hr2Le.trans (by norm_num))
          exact_mod_cast this
        calc r48 * r2 / 2 ^ 48 ≤ r48 * 2 ^ 48 / 2 ^ 48 := Nat.div_le_div_right (Nat.mul_le_mul_left _ hr2Q)
          _ = r48 := Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))
      exact h1.trans h2
    have h3Err : |((Nat.shiftRight (Nat.mul r3 inv6_48N) 48 : Nat) : ℝ) / Q48R - rR ^ 3 / 6| ≤ 4 / Q48R := by
      have hb := abs_nat_shiftRight_sub_le (Nat.mul r3 inv6_48N) 48
      have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by unfold Q48R Q48; norm_num
      rw [h48] at hb
      have h1 : |((Nat.shiftRight (Nat.mul r3 inv6_48N) 48 : Nat) : ℝ) / Q48R -
          ((r3 : ℝ) / Q48R) * ((inv6_48N : ℝ) / Q48R)| ≤ 1 / Q48R := by
        have heq : ((Nat.shiftRight (Nat.mul r3 inv6_48N) 48 : Nat) : ℝ) / Q48R -
            ((r3 : ℝ) / Q48R) * ((inv6_48N : ℝ) / Q48R) =
            (((Nat.shiftRight (Nat.mul r3 inv6_48N) 48 : Nat) : ℝ) - ((Nat.mul r3 inv6_48N : Nat) : ℝ) / Q48R) / Q48R := by
          rw [nat_mul_eq]; push_cast; field_simp [Q48R_pos.ne']
        rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hb Q48R_pos.le
      have hr3Le : (r3 : ℝ) / Q48R ≤ 1 := by
        have hq : (2 : ℝ) / Q48R ≤ 1 / 2 := by unfold Q48R Q48; norm_num
        have h3 : rR ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ hrR0 hrRLe 3).trans (by norm_num)
        linarith [(abs_le.mp hr3Err).2]
      have h2 : |((r3 : ℝ) / Q48R) * ((inv6_48N : ℝ) / Q48R) - rR ^ 3 / 6| ≤ 3 / Q48R := by
        have hsp : ((r3 : ℝ) / Q48R) * ((inv6_48N : ℝ) / Q48R) - rR ^ 3 / 6 =
            ((r3 : ℝ) / Q48R) * ((inv6_48N : ℝ) / Q48R - 1 / 6) + ((r3 : ℝ) / Q48R - rR ^ 3) * (1 / 6) := by ring
        rw [hsp]
        calc _ ≤ |((r3 : ℝ) / Q48R) * ((inv6_48N : ℝ) / Q48R - 1 / 6)| + |((r3 : ℝ) / Q48R - rR ^ 3) * (1 / 6)| := abs_add_le _ _
          _ = ((r3 : ℝ) / Q48R) * |(inv6_48N : ℝ) / Q48R - 1 / 6| + |(r3 : ℝ) / Q48R - rR ^ 3| * (1 / 6) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r3 : ℝ) / Q48R),
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
          _ ≤ 1 * (1 / Q48R) + (2 / Q48R) * (1 / 6) := add_le_add
              (mul_le_mul hr3Le hinv6 (abs_nonneg _) (by norm_num))
              (mul_le_mul_of_nonneg_right hr3Err (by norm_num))
          _ ≤ 3 / Q48R := by linarith [Q48R_pos]
      linarith [abs_sub_le (((Nat.shiftRight (Nat.mul r3 inv6_48N) 48 : Nat) : ℝ) / Q48R)
        (((r3 : ℝ) / Q48R) * ((inv6_48N : ℝ) / Q48R)) (rR ^ 3 / 6)]
    have h5Err : |((Nat.shiftRight (Nat.mul r5 inv120_48N) 48 : Nat) : ℝ) / Q48R - rR ^ 5 / 120| ≤ 4 / Q48R := by
      have hb := abs_nat_shiftRight_sub_le (Nat.mul r5 inv120_48N) 48
      have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by unfold Q48R Q48; norm_num
      rw [h48] at hb
      have h1 : |((Nat.shiftRight (Nat.mul r5 inv120_48N) 48 : Nat) : ℝ) / Q48R -
          ((r5 : ℝ) / Q48R) * ((inv120_48N : ℝ) / Q48R)| ≤ 1 / Q48R := by
        have heq : ((Nat.shiftRight (Nat.mul r5 inv120_48N) 48 : Nat) : ℝ) / Q48R -
            ((r5 : ℝ) / Q48R) * ((inv120_48N : ℝ) / Q48R) =
            (((Nat.shiftRight (Nat.mul r5 inv120_48N) 48 : Nat) : ℝ) - ((Nat.mul r5 inv120_48N : Nat) : ℝ) / Q48R) / Q48R := by
          rw [nat_mul_eq]; push_cast; field_simp [Q48R_pos.ne']
        rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hb Q48R_pos.le
      have hr5Le : (r5 : ℝ) / Q48R ≤ 1 := by
        have hq : (2 : ℝ) / Q48R ≤ 1 / 2 := by unfold Q48R Q48; norm_num
        have h5 : rR ^ 5 ≤ 1 / 2 := (pow_le_pow_left₀ hrR0 hrRLe 5).trans (by norm_num)
        linarith [(abs_le.mp hr5Err).2]
      have h2 : |((r5 : ℝ) / Q48R) * ((inv120_48N : ℝ) / Q48R) - rR ^ 5 / 120| ≤ 3 / Q48R := by
        have hsp : ((r5 : ℝ) / Q48R) * ((inv120_48N : ℝ) / Q48R) - rR ^ 5 / 120 =
            ((r5 : ℝ) / Q48R) * ((inv120_48N : ℝ) / Q48R - 1 / 120) + ((r5 : ℝ) / Q48R - rR ^ 5) * (1 / 120) := by ring
        rw [hsp]
        calc _ ≤ |((r5 : ℝ) / Q48R) * ((inv120_48N : ℝ) / Q48R - 1 / 120)| + |((r5 : ℝ) / Q48R - rR ^ 5) * (1 / 120)| := abs_add_le _ _
          _ = ((r5 : ℝ) / Q48R) * |(inv120_48N : ℝ) / Q48R - 1 / 120| + |(r5 : ℝ) / Q48R - rR ^ 5| * (1 / 120) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r5 : ℝ) / Q48R),
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 120)]
          _ ≤ 1 * (1 / Q48R) + (2 / Q48R) * (1 / 120) := add_le_add
              (mul_le_mul hr5Le hinv120 (abs_nonneg _) (by norm_num))
              (mul_le_mul_of_nonneg_right hr5Err (by norm_num))
          _ ≤ 3 / Q48R := by linarith [Q48R_pos]
      linarith [abs_sub_le (((Nat.shiftRight (Nat.mul r5 inv120_48N) 48 : Nat) : ℝ) / Q48R)
        (((r5 : ℝ) / Q48R) * ((inv120_48N : ℝ) / Q48R)) (rR ^ 5 / 120)]
    have hs0Cast : (cosSinPolyS0 r48 : ℝ) / Q48R = rR - ((Nat.shiftRight (Nat.mul r3 inv6_48N) 48 : Nat) : ℝ) / Q48R +
        ((Nat.shiftRight (Nat.mul r5 inv120_48N) 48 : Nat) : ℝ) / Q48R := by
      change ((r48 - Nat.shiftRight (Nat.mul r3 inv6_48N) 48 + Nat.shiftRight (Nat.mul r5 inv120_48N) 48 : Nat) : ℝ) / Q48R = _
      rw [Nat.cast_add, Nat.cast_sub hsubLe]; dsimp only [rR]; ring
    have hpoly : |(cosSinPolyS0 r48 : ℝ) / Q48R - (rR - rR ^ 3 / 6 + rR ^ 5 / 120)| ≤ 8 / Q48R := by
      rw [hs0Cast]
      have hsp : (rR - ((Nat.shiftRight (Nat.mul r3 inv6_48N) 48 : Nat) : ℝ) / Q48R +
          ((Nat.shiftRight (Nat.mul r5 inv120_48N) 48 : Nat) : ℝ) / Q48R) - (rR - rR ^ 3 / 6 + rR ^ 5 / 120) =
          -(((Nat.shiftRight (Nat.mul r3 inv6_48N) 48 : Nat) : ℝ) / Q48R - rR ^ 3 / 6) +
          (((Nat.shiftRight (Nat.mul r5 inv120_48N) 48 : Nat) : ℝ) / Q48R - rR ^ 5 / 120) := by ring
      rw [hsp]
      calc _ ≤ |-(((Nat.shiftRight (Nat.mul r3 inv6_48N) 48 : Nat) : ℝ) / Q48R - rR ^ 3 / 6)| +
                |((Nat.shiftRight (Nat.mul r5 inv120_48N) 48 : Nat) : ℝ) / Q48R - rR ^ 5 / 120| := abs_add_le _ _
        _ = |((Nat.shiftRight (Nat.mul r3 inv6_48N) 48 : Nat) : ℝ) / Q48R - rR ^ 3 / 6| +
            |((Nat.shiftRight (Nat.mul r5 inv120_48N) 48 : Nat) : ℝ) / Q48R - rR ^ 5 / 120| := by rw [abs_neg]
        _ ≤ 4 / Q48R + 4 / Q48R := add_le_add h3Err h5Err
        _ = 8 / Q48R := by ring
    have htay := sin_deg5_err hrR0 hrRLe; rw [abs_sub_comm] at htay
    linarith [abs_sub_le ((cosSinPolyS0 r48 : ℝ) / Q48R) (rR - rR ^ 3 / 6 + rR ^ 5 / 120) (Real.sin rR)]

private theorem cosSin_rot_spec {quad c0 s0 : Nat} {tab : CN48} {θj rR : ℝ}
    (hquadLt : quad < 4) (hrR0 : 0 ≤ rR) (hrRLe : rR ≤ 1 / 40)
    (htab : |((tab.re : ℝ) / Q48R) - Real.cos θj| ≤ 1 / Q48R ∧
            |((tab.im : ℝ) / Q48R) - Real.sin θj| ≤ 1 / Q48R)
    (hc0Err : |(c0 : ℝ) / Q48R - Real.cos rR| ≤ 198 / Q48R)
    (hs0Err : |(s0 : ℝ) / Q48R - Real.sin rR| ≤ 10 / Q48R) :
    let rePos := Nat.shiftRight (Nat.sub (Nat.add (Nat.mul tab.re c0) B48_Q48) (Nat.mul tab.im s0)) 48
    let imPos := Nat.add B48 (Nat.shiftRight (Nat.add (Nat.mul tab.im c0) (Nat.mul tab.re s0)) 48)
    let cs := cosSinQuad quad rePos imPos
    |n48Val cs.re - Real.cos ((θj + rR) + (quad : ℝ) * (Real.pi / 2))| ≤ 214 / Q48R ∧
    |n48Val cs.im - Real.sin ((θj + rR) + (quad : ℝ) * (Real.pi / 2))| ≤ 214 / Q48R := by
  intro rePos imPos cs
  have htabImLe : (tab.im : ℝ) / Q48R ≤ 1.001 := by
    have hq : (1 : ℝ) / Q48R ≤ 0.001 := by unfold Q48R Q48; norm_num
    linarith [(abs_le.mp htab.2).2, Real.sin_le_one θj]
  have hc0Le : (c0 : ℝ) / Q48R ≤ 1.001 := by
    have hq : (198 : ℝ) / Q48R ≤ 0.001 := by unfold Q48R Q48; norm_num
    linarith [(abs_le.mp hc0Err).2, Real.cos_le_one rR]
  have hs0Le : (s0 : ℝ) / Q48R ≤ 0.05 := by
    have hq : (10 : ℝ) / Q48R ≤ 0.01 := by unfold Q48R Q48; norm_num
    have hsin : Real.sin rR ≤ rR := Real.sin_le hrR0
    linarith [(abs_le.mp hs0Err).2]
  have hNoUnderRe : tab.im * s0 ≤ tab.re * c0 + B48_Q48 := by
    have h1 : (tab.im : ℝ) * (s0 : ℝ) ≤ (B48_Q48 : ℝ) := by
      have htabI : (tab.im : ℝ) ≤ 2 * Q48R := (div_le_iff₀ Q48R_pos).mp (htabImLe.trans (by norm_num))
      have hsI : (s0 : ℝ) ≤ Q48R := (div_le_one Q48R_pos).mp (hs0Le.trans (by norm_num))
      have hB : 2 * Q48R * Q48R ≤ (B48_Q48 : ℝ) := by unfold Q48R Q48 B48_Q48; norm_num
      exact (mul_le_mul htabI hsI (Nat.cast_nonneg _) (by positivity)).trans hB
    have hnat : tab.im * s0 ≤ B48_Q48 := by exact_mod_cast h1
    omega
  have hrePosErr : |n48Val rePos - Real.cos (θj + rR)| ≤ 214 / Q48R := by
    set num := Nat.sub (Nat.add (Nat.mul tab.re c0) B48_Q48) (Nat.mul tab.im s0)
    have hnum : (num : ℝ) = (tab.re : ℝ) * (c0 : ℝ) - (tab.im : ℝ) * (s0 : ℝ) + B48R * Q48R := by
      have hc := Nat.cast_sub (R := ℝ) hNoUnderRe
      have hcast : (num : ℝ) = ((tab.re * c0 + B48_Q48 : Nat) : ℝ) - ((tab.im * s0 : Nat) : ℝ) := by
        dsimp only [num]; simp only [nat_sub_eq, nat_add_eq, nat_mul_eq]; exact hc
      have hBQ : (B48_Q48 : ℝ) = B48R * Q48R := by unfold B48_Q48 B48R B48 Q48R Q48; norm_num
      rw [hcast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hBQ]; ring
    have hb := abs_nat_shiftRight_sub_le num 48
    have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by unfold Q48R Q48; norm_num
    rw [h48] at hb
    have h1 : |n48Val rePos - (((tab.re : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) - ((tab.im : ℝ) / Q48R) * ((s0 : ℝ) / Q48R))| ≤ 1 / Q48R := by
      have heq : n48Val rePos - (((tab.re : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) - ((tab.im : ℝ) / Q48R) * ((s0 : ℝ) / Q48R)) =
          (((Nat.shiftRight num 48 : Nat) : ℝ) - (num : ℝ) / Q48R) / Q48R := by
        unfold n48Val; dsimp only [rePos]; rw [hnum]; field_simp [Q48R_pos.ne']; ring
      rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hb Q48R_pos.le
    rw [Real.cos_add]
    have h2 : |(((tab.re : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) - ((tab.im : ℝ) / Q48R) * ((s0 : ℝ) / Q48R)) -
        (Real.cos θj * Real.cos rR - Real.sin θj * Real.sin rR)| ≤ 213 / Q48R := by
      have hsp : (((tab.re : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) - ((tab.im : ℝ) / Q48R) * ((s0 : ℝ) / Q48R)) -
          (Real.cos θj * Real.cos rR - Real.sin θj * Real.sin rR) =
          (((tab.re : ℝ) / Q48R - Real.cos θj) * ((c0 : ℝ) / Q48R) + Real.cos θj * ((c0 : ℝ) / Q48R - Real.cos rR)) -
          (((tab.im : ℝ) / Q48R - Real.sin θj) * ((s0 : ℝ) / Q48R) + Real.sin θj * ((s0 : ℝ) / Q48R - Real.sin rR)) := by ring
      rw [hsp]
      have hA : |((tab.re : ℝ) / Q48R - Real.cos θj) * ((c0 : ℝ) / Q48R)| ≤ 1.001 / Q48R := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (c0 : ℝ) / Q48R)]
        calc _ ≤ (1 / Q48R) * 1.001 := mul_le_mul htab.1 hc0Le (by positivity) (by positivity)
          _ = 1.001 / Q48R := by ring
      have hB : |Real.cos θj * ((c0 : ℝ) / Q48R - Real.cos rR)| ≤ 198 / Q48R := by
        rw [abs_mul]
        calc _ ≤ 1 * (198 / Q48R) := mul_le_mul (Real.abs_cos_le_one _) hc0Err (abs_nonneg _) (by norm_num)
          _ = 198 / Q48R := one_mul _
      have hC : |((tab.im : ℝ) / Q48R - Real.sin θj) * ((s0 : ℝ) / Q48R)| ≤ 0.05 / Q48R := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (s0 : ℝ) / Q48R)]
        calc _ ≤ (1 / Q48R) * 0.05 := mul_le_mul htab.2 hs0Le (by positivity) (by positivity)
          _ = 0.05 / Q48R := by ring
      have hD : |Real.sin θj * ((s0 : ℝ) / Q48R - Real.sin rR)| ≤ 10 / Q48R := by
        rw [abs_mul]
        calc _ ≤ 1 * (10 / Q48R) := mul_le_mul (Real.abs_sin_le_one _) hs0Err (abs_nonneg _) (by norm_num)
          _ = 10 / Q48R := one_mul _
      refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans ?_
      linarith [Q48R_pos]
    linarith [abs_sub_le (n48Val rePos)
      (((tab.re : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) - ((tab.im : ℝ) / Q48R) * ((s0 : ℝ) / Q48R))
      (Real.cos θj * Real.cos rR - Real.sin θj * Real.sin rR)]
  have himPosErr : |n48Val imPos - Real.sin (θj + rR)| ≤ 214 / Q48R := by
    set num := Nat.add (Nat.mul tab.im c0) (Nat.mul tab.re s0)
    have hb := abs_nat_shiftRight_sub_le num 48
    have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by unfold Q48R Q48; norm_num
    rw [h48] at hb
    have h1 : |n48Val imPos - (((tab.im : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) + ((tab.re : ℝ) / Q48R) * ((s0 : ℝ) / Q48R))| ≤ 1 / Q48R := by
      have hheq : n48Val imPos - (((tab.im : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) + ((tab.re : ℝ) / Q48R) * ((s0 : ℝ) / Q48R)) =
          (((Nat.shiftRight num 48 : Nat) : ℝ) - (num : ℝ) / Q48R) / Q48R := by
        unfold n48Val; dsimp only [imPos]
        have haddB : ((Nat.add B48 (Nat.shiftRight num 48) : Nat) : ℝ) = B48R + ((Nat.shiftRight num 48 : Nat) : ℝ) := by
          rw [nat_add_eq, Nat.cast_add]
        have hnumR : (num : ℝ) = (tab.im : ℝ) * (c0 : ℝ) + (tab.re : ℝ) * (s0 : ℝ) := by
          dsimp only [num]; simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul]
        rw [haddB, hnumR]; field_simp [Q48R_pos.ne']; ring
      rw [hheq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hb Q48R_pos.le
    rw [Real.sin_add]
    have h2 : |(((tab.im : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) + ((tab.re : ℝ) / Q48R) * ((s0 : ℝ) / Q48R)) -
        (Real.sin θj * Real.cos rR + Real.cos θj * Real.sin rR)| ≤ 213 / Q48R := by
      have hsp : (((tab.im : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) + ((tab.re : ℝ) / Q48R) * ((s0 : ℝ) / Q48R)) -
          (Real.sin θj * Real.cos rR + Real.cos θj * Real.sin rR) =
          (((tab.im : ℝ) / Q48R - Real.sin θj) * ((c0 : ℝ) / Q48R) + Real.sin θj * ((c0 : ℝ) / Q48R - Real.cos rR)) +
          (((tab.re : ℝ) / Q48R - Real.cos θj) * ((s0 : ℝ) / Q48R) + Real.cos θj * ((s0 : ℝ) / Q48R - Real.sin rR)) := by ring
      rw [hsp]
      have hA : |((tab.im : ℝ) / Q48R - Real.sin θj) * ((c0 : ℝ) / Q48R)| ≤ 1.001 / Q48R := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (c0 : ℝ) / Q48R)]
        calc _ ≤ (1 / Q48R) * 1.001 := mul_le_mul htab.2 hc0Le (by positivity) (by positivity)
          _ = 1.001 / Q48R := by ring
      have hB : |Real.sin θj * ((c0 : ℝ) / Q48R - Real.cos rR)| ≤ 198 / Q48R := by
        rw [abs_mul]
        calc _ ≤ 1 * (198 / Q48R) := mul_le_mul (Real.abs_sin_le_one _) hc0Err (abs_nonneg _) (by norm_num)
          _ = 198 / Q48R := one_mul _
      have hC : |((tab.re : ℝ) / Q48R - Real.cos θj) * ((s0 : ℝ) / Q48R)| ≤ 0.05 / Q48R := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (s0 : ℝ) / Q48R)]
        calc _ ≤ (1 / Q48R) * 0.05 := mul_le_mul htab.1 hs0Le (by positivity) (by positivity)
          _ = 0.05 / Q48R := by ring
      have hD : |Real.cos θj * ((s0 : ℝ) / Q48R - Real.sin rR)| ≤ 10 / Q48R := by
        rw [abs_mul]
        calc _ ≤ 1 * (10 / Q48R) := mul_le_mul (Real.abs_cos_le_one _) hs0Err (abs_nonneg _) (by norm_num)
          _ = 10 / Q48R := one_mul _
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans ?_
      linarith [Q48R_pos]
    linarith [abs_sub_le (n48Val imPos)
      (((tab.im : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) + ((tab.re : ℝ) / Q48R) * ((s0 : ℝ) / Q48R))
      (Real.sin θj * Real.cos rR + Real.cos θj * Real.sin rR)]
  have hrePosLe2 : rePos ≤ B48_2 := by
    have hq : (214 : ℝ) / Q48R ≤ 1 := by unfold Q48R Q48; norm_num
    have h1 : |n48Val rePos| ≤ 2 := by
      linarith [abs_sub_abs_le_abs_sub (n48Val rePos) (Real.cos (θj + rR)), Real.abs_cos_le_one (θj + rR)]
    exact (n48Val_in_B48_of_abs (by linarith)).2.trans (by unfold B48 B48_2; norm_num)
  have himPosLe2 : imPos ≤ B48_2 := by
    have hq : (214 : ℝ) / Q48R ≤ 1 := by unfold Q48R Q48; norm_num
    have h1 : |n48Val imPos| ≤ 2 := by
      linarith [abs_sub_abs_le_abs_sub (n48Val imPos) (Real.sin (θj + rR)), Real.abs_sin_le_one (θj + rR)]
    exact (n48Val_in_B48_of_abs (by linarith)).2.trans (by unfold B48 B48_2; norm_num)
  have hqCases : quad = 0 ∨ quad = 1 ∨ quad = 2 ∨ quad = 3 := by omega
  rcases hqCases with hq0 | hq1 | hq2 | hq3
  · simp only [cs, hq0, cosSinQuad, Nat.cast_zero, zero_mul, add_zero]
    exact ⟨hrePosErr, himPosErr⟩
  · simp only [cs, hq1, cosSinQuad, Nat.cast_one, one_mul, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    rw [n48Neg_val himPosLe2]
    exact ⟨by rw [show -n48Val imPos - -Real.sin (θj + rR) = -(n48Val imPos - Real.sin (θj + rR)) by ring, abs_neg]; exact himPosErr,
      hrePosErr⟩
  · simp only [cs, hq2, cosSinQuad, Nat.cast_ofNat, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi]
    rw [n48Neg_val hrePosLe2, n48Neg_val himPosLe2]
    exact ⟨by rw [show -n48Val rePos - -Real.cos (θj + rR) = -(n48Val rePos - Real.cos (θj + rR)) by ring, abs_neg]; exact hrePosErr,
      by rw [show -n48Val imPos - -Real.sin (θj + rR) = -(n48Val imPos - Real.sin (θj + rR)) by ring, abs_neg]; exact himPosErr⟩
  · simp only [cs, hq3, cosSinQuad, Nat.cast_ofNat]
    have h3C : Real.cos ((θj + rR) + 3 * (Real.pi / 2)) = Real.sin (θj + rR) := by
      rw [show (θj + rR) + 3 * (Real.pi / 2) = ((θj + rR) + Real.pi) + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.sin_add_pi, neg_neg]
    have h3S : Real.sin ((θj + rR) + 3 * (Real.pi / 2)) = -Real.cos (θj + rR) := by
      rw [show (θj + rR) + 3 * (Real.pi / 2) = ((θj + rR) + Real.pi) + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two, Real.cos_add_pi]
    rw [h3C, h3S, n48Neg_val hrePosLe2]
    exact ⟨himPosErr, by rw [show -n48Val rePos - -Real.cos (θj + rR) = -(n48Val rePos - Real.cos (θj + rR)) by ring, abs_neg]; exact hrePosErr⟩

private theorem cosSin_combine_spec {qAdj c0 s0 : Nat} {rR : ℝ}
    (hrR0 : 0 ≤ rR) (hrRLe : rR ≤ 1 / 40)
    (hc0Err : |(c0 : ℝ) / Q48R - Real.cos rR| ≤ 198 / Q48R)
    (hs0Err : |(s0 : ℝ) / Q48R - Real.sin rR| ≤ 10 / Q48R) :
    |n48Val (cosSinCombine qAdj c0 s0).re - Real.cos ((qAdj : ℝ) * (Real.pi / 128) + rR)| ≤ 214 / Q48R ∧
    |n48Val (cosSinCombine qAdj c0 s0).im - Real.sin ((qAdj : ℝ) * (Real.pi / 128) + rR)| ≤ 214 / Q48R := by
  set m256 := Nat.land qAdj 255
  set quad := Nat.shiftRight m256 6
  set j := Nat.land m256 63
  have hm256 : m256 = qAdj % 256 := by simpa [m256] using nat_land_mask qAdj 8
  have hjEq : j = m256 % 64 := by simpa [j] using nat_land_mask m256 6
  have hjLt : j < 64 := by rw [hjEq]; exact Nat.mod_lt _ (by decide)
  have hquadEq : quad = m256 / 64 := by dsimp only [quad]; rw [nat_shiftRight_div]; rfl
  have hquadLt : quad < 4 := by rw [hquadEq, hm256]; omega
  have hqDecomp : (qAdj : ℝ) * (Real.pi / 128) + rR =
      ((j : ℝ) * (Real.pi / 128) + rR) + (quad : ℝ) * (Real.pi / 2) + ((qAdj / 256 : Nat) : ℝ) * (2 * Real.pi) := by
    have hnat : qAdj = 256 * (qAdj / 256) + 64 * quad + j := by rw [hjEq, hquadEq, hm256]; omega
    have hR : (qAdj : ℝ) = 256 * ((qAdj / 256 : Nat) : ℝ) + 64 * (quad : ℝ) + (j : ℝ) := by exact_mod_cast hnat
    rw [hR]; ring
  rw [hqDecomp, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  exact cosSin_rot_spec hquadLt hrR0 hrRLe (verifiedQ96Consts.cs64 j hjLt) hc0Err hs0Err

private theorem cosSinQuad_eq (quad rePos imPos : Nat) :
    (match quad with
    | 0 => (⟨rePos, imPos⟩ : CN48)
    | 1 => ⟨n48Neg imPos, rePos⟩
    | 2 => ⟨n48Neg rePos, n48Neg imPos⟩
    | _ => ⟨imPos, n48Neg rePos⟩) = cosSinQuad quad rePos imPos := by
  rcases quad with _ | _ | _ | _ <;> rfl

private theorem cosSinPos48_eq (x96 : Nat) :
    let q := Nat.shiftRight (Nat.mul x96 invStepPi128_96N) 192
    let qAdj := if Nat.ble (Nat.mul q stepPi128_96N) x96 then q else Nat.sub q 1
    let r96 := Nat.sub x96 (Nat.mul qAdj stepPi128_96N)
    let r48 := Nat.shiftRight r96 48
    cosSinPos48 x96 = cosSinCombine qAdj (cosSinPolyC0 r48) (cosSinPolyS0 r48) := by
  intro q qAdj r96 r48
  unfold cosSinPos48 cosSinCombine
  exact cosSinQuad_eq _ _ _

theorem cosSinPos48_spec {x96 : Nat} (hx : x96 ≤ 2 ^ 140) :
    |n48Val (cosSinPos48 x96).re - Real.cos ((x96 : ℝ) / Q96R)| ≤ 224 / Q48R ∧
    |n48Val (cosSinPos48 x96).im - Real.sin ((x96 : ℝ) / Q96R)| ≤ 224 / Q48R := by
  have ⟨hrRLe, hAngDiff⟩ := cosSin_reduce_spec hx
  set q := Nat.shiftRight (Nat.mul x96 invStepPi128_96N) 192
  set qAdj := if Nat.ble (Nat.mul q stepPi128_96N) x96 then q else Nat.sub q 1
  set r96 := Nat.sub x96 (Nat.mul qAdj stepPi128_96N)
  set r48 := Nat.shiftRight r96 48
  have ⟨hc0, hs0⟩ := cosSin_poly_spec hrRLe
  have ⟨hre, him⟩ := cosSin_combine_spec (qAdj := qAdj) (by positivity : (0 : ℝ) ≤ (r48 : ℝ) / Q48R) hrRLe hc0 hs0
  have hLipC : |Real.cos ((x96 : ℝ) / Q96R) - Real.cos ((qAdj : ℝ) * (Real.pi / 128) + (r48 : ℝ) / Q48R)| ≤ 5 / Q48R :=
    (Real.abs_cos_sub_cos_le _ _).trans hAngDiff
  have hLipS : |Real.sin ((x96 : ℝ) / Q96R) - Real.sin ((qAdj : ℝ) * (Real.pi / 128) + (r48 : ℝ) / Q48R)| ≤ 5 / Q48R :=
    (Real.abs_sin_sub_sin_le _ _).trans hAngDiff
  rw [abs_sub_comm] at hLipC hLipS
  have hcsEq : cosSinPos48 x96 = cosSinCombine qAdj (cosSinPolyC0 r48) (cosSinPolyS0 r48) := cosSinPos48_eq x96
  rw [hcsEq]
  constructor
  · have htri := abs_sub_le (n48Val (cosSinCombine qAdj (cosSinPolyC0 r48) (cosSinPolyS0 r48)).re)
      (Real.cos ((qAdj : ℝ) * (Real.pi / 128) + (r48 : ℝ) / Q48R)) (Real.cos ((x96 : ℝ) / Q96R))
    linarith
  · have htri := abs_sub_le (n48Val (cosSinCombine qAdj (cosSinPolyC0 r48) (cosSinPolyS0 r48)).im)
      (Real.sin ((qAdj : ℝ) * (Real.pi / 128) + (r48 : ℝ) / Q48R)) (Real.sin ((x96 : ℝ) / Q96R))
    linarith

private theorem cosSinNeg48_re_eq (c : CN48) :
    (let cs := c; (⟨cs.re, n48Neg cs.im⟩ : CN48)).re = c.re := rfl

private theorem cosSinNeg48_im_eq (c : CN48) :
    (let cs := c; (⟨cs.re, n48Neg cs.im⟩ : CN48)).im = n48Neg c.im := rfl

theorem cosSinNeg48_spec {x96 : Nat} (hx : x96 ≤ 2 ^ 140) :
    |n48Val (cosSinNeg48 x96).re - Real.cos (-((x96 : ℝ) / Q96R))| ≤ 224 / Q48R ∧
    |n48Val (cosSinNeg48 x96).im - Real.sin (-((x96 : ℝ) / Q96R))| ≤ 224 / Q48R := by
  have h := cosSinPos48_spec hx
  have hle : (cosSinPos48 x96).im ≤ B48_2 := by
    have hq : (224 : ℝ) / Q48R ≤ 1 := by unfold Q48R Q48; norm_num
    have him : |n48Val (cosSinPos48 x96).im| ≤ 2 := by
      linarith only [abs_sub_abs_le_abs_sub (n48Val (cosSinPos48 x96).im) (Real.sin ((x96 : ℝ) / Q96R)),
        Real.abs_sin_le_one ((x96 : ℝ) / Q96R), h.2, hq]
    have hr := n48Val_in_B48_of_abs (by linarith only [him] : |n48Val (cosSinPos48 x96).im| ≤ 2048)
    exact hr.2.trans (by unfold B48 B48_2; decide)
  rw [Real.cos_neg, Real.sin_neg]
  unfold cosSinNeg48
  rw [cosSinNeg48_re_eq (cosSinPos48 x96), cosSinNeg48_im_eq (cosSinPos48 x96)]
  refine ⟨h.1, ?_⟩
  rw [n48Neg_val hle, show -n48Val (cosSinPos48 x96).im - -Real.sin ((x96 : ℝ) / Q96R) =
    -(n48Val (cosSinPos48 x96).im - Real.sin ((x96 : ℝ) / Q96R)) by ring, abs_neg]
  exact h.2

/-! ### 6. Pure-`Nat` `log1pInv96`, `log1pSigned96`, `arctan96Once`, and `correctionN48` -/


end Buthe.StageTwo.Opt.OSBridge
