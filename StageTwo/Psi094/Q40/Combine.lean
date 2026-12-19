import Psi094.Q40.Kernel
import Opt.OSFFTKroneckerQ40

namespace Psi094.Q40
open Complex Finset Native Enclosure Zeta.RiemannSiegel
open Buthe.StageTwo Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.StageTwo.Opt.OSKroneckerQ40 (Q40R Q40R_pos Q80R)
set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 0

/-- Soundness of `extractCombineOrders40`: combines `R` orders into the truncated Taylor sum of `headSumC`! -/
theorem extractCombineOrders_spec40 {shBits kBaBc2 wRe wIm zMag48 : Nat} {zNeg : Bool} {zR : ℝ}
    (hzSign : zR = if zNeg then -|zR| else |zR|)
    (hzLe : |zR| ≤ 1 / 2)
    (hzMag : |((zMag48 : ℝ) / Q48R) - (|zR|)| ≤ 1 / Q48R)
    (hzMagLe : (zMag48 : ℝ) / Q48R ≤ 1 / 2) :
    ∀ (chunks : List Nat) (r : Nat) (sNeg : Bool) (sMag accRe accIm : Nat)
      (orderSums : List (Nat × Nat))
      (targets : Nat → ℂ) (ordErrs : Nat → ℝ) (maxL1R : ℝ),
      r + chunks.length ≤ 8 →
      chunks.length = orderSums.length →
      0 ≤ maxL1R → maxL1R ≤ 1000 →
      (∀ i < chunks.length, 0 ≤ ordErrs (r + i)) →
      |n48Val accRe| ≤ 2048 * (1 - (1 / 2 : ℝ) ^ r) →
      |n48Val accIm| ≤ 2048 * (1 - (1 / 2 : ℝ) ^ r) →
      |(if sNeg then -((sMag : ℝ) / Q48R) else (sMag : ℝ) / Q48R) - zR ^ r / (Nat.factorial r : ℝ)| ≤
        4 * (r : ℝ) / Q48R →
      (sMag : ℝ) / Q48R ≤ 1.01 →
      (∀ (i : Nat) (hi : i < chunks.length) (hi2 : i < orderSums.length),
        let raw := Nat.land (Nat.shiftRight chunks[i] shBits) KRON40_MASK324
        let c := decodeSlotQ40 kBaBc2 (orderSums[i]).1 (orderSums[i]).2 wRe wIm raw
        ‖cn48Val c - targets (r + i)‖ ≤ ordErrs (r + i) ∧
        ‖cn48Val c‖ ≤ 1.01 * maxL1R + 2 / Q48R) →
      let out := extractCombineOrders40 shBits kBaBc2 wRe wIm zNeg zMag48 r sNeg sMag accRe accIm chunks orderSums
      ‖cn48Val out - (cn48Val ⟨accRe, accIm⟩ +
        ∑ i ∈ range chunks.length,
          ((-Complex.I * (zR : ℂ)) ^ (r + i) / (Nat.factorial (r + i) : ℂ)) * targets (r + i))‖ ≤
        ∑ i ∈ range chunks.length,
          ((|zR| ^ (r + i) / (Nat.factorial (r + i) : ℝ)) * ordErrs (r + i) +
            (4 * ((r + i : Nat) : ℝ) * (1.01 * maxL1R + 2 / Q48R) + 1.42) / Q48R) := by
  intro chunks
  induction chunks with
  | nil =>
    intro r sNeg sMag accRe accIm orderSums targets ordErrs maxL1R _ hlen _ _ _ _ _ _ _ _
    cases orderSums with
    | nil => simp [extractCombineOrders40]
    | cons _ _ => simp at hlen
  | cons ch chs ih =>
    intro r sNeg sMag accRe accIm orderSums targets ordErrs maxL1R hrLen hlen hL0 hL1000 hord0 haccR haccI hsErr hsMagLe hdec
    cases orderSums with
    | nil => simp at hlen
    | cons sPair ss =>
      rcases sPair with ⟨sR, sI⟩
      simp only [List.length_cons] at hrLen hlen
      unfold extractCombineOrders40; dsimp only
      set raw := Nat.land (Nat.shiftRight ch shBits) KRON40_MASK324
      set c := decodeSlotQ40 kBaBc2 sR sI wRe wIm raw
      set sB := if sNeg then Nat.sub B48 sMag else Nat.add B48 sMag
      set dRe := match Nat.land r 3 with
        | 0 => n48Mul sB c.re | 1 => n48Mul sB c.im
        | 2 => n48Neg (n48Mul sB c.re) | _ => n48Neg (n48Mul sB c.im)
      set dIm := match Nat.land r 3 with
        | 0 => n48Mul sB c.im | 1 => n48Neg (n48Mul sB c.re)
        | 2 => n48Neg (n48Mul sB c.im) | _ => n48Mul sB c.re
      set sMagNext := Nat.div (Nat.shiftRight (Nat.mul sMag zMag48) 48) (Nat.add r 1)
      set sNegNext := sNeg != zNeg
      have hdec0 := hdec 0 (by simp) (by simp)
      change ‖cn48Val c - targets (r + 0)‖ ≤ ordErrs (r + 0) ∧ ‖cn48Val c‖ ≤ 1.01 * maxL1R + 2 / Q48R at hdec0
      have ⟨hcErr0, hcNorm0⟩ := hdec0
      have hsMagLeB : sMag ≤ B48 := by
        have h1 : (sMag : ℝ) ≤ 2 * Q48R := (div_le_iff₀ Q48R_pos).mp (hsMagLe.trans (by norm_num))
        have h2 : sMag ≤ 2 * Q48 := by exact_mod_cast h1
        exact h2.trans (by unfold Q48 B48; decide)
      have hsBVal : n48Val sB = if sNeg then -((sMag : ℝ) / Q48R) else (sMag : ℝ) / Q48R := by
        dsimp only [sB]; cases sNeg
        · simp only [Bool.false_eq_true, ite_false]; unfold n48Val B48R; rw [nat_add_eq, Nat.cast_add]; ring
        · simp only [ite_true]; unfold n48Val B48R; rw [nat_sub_eq, Nat.cast_sub hsMagLeB]; ring
      have hcReLe : |n48Val c.re| ≤ 1011 := by
        have hq : (2 : ℝ) / Q48R ≤ 1 := by unfold Q48R Q48; norm_num
        have hre := Complex.abs_re_le_norm (cn48Val c)
        rw [cn48Val_re] at hre; linarith only [hre, hcNorm0, hL1000, hq]
      have hcImLe : |n48Val c.im| ≤ 1011 := by
        have hq : (2 : ℝ) / Q48R ≤ 1 := by unfold Q48R Q48; norm_num
        have him := Complex.abs_im_le_norm (cn48Val c)
        rw [cn48Val_im] at him; linarith only [him, hcNorm0, hL1000, hq]
      have hsBAbs : |n48Val sB| ≤ 1.01 := by
        rw [hsBVal]; cases sNeg
        · simp only [Bool.false_eq_true, ↓reduceIte, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (sMag : ℝ) / Q48R)]
          exact hsMagLe
        · simp only [↓reduceIte, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (sMag : ℝ) / Q48R)]
          exact hsMagLe
      have hpowLb : (1 / 128 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by
        have h1 : (1 / 2 : ℝ) ^ 7 ≤ (1 / 2 : ℝ) ^ r := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        norm_num at h1; exact h1
      have hsBGeo : |n48Val sB| ≤ 1.001 * (1 / 2 : ℝ) ^ r := by
        have hterm : |zR ^ r / (Nat.factorial r : ℝ)| ≤ (1 / 2 : ℝ) ^ r := by
          rw [abs_div, abs_pow, abs_of_nonneg (a := (Nat.factorial r : ℝ)) (Nat.cast_nonneg _)]
          have hf : (1 : ℝ) ≤ (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
          exact (div_le_self (by positivity) hf).trans (pow_le_pow_left₀ (abs_nonneg _) hzLe r)
        have hq : 4 * (r : ℝ) / Q48R ≤ 0.001 * (1 / 2 : ℝ) ^ r := by
          have hrR : (r : ℝ) ≤ 7 := by exact_mod_cast (show r ≤ 7 by omega)
          have h1 : 4 * (r : ℝ) / Q48R ≤ 28 / Q48R := div_le_div_of_nonneg_right (by linarith only [hrR]) Q48R_pos.le
          have h2 : (28 : ℝ) / Q48R ≤ 0.001 * (1 / 128) := by unfold Q48R Q48; norm_num
          linarith only [h1, h2, hpowLb]
        rw [hsBVal]
        linarith only [hterm, hq, hsErr,
          abs_sub_abs_le_abs_sub (if sNeg then -((sMag : ℝ) / Q48R) else (sMag : ℝ) / Q48R) (zR ^ r / (Nat.factorial r : ℝ))]
      have hmulR := n48Mul_approx (n48Mul_noUnder_of_abs (x := sB) (y := c.re)
        ((mul_le_mul hsBAbs hcReLe (abs_nonneg _) (by norm_num)).trans (by norm_num)))
      have hmulI := n48Mul_approx (n48Mul_noUnder_of_abs (x := sB) (y := c.im)
        ((mul_le_mul hsBAbs hcImLe (abs_nonneg _) (by norm_num)).trans (by norm_num)))
      have hmulRGeo : |n48Val (n48Mul sB c.re)| ≤ 1024 * (1 / 2 : ℝ) ^ r := by
        have hq : (1 : ℝ) / Q48R ≤ 1 * (1 / 2 : ℝ) ^ r := by
          have h128 : (1 : ℝ) / Q48R ≤ 1 / 128 := by unfold Q48R Q48; norm_num
          linarith only [h128, hpowLb]
        have hp : |n48Val sB * n48Val c.re| ≤ 1013 * (1 / 2 : ℝ) ^ r := by
          rw [abs_mul]
          calc |n48Val sB| * |n48Val c.re| ≤ (1.001 * (1 / 2 : ℝ) ^ r) * 1011 :=
                mul_le_mul hsBGeo hcReLe (abs_nonneg _) (by positivity)
            _ ≤ 1013 * (1 / 2 : ℝ) ^ r := by linarith only [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r by positivity]
        linarith only [hq, hp, hmulR, abs_sub_abs_le_abs_sub (n48Val (n48Mul sB c.re)) (n48Val sB * n48Val c.re)]
      have hmulIGeo : |n48Val (n48Mul sB c.im)| ≤ 1024 * (1 / 2 : ℝ) ^ r := by
        have hq : (1 : ℝ) / Q48R ≤ 1 * (1 / 2 : ℝ) ^ r := by
          have h128 : (1 : ℝ) / Q48R ≤ 1 / 128 := by unfold Q48R Q48; norm_num
          linarith only [h128, hpowLb]
        have hp : |n48Val sB * n48Val c.im| ≤ 1013 * (1 / 2 : ℝ) ^ r := by
          rw [abs_mul]
          calc |n48Val sB| * |n48Val c.im| ≤ (1.001 * (1 / 2 : ℝ) ^ r) * 1011 :=
                mul_le_mul hsBGeo hcImLe (abs_nonneg _) (by positivity)
            _ ≤ 1013 * (1 / 2 : ℝ) ^ r := by linarith only [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r by positivity]
        linarith only [hq, hp, hmulI, abs_sub_abs_le_abs_sub (n48Val (n48Mul sB c.im)) (n48Val sB * n48Val c.im)]
      have hpowLe1 : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hmulRLe2 : n48Mul sB c.re ≤ B48_2 :=
        (n48Val_in_B48_of_abs (by linarith only [hmulRGeo, hpowLe1])).2.trans (by unfold B48 B48_2; decide)
      have hmulILe2 : n48Mul sB c.im ≤ B48_2 :=
        (n48Val_in_B48_of_abs (by linarith only [hmulIGeo, hpowLe1])).2.trans (by unfold B48 B48_2; decide)
      have hmod4 : Nat.land r 3 = r % 4 := by simpa using nat_land_mask r 2
      have hmodCases : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
      have hmatch4Bound : ∀ (x0 x1 x2 x3 : Nat),
          |n48Val x0| ≤ 1024 * (1 / 2 : ℝ) ^ r → |n48Val x1| ≤ 1024 * (1 / 2 : ℝ) ^ r →
          |n48Val x2| ≤ 1024 * (1 / 2 : ℝ) ^ r → |n48Val x3| ≤ 1024 * (1 / 2 : ℝ) ^ r →
          |n48Val (match r % 4 with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3)| ≤ 1024 * (1 / 2 : ℝ) ^ r := by
        intro x0 x1 x2 x3 h0 h1 h2 h3
        rcases hmodCases with hm | hm | hm | hm <;> rw [hm]
        · exact h0
        · exact h1
        · exact h2
        · exact h3
      have hdRGeo : |n48Val dRe| ≤ 1024 * (1 / 2 : ℝ) ^ r := by
        dsimp only [dRe]; rw [hmod4]
        exact hmatch4Bound _ _ _ _ hmulRGeo hmulIGeo
          (by rw [n48Neg_val hmulRLe2, abs_neg]; exact hmulRGeo)
          (by rw [n48Neg_val hmulILe2, abs_neg]; exact hmulIGeo)
      have hdIGeo : |n48Val dIm| ≤ 1024 * (1 / 2 : ℝ) ^ r := by
        dsimp only [dIm]; rw [hmod4]
        exact hmatch4Bound _ _ _ _ hmulIGeo
          (by rw [n48Neg_val hmulRLe2, abs_neg]; exact hmulRGeo)
          (by rw [n48Neg_val hmulILe2, abs_neg]; exact hmulIGeo)
          hmulRGeo
      have hnegIpow : (-Complex.I) ^ r = match r % 4 with | 0 => 1 | 1 => -Complex.I | 2 => -1 | _ => Complex.I := by
        have hdiv := Nat.div_add_mod r 4
        have h4 : (-Complex.I) ^ 4 = 1 := by
          rw [show (4 : Nat) = 2 + 2 from rfl, pow_add, pow_two, neg_mul_neg, Complex.I_mul_I]; norm_num
        rw [← hdiv, pow_add, pow_mul, h4, one_pow, one_mul]
        have hlt : r % 4 < 4 := Nat.mod_lt r (by decide)
        interval_cases (r % 4) <;> simp [pow_succ]
      have hdErr : ‖cn48Val ⟨dRe, dIm⟩ - (-Complex.I) ^ r * ((n48Val sB : ℝ) : ℂ) * cn48Val c‖ ≤ 1.42 / Q48R := by
        have h1 : |n48Val dRe - ((-Complex.I) ^ r * ((n48Val sB : ℝ) : ℂ) * cn48Val c).re| ≤ 1 / Q48R ∧
            |n48Val dIm - ((-Complex.I) ^ r * ((n48Val sB : ℝ) : ℂ) * cn48Val c).im| ≤ 1 / Q48R := by
          have haux : ∀ (mr mi nmr nmi : Nat) (sR0 cR0 cI0 : ℝ),
              |n48Val mr - sR0 * cR0| ≤ 1 / Q48R →
              |n48Val mi - sR0 * cI0| ≤ 1 / Q48R →
              n48Val nmr = -n48Val mr →
              n48Val nmi = -n48Val mi →
              |n48Val (match r % 4 with | 0 => mr | 1 => mi | 2 => nmr | _ => nmi) -
                ((match r % 4 with | 0 => (1 : ℂ) | 1 => -Complex.I | 2 => -1 | _ => Complex.I) *
                  ((sR0 : ℝ) : ℂ) * (⟨cR0, cI0⟩ : ℂ)).re| ≤ 1 / Q48R ∧
              |n48Val (match r % 4 with | 0 => mi | 1 => nmr | 2 => nmi | _ => mr) -
                ((match r % 4 with | 0 => (1 : ℂ) | 1 => -Complex.I | 2 => -1 | _ => Complex.I) *
                  ((sR0 : ℝ) : ℂ) * (⟨cR0, cI0⟩ : ℂ)).im| ≤ 1 / Q48R := by
            intro mr mi nmr nmi sR0 cR0 cI0 hmr hmi hnmr hnmi
            rcases hmodCases with hm | hm | hm | hm <;> rw [hm]
            · simp only [one_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero, add_zero]
              exact ⟨hmr, hmi⟩
            · simp only [neg_mul, Complex.neg_re, Complex.neg_im, Complex.I_mul,
                Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero, add_zero, neg_zero, zero_sub, zero_add, neg_neg, hnmr]
              exact ⟨hmi, by rw [show -n48Val mr - -(sR0 * cR0) = -(n48Val mr - sR0 * cR0) by ring, abs_neg]; exact hmr⟩
            · simp only [neg_mul, one_mul, Complex.neg_re, Complex.neg_im,
                Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero, add_zero, neg_zero, zero_sub, zero_add, neg_neg, hnmr, hnmi]
              exact ⟨by rw [show -n48Val mr - -(sR0 * cR0) = -(n48Val mr - sR0 * cR0) by ring, abs_neg]; exact hmr,
                by rw [show -n48Val mi - -(sR0 * cI0) = -(n48Val mi - sR0 * cI0) by ring, abs_neg]; exact hmi⟩
            · simp only [Complex.I_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero, add_zero, neg_zero, zero_sub, zero_add, neg_neg, hnmi]
              exact ⟨by rw [show -n48Val mi - -(sR0 * cI0) = -(n48Val mi - sR0 * cI0) by ring, abs_neg]; exact hmi, hmr⟩
          dsimp only [dRe, dIm]; rw [hmod4, hnegIpow]
          exact haux (n48Mul sB c.re) (n48Mul sB c.im) (n48Neg (n48Mul sB c.re)) (n48Neg (n48Mul sB c.im))
            (n48Val sB) (n48Val c.re) (n48Val c.im) hmulR hmulI (n48Neg_val hmulRLe2) (n48Neg_val hmulILe2)
        exact (complex_norm_le_sqrt2_of_coords (ε := 1 / Q48R) (by positivity) h1.1 h1.2).trans_eq (mul_one_div 1.42 Q48R)
      have hterm0 : ‖cn48Val ⟨dRe, dIm⟩ - ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * targets r‖ ≤
          (|zR| ^ r / (Nat.factorial r : ℝ)) * ordErrs r + (4 * (r : ℝ) * (1.01 * maxL1R + 2 / Q48R) + 1.42) / Q48R := by
        have hfac : (-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ) =
            (-Complex.I) ^ r * ((zR ^ r / (Nat.factorial r : ℝ) : ℝ) : ℂ) := by
          rw [mul_pow]; push_cast; ring
        have hsp : (-Complex.I) ^ r * ((n48Val sB : ℝ) : ℂ) * cn48Val c -
            ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * targets r =
            (-Complex.I) ^ r * (((n48Val sB - zR ^ r / (Nat.factorial r : ℝ) : ℝ) : ℂ) * cn48Val c) +
            ((-Complex.I) ^ r * ((zR ^ r / (Nat.factorial r : ℝ) : ℝ) : ℂ)) * (cn48Val c - targets r) := by
          rw [hfac]; push_cast; ring
        have hni : ‖(-Complex.I) ^ r‖ = 1 := by simp [norm_pow]
        have hA : ‖(-Complex.I) ^ r * (((n48Val sB - zR ^ r / (Nat.factorial r : ℝ) : ℝ) : ℂ) * cn48Val c)‖ ≤
            (4 * (r : ℝ) / Q48R) * (1.01 * maxL1R + 2 / Q48R) := by
          rw [norm_mul, hni, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsBVal]
          exact mul_le_mul hsErr hcNorm0 (norm_nonneg _) (by positivity)
        have hB : ‖((-Complex.I) ^ r * ((zR ^ r / (Nat.factorial r : ℝ) : ℝ) : ℂ)) * (cn48Val c - targets r)‖ ≤
            (|zR| ^ r / (Nat.factorial r : ℝ)) * ordErrs r := by
          rw [norm_mul, norm_mul, hni, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow,
            abs_of_nonneg (a := (Nat.factorial r : ℝ)) (Nat.cast_nonneg _)]
          have hcErr0' : ‖cn48Val c - targets r‖ ≤ ordErrs r := by simpa only [Nat.add_zero] using hcErr0
          exact mul_le_mul_of_nonneg_left hcErr0' (by positivity)
        have hAB : ‖(-Complex.I) ^ r * ((n48Val sB : ℝ) : ℂ) * cn48Val c -
            ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * targets r‖ ≤
            (4 * (r : ℝ) / Q48R) * (1.01 * maxL1R + 2 / Q48R) + (|zR| ^ r / (Nat.factorial r : ℝ)) * ordErrs r := by
          rw [hsp]; exact (norm_add_le _ _).trans (add_le_add hA hB)
        calc ‖cn48Val ⟨dRe, dIm⟩ - ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * targets r‖
            ≤ ‖cn48Val ⟨dRe, dIm⟩ - (-Complex.I) ^ r * ((n48Val sB : ℝ) : ℂ) * cn48Val c‖ +
              ‖(-Complex.I) ^ r * ((n48Val sB : ℝ) : ℂ) * cn48Val c -
                ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * targets r‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ 1.42 / Q48R + ((4 * (r : ℝ) / Q48R) * (1.01 * maxL1R + 2 / Q48R) +
                (|zR| ^ r / (Nat.factorial r : ℝ)) * ordErrs r) := add_le_add hdErr hAB
          _ = (|zR| ^ r / (Nat.factorial r : ℝ)) * ordErrs r +
                (4 * (r : ℝ) * (1.01 * maxL1R + 2 / Q48R) + 1.42) / Q48R := by ring
      -- Exactness & geometric bound of `n48Add accRe dRe`, `n48Add accIm dIm`!
      have haccR2048 : |n48Val accRe| ≤ 2048 := by linarith only [haccR, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r by positivity]
      have haccI2048 : |n48Val accIm| ≤ 2048 := by linarith only [haccI, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r by positivity]
      have haddReEq : n48Val (n48Add accRe dRe) = n48Val accRe + n48Val dRe := by
        have h1 := (n48Val_in_B48_of_abs haccR2048).1
        have h2 := (n48Val_in_B48_of_abs (by linarith only [hdRGeo, hpowLe1] : |n48Val dRe| ≤ 2048)).1
        apply n48Add_val
        exact (by unfold B48; decide : B48 ≤ (B48 - 2 ^ 59) + (B48 - 2 ^ 59)).trans (Nat.add_le_add h1 h2)
      have haddImEq : n48Val (n48Add accIm dIm) = n48Val accIm + n48Val dIm := by
        have h1 := (n48Val_in_B48_of_abs haccI2048).1
        have h2 := (n48Val_in_B48_of_abs (by linarith only [hdIGeo, hpowLe1] : |n48Val dIm| ≤ 2048)).1
        apply n48Add_val
        exact (by unfold B48; decide : B48 ≤ (B48 - 2 ^ 59) + (B48 - 2 ^ 59)).trans (Nat.add_le_add h1 h2)
      have haccRNext : |n48Val (n48Add accRe dRe)| ≤ 2048 * (1 - (1 / 2 : ℝ) ^ (r + 1)) := by
        rw [haddReEq, pow_succ]
        linarith only [haccR, hdRGeo, abs_add_le (n48Val accRe) (n48Val dRe)]
      have haccINext : |n48Val (n48Add accIm dIm)| ≤ 2048 * (1 - (1 / 2 : ℝ) ^ (r + 1)) := by
        rw [haddImEq, pow_succ]
        linarith only [haccI, hdIGeo, abs_add_le (n48Val accIm) (n48Val dIm)]
      -- Step error of `sMagNext` and `sNegNext`:
      have hr1Pos : (0 : ℝ) < ((r + 1 : Nat) : ℝ) := by positivity
      have hr1Ge1 : (1 : ℝ) ≤ ((r + 1 : Nat) : ℝ) := by exact_mod_cast Nat.succ_pos r
      have hsMagNextLe : (sMagNext : ℝ) / Q48R ≤ 1.01 := by
        have h1 : (sMagNext : ℝ) ≤ ((Nat.shiftRight (Nat.mul sMag zMag48) 48 : Nat) : ℝ) / ((r + 1 : Nat) : ℝ) := by
          dsimp only [sMagNext]; rw [nat_add_eq, le_div_iff₀ hr1Pos]; exact_mod_cast Nat.div_mul_le_self _ _
        have h2 : ((Nat.shiftRight (Nat.mul sMag zMag48) 48 : Nat) : ℝ) ≤ (sMag : ℝ) * (zMag48 : ℝ) / Q48R := by
          have := (nat_shiftRight_bounds (Nat.mul sMag zMag48) 48).1
          rw [nat_mul_eq, Nat.cast_mul] at this
          simpa [show ((2 ^ 48 : Nat) : ℝ) = Q48R by unfold Q48R Q48; norm_num] using this
        have h3 : (sMagNext : ℝ) / Q48R ≤ ((sMag : ℝ) / Q48R) * ((zMag48 : ℝ) / Q48R) / ((r + 1 : Nat) : ℝ) := by
          calc (sMagNext : ℝ) / Q48R ≤ (((Nat.shiftRight (Nat.mul sMag zMag48) 48 : Nat) : ℝ) / ((r + 1 : Nat) : ℝ)) / Q48R :=
                div_le_div_of_nonneg_right h1 Q48R_pos.le
            _ ≤ (((sMag : ℝ) * (zMag48 : ℝ) / Q48R) / ((r + 1 : Nat) : ℝ)) / Q48R :=
                div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h2 hr1Pos.le) Q48R_pos.le
            _ = ((sMag : ℝ) / Q48R) * ((zMag48 : ℝ) / Q48R) / ((r + 1 : Nat) : ℝ) := by ring
        calc (sMagNext : ℝ) / Q48R ≤ ((sMag : ℝ) / Q48R) * ((zMag48 : ℝ) / Q48R) / ((r + 1 : Nat) : ℝ) := h3
          _ ≤ (1.01 * (1 / 2)) / 1 := div_le_div₀ (by positivity)
              (mul_le_mul hsMagLe hzMagLe (by positivity) (by norm_num)) (by norm_num) hr1Ge1
          _ ≤ 1.01 := by norm_num
      have hsNextErr : |(if sNegNext then -((sMagNext : ℝ) / Q48R) else (sMagNext : ℝ) / Q48R) -
          zR ^ (r + 1) / (Nat.factorial (r + 1) : ℝ)| ≤ 4 * ((r + 1 : Nat) : ℝ) / Q48R := by
        have hmagStep : |(sMagNext : ℝ) / Q48R - ((sMag : ℝ) / Q48R) * ((zMag48 : ℝ) / Q48R) / ((r + 1 : Nat) : ℝ)| ≤ 2 / Q48R := by
          have hd1 := abs_nat_div_sub_le (Nat.shiftRight (Nat.mul sMag zMag48) 48) (r + 1) (Nat.succ_pos r)
          have hs1 := abs_nat_shiftRight_sub_le (Nat.mul sMag zMag48) 48
          have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by unfold Q48R Q48; norm_num
          rw [h48, nat_mul_eq, Nat.cast_mul] at hs1
          have hA : |(sMagNext : ℝ) / Q48R - ((Nat.shiftRight (Nat.mul sMag zMag48) 48 : Nat) : ℝ) / ((r + 1 : Nat) : ℝ) / Q48R| ≤ 1 / Q48R := by
            rw [← sub_div, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hd1 Q48R_pos.le
          have hB : |((Nat.shiftRight (Nat.mul sMag zMag48) 48 : Nat) : ℝ) / ((r + 1 : Nat) : ℝ) / Q48R -
              ((sMag : ℝ) / Q48R) * ((zMag48 : ℝ) / Q48R) / ((r + 1 : Nat) : ℝ)| ≤ 1 / Q48R := by
            have heq : ((Nat.shiftRight (Nat.mul sMag zMag48) 48 : Nat) : ℝ) / ((r + 1 : Nat) : ℝ) / Q48R -
                ((sMag : ℝ) / Q48R) * ((zMag48 : ℝ) / Q48R) / ((r + 1 : Nat) : ℝ) =
                (((Nat.shiftRight (Nat.mul sMag zMag48) 48 : Nat) : ℝ) - (sMag : ℝ) * (zMag48 : ℝ) / Q48R) /
                  (((r + 1 : Nat) : ℝ) * Q48R) := by field_simp [Q48R_pos.ne', hr1Pos.ne']
            rw [heq, abs_div, abs_of_pos (mul_pos hr1Pos Q48R_pos)]
            calc _ ≤ 1 / (((r + 1 : Nat) : ℝ) * Q48R) := div_le_div_of_nonneg_right hs1 (mul_pos hr1Pos Q48R_pos).le
              _ ≤ 1 / (1 * Q48R) := div_le_div_of_nonneg_left (by norm_num) (by linarith [Q48R_pos]) (mul_le_mul_of_nonneg_right hr1Ge1 Q48R_pos.le)
              _ = 1 / Q48R := by rw [one_mul]
          linarith only [hA, hB, abs_sub_le ((sMagNext : ℝ) / Q48R)
            (((Nat.shiftRight (Nat.mul sMag zMag48) 48 : Nat) : ℝ) / ((r + 1 : Nat) : ℝ) / Q48R)
            (((sMag : ℝ) / Q48R) * ((zMag48 : ℝ) / Q48R) / ((r + 1 : Nat) : ℝ))]
        set sSign : ℝ := if sNeg then -1 else 1
        set zSign : ℝ := if zNeg then -1 else 1
        have hsSignEq : sSign * zSign = if sNegNext then -1 else 1 := by
          dsimp only [sSign, zSign, sNegNext]; cases sNeg <;> cases zNeg <;> norm_num
        have hcurEq : (if sNeg then -((sMag : ℝ) / Q48R) else (sMag : ℝ) / Q48R) = sSign * ((sMag : ℝ) / Q48R) := by
          dsimp only [sSign]; cases sNeg <;> simp
        have hnextEq : (if sNegNext then -((sMagNext : ℝ) / Q48R) else (sMagNext : ℝ) / Q48R) =
            (sSign * zSign) * ((sMagNext : ℝ) / Q48R) := by
          rw [hsSignEq]; cases sNegNext <;> simp
        have hzSignEq : zR = zSign * |zR| := by dsimp only [zSign]; rw [hzSign]; cases zNeg <;> simp
        have hfact : zR ^ (r + 1) / (Nat.factorial (r + 1) : ℝ) =
            (zR ^ r / (Nat.factorial r : ℝ)) * zR / ((r + 1 : Nat) : ℝ) := by
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
        have hsp : (sSign * zSign) * ((sMagNext : ℝ) / Q48R) - zR ^ (r + 1) / (Nat.factorial (r + 1) : ℝ) =
            (sSign * zSign) * ((sMagNext : ℝ) / Q48R - ((sMag : ℝ) / Q48R) * ((zMag48 : ℝ) / Q48R) / ((r + 1 : Nat) : ℝ)) +
            (sSign * ((sMag : ℝ) / Q48R)) * (zSign * ((zMag48 : ℝ) / Q48R - |zR|)) / ((r + 1 : Nat) : ℝ) +
            (sSign * ((sMag : ℝ) / Q48R) - zR ^ r / (Nat.factorial r : ℝ)) * (zR / ((r + 1 : Nat) : ℝ)) := by
          have h1 : zSign * ((zMag48 : ℝ) / Q48R - |zR|) = zSign * ((zMag48 : ℝ) / Q48R) - zR := by
            rw [mul_sub, ← hzSignEq]
          rw [hfact, h1]; ring
        have hsSignAbs : |sSign| = 1 := by dsimp only [sSign]; cases sNeg <;> norm_num
        have hzSignAbs : |zSign| = 1 := by dsimp only [zSign]; cases zNeg <;> norm_num
        rw [hnextEq, hsp]
        have h1 : |(sSign * zSign) * ((sMagNext : ℝ) / Q48R - ((sMag : ℝ) / Q48R) * ((zMag48 : ℝ) / Q48R) / ((r + 1 : Nat) : ℝ))| ≤ 2 / Q48R := by
          rw [abs_mul, abs_mul, hsSignAbs, hzSignAbs, one_mul, one_mul]; exact hmagStep
        have h2 : |(sSign * ((sMag : ℝ) / Q48R)) * (zSign * ((zMag48 : ℝ) / Q48R - |zR|)) / ((r + 1 : Nat) : ℝ)| ≤ 1.01 / Q48R := by
          rw [abs_div, abs_mul, abs_mul, abs_mul, hsSignAbs, hzSignAbs, one_mul, one_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (sMag : ℝ) / Q48R), abs_of_pos hr1Pos]
          calc _ ≤ (1.01 * (1 / Q48R)) / 1 := div_le_div₀ (by positivity)
                (mul_le_mul hsMagLe hzMag (abs_nonneg _) (by norm_num)) (by norm_num) hr1Ge1
            _ = 1.01 / Q48R := by ring
        have h3 : |(sSign * ((sMag : ℝ) / Q48R) - zR ^ r / (Nat.factorial r : ℝ)) * (zR / ((r + 1 : Nat) : ℝ))| ≤
            2 * (r : ℝ) / Q48R := by
          rw [abs_mul, abs_div, abs_of_pos hr1Pos, ← hcurEq]
          have hzDiv : |zR| / ((r + 1 : Nat) : ℝ) ≤ 1 / 2 := (div_le_self (abs_nonneg _) hr1Ge1).trans hzLe
          calc _ ≤ (4 * (r : ℝ) / Q48R) * (1 / 2) := mul_le_mul hsErr hzDiv (by positivity) (by positivity)
            _ = 2 * (r : ℝ) / Q48R := by ring
        refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
        have h4 : 2 / Q48R + 1.01 / Q48R + 2 * (r : ℝ) / Q48R ≤ 4 * ((r + 1 : Nat) : ℝ) / Q48R := by
          rw [← add_div, ← add_div]; refine div_le_div_of_nonneg_right ?_ Q48R_pos.le; push_cast; linarith
        linarith
      -- Apply induction hypothesis on `chs`!
      simp only [List.length_cons] at hord0 hdec
      have hih := ih (Nat.add r 1) sNegNext sMagNext (n48Add accRe dRe) (n48Add accIm dIm) ss targets ordErrs maxL1R
        (by rw [nat_add_eq]; omega) (by omega) hL0 hL1000
        (fun i hi => by rw [nat_add_eq, show r + 1 + i = r + (i + 1) by omega]; exact hord0 (i + 1) (by omega))
        haccRNext haccINext hsNextErr hsMagNextLe
        (fun i hi hi2 => by
          have := hdec (i + 1) (by omega) (by omega)
          simpa [nat_add_eq, show r + 1 + i = r + (i + 1) by omega] using this)
      -- Combine step 0 and tail `hih`!
      have haccEq : cn48Val ⟨n48Add accRe dRe, n48Add accIm dIm⟩ = cn48Val ⟨accRe, accIm⟩ + cn48Val ⟨dRe, dIm⟩ := by
        apply Complex.ext <;> simp [haddReEq, haddImEq]
      rw [haccEq] at hih
      simp only [List.length_cons]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hrewT : ∀ i, r + (i + 1) = Nat.add r 1 + i := fun i => by rw [nat_add_eq]; omega
      simp_rw [hrewT]
      calc ‖cn48Val (extractCombineOrders40 shBits kBaBc2 wRe wIm zNeg zMag48 (Nat.add r 1) sNegNext sMagNext
                (n48Add accRe dRe) (n48Add accIm dIm) chs ss) -
              (cn48Val ⟨accRe, accIm⟩ +
                ((∑ i ∈ range chs.length, ((-Complex.I * (zR : ℂ)) ^ (Nat.add r 1 + i) / (Nat.factorial (Nat.add r 1 + i) : ℂ)) * targets (Nat.add r 1 + i)) +
                  ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * targets r))‖
          = ‖(cn48Val (extractCombineOrders40 shBits kBaBc2 wRe wIm zNeg zMag48 (Nat.add r 1) sNegNext sMagNext
                (n48Add accRe dRe) (n48Add accIm dIm) chs ss) -
                (cn48Val ⟨accRe, accIm⟩ + cn48Val ⟨dRe, dIm⟩ +
                  ∑ i ∈ range chs.length, ((-Complex.I * (zR : ℂ)) ^ (Nat.add r 1 + i) / (Nat.factorial (Nat.add r 1 + i) : ℂ)) * targets (Nat.add r 1 + i))) +
              (cn48Val ⟨dRe, dIm⟩ - ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * targets r)‖ := by
              congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add hih hterm0)


#print axioms extractCombineOrders_spec40

end Psi094.Q40
