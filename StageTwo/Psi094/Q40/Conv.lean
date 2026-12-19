import Psi094.Q40.Order
import Psi094.Q40.Chirp

namespace Psi094.Q40
open Complex Finset Native Enclosure Zeta.RiemannSiegel
open Buthe.StageTwo Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.StageTwo.Opt.OSKroneckerQ40 (Q40R Q40R_pos Q80R)
set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 0

/-- Exact algebraic + analytic specification of ONE finalized convolution order `finalizeOrder40`! -/
theorem finalizeOrder_spec40 {tcR halfDuR betaR hR_step : ℝ} {K M cIdx r pConv : Nat}
    {cRe cIm : Nat → Nat} {bins : Nat → Finset Nat} {st : OrderPackState40} {slotInChunk : Nat}
    (hK1 : 1 ≤ K) (hKLe : K ≤ 65536) (hM1 : 1 ≤ M) (hMLe : M ≤ 65536)
    (hcIdx : cIdx < M)
    (hduAlpha : |2 * betaR - (2 * halfDuR) * hR_step| ≤ 2 / Q96R)
    (hpConv : pConv = ∑ j ∈ range (K + M - 1), (cRe j + cIm j * 2 ^ 108) * (2 ^ 324) ^ j)
    (hcBound : ∀ j < K + M - 1, cRe j ≤ KRON40_BC2 ∧ cIm j ≤ KRON40_BC2)
    (hcErr : ∀ j < K + M - 1,
      ‖cRealOf (cRe j) (cIm j) - expI (betaR * (((j : ℤ) - ((cIdx + K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2)‖ ≤ 2.67 / Q40R)
    (hst : st.Good tcR halfDuR betaR r K slotInChunk bins)
    (hl1Le : st.l1A ≤ Nat.shiftLeft 1000 40)
    (hbinSumLe : ∑ k ∈ range K, ‖binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ ≤ 580) :
    let o := finalizeOrder40 K pConv (!Nat.beq slotInChunk 0) st
    o.l1A = st.l1A ∧
    o.sumARe = st.sumARe ∧ o.sumAIm = st.sumAIm ∧
    ∀ m < M,
      let slot := m + (K - 1)
      let raw264 := Nat.land (Nat.shiftRight o.bigProd (slot * KRON40_SLOT)) KRON40_MASK324
      let wRe := ∑ k ∈ range K, cRe (slot - k)
      let wIm := ∑ k ∈ range K, cIm (slot - k)
      let kBaBc2 := Nat.mul (Nat.mul (Nat.mul 2 K) KRON40_BA) KRON40_BC
      let dec := decodeSlotQ40 kBaBc2 o.sumARe o.sumAIm wRe wIm raw264
      let target := expI (betaR * (((m : ℤ) - (cIdx : ℤ) : ℤ) : ℝ) ^ 2) *
        ∑ k ∈ range K, expI (-(((m : ℤ) - (cIdx : ℤ) : ℤ) : ℝ) * (k : ℝ) * ((2 * halfDuR) * hR_step)) *
          binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r
      ‖cn48Val dec - target‖ ≤ (o.convErr48 : ℝ) / Q48R + ∑ k ∈ range K, binSieveErr tcR (bins k) ∧
      ‖cn48Val dec‖ ≤ 1.01 * ((o.l1A : ℝ) / Q40R) + 2 / Q48R := by
  intro o
  have h40 := Q40R_pos
  obtain ⟨aRe, aIm, haB, hsR, hsI, hl1, hpkA, haErr⟩ := orderPackState_finish_good hKLe hst
  refine ⟨rfl, rfl, rfl, fun m hm => ?_⟩
  intro slot raw264 wRe wIm kBaBc2 dec target
  have hslotLt : slot < K + M - 1 := by omega
  have hslotGe : K - 1 ≤ slot := by omega
  have hL1Sum : ∑ k ∈ range K, ‖aRealOf (aRe k) (aIm k)‖ ≤ (st.l1A : ℝ) / Q40R := by
    rw [hl1, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := Complex.norm_le_abs_re_add_abs_im (aRealOf (aRe k) (aIm k))
    have hre : |(aRealOf (aRe k) (aIm k)).re| =
        ((if Nat.ble KRON40_BA (aRe k) then Nat.sub (aRe k) KRON40_BA else Nat.sub KRON40_BA (aRe k) : Nat) : ℝ) / Q40R := by
      dsimp only [aRealOf]; rw [abs_div, abs_of_pos Q40R_pos]
      by_cases hle : KRON40_BA ≤ aRe k
      · have hb : Nat.ble KRON40_BA (aRe k) = true := Nat.ble_eq.mpr hle
        rw [hb, if_pos rfl, nat_sub_eq, Nat.cast_sub hle]
        rw [abs_of_nonneg (by linarith [show (KRON40_BA : ℝ) ≤ (aRe k : ℝ) by exact_mod_cast hle])]
      · have hb : Nat.ble KRON40_BA (aRe k) = false := Bool.eq_false_iff.mpr fun hc => hle (Nat.le_of_ble_eq_true hc)
        have hlt : aRe k < KRON40_BA := Nat.lt_of_not_le hle
        rw [hb, if_neg (by decide), nat_sub_eq, Nat.cast_sub hlt.le]
        rw [abs_of_neg (by linarith [show (aRe k : ℝ) < (KRON40_BA : ℝ) by exact_mod_cast hlt])]; ring
    have him : |(aRealOf (aRe k) (aIm k)).im| =
        ((if Nat.ble KRON40_BA (aIm k) then Nat.sub (aIm k) KRON40_BA else Nat.sub KRON40_BA (aIm k) : Nat) : ℝ) / Q40R := by
      dsimp only [aRealOf]; rw [abs_div, abs_of_pos Q40R_pos]
      by_cases hle : KRON40_BA ≤ aIm k
      · have hb : Nat.ble KRON40_BA (aIm k) = true := Nat.ble_eq.mpr hle
        rw [hb, if_pos rfl, nat_sub_eq, Nat.cast_sub hle]
        rw [abs_of_nonneg (by linarith [show (KRON40_BA : ℝ) ≤ (aIm k : ℝ) by exact_mod_cast hle])]
      · have hb : Nat.ble KRON40_BA (aIm k) = false := Bool.eq_false_iff.mpr fun hc => hle (Nat.le_of_ble_eq_true hc)
        have hlt : aIm k < KRON40_BA := Nat.lt_of_not_le hle
        rw [hb, if_neg (by decide), nat_sub_eq, Nat.cast_sub hlt.le]
        rw [abs_of_neg (by linarith [show (aIm k : ℝ) < (KRON40_BA : ℝ) by exact_mod_cast hlt])]; ring
    rw [hre, him, ← add_div] at h1; exact_mod_cast h1
  have hl1R : (st.l1A : ℝ) / Q40R ≤ 1000 := by
    have h1 : (st.l1A : ℝ) ≤ 1000 * Q40R := by
      have : st.l1A ≤ 1000 * 2 ^ 40 := by simpa [nat_shiftLeft_mul] using hl1Le
      unfold Q40R; exact_mod_cast this
    exact (div_le_iff₀ Q40R_pos).mpr h1
  have hconv := slot_spec hK1 hKLe hm
    (fun k hk => (haB k hk).1) (fun k hk => (haB k hk).2)
    (fun j hj => (hcBound j hj).1) (fun j hj => (hcBound j hj).2)
  have hsEq : m + K - 1 = slot := by clear hpkA hpConv hconv; omega
  have hrawEq : Nat.land (Nat.shiftRight
      (Nat.mul (∑ k ∈ range K, (aRe k + aIm k * 2 ^ 108) * (2 ^ 324) ^ k)
        (∑ j ∈ range (K + M - 1), (cRe j + cIm j * 2 ^ 108) * (2 ^ 324) ^ j))
      ((m + K - 1) * 324)) KRON40_MASK324 = raw264 := by
    dsimp only [raw264, o, finalizeOrder40, KRON40_SLOT]; rw [← hpkA, ← hpConv, hsEq]
    unfold OrderPackState40.finish; rfl
  dsimp only at hconv
  rw [hrawEq, hsEq] at hconv
  set exactC : ℂ := ∑ k ∈ range K, aRealOf (aRe k) (aIm k) * cRealOf (cRe (slot - k)) (cIm (slot - k))
  have hcNorm : ∀ k < K, ‖cRealOf (cRe (slot - k)) (cIm (slot - k))‖ ≤ 1.01 := by
    intro k hk
    have hlt : slot - k < K + M - 1 := by omega
    have hce := hcErr (slot - k) hlt
    have hq : (2.67 : ℝ) / Q40R ≤ 0.01 := by unfold Q40R; norm_num
    have := norm_sub_norm_le (cRealOf (cRe (slot - k)) (cIm (slot - k)))
      (expI (betaR * ((((slot - k : Nat) : ℤ) - ((cIdx + K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2))
    rw [norm_expI] at this; linarith
  have hexNorm : ‖exactC‖ ≤ 1.01 * ((st.l1A : ℝ) / Q40R) := by
    calc ‖exactC‖ ≤ ∑ k ∈ range K, ‖aRealOf (aRe k) (aIm k) * cRealOf (cRe (slot - k)) (cIm (slot - k))‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ range K, ‖aRealOf (aRe k) (aIm k)‖ * ‖cRealOf (cRe (slot - k)) (cIm (slot - k))‖ := by
          refine Finset.sum_congr rfl fun k _ => norm_mul _ _
      _ ≤ ∑ k ∈ range K, ‖aRealOf (aRe k) (aIm k)‖ * 1.01 :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hcNorm k (Finset.mem_range.mp hk)) (norm_nonneg _)
      _ = 1.01 * ∑ k ∈ range K, ‖aRealOf (aRe k) (aIm k)‖ := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ 1.01 * ((st.l1A : ℝ) / Q40R) := mul_le_mul_of_nonneg_left hL1Sum (by norm_num)

  have hdecErr : ‖cn48Val dec - exactC‖ ≤ 1.42 / Q48R := by
    have hBnd : |exactC.re| ≤ 2048 ∧ |exactC.im| ≤ 2048 :=
      ⟨(Complex.abs_re_le_norm exactC).trans (by linarith),
       (Complex.abs_im_le_norm exactC).trans (by linarith)⟩
    exact Buthe.StageTwo.Opt.OSKroneckerQ40.decodeSlotCN48Q40_spec
      (aRe := aRe) (aIm := aIm) (cRe := fun k => cRe (slot-k)) (cIm := fun k => cIm (slot-k))
      (raw324 := raw264) hsR hsI (show wRe = _ from rfl) (show wIm = _ from rfl)
      hconv.1 hconv.2.1 hconv.2.2 hBnd
  have hdecNorm : ‖cn48Val dec‖ ≤ 1.01 * ((o.l1A : ℝ) / Q40R) + 2 / Q48R := by
    have hl1Eq : o.l1A = st.l1A := rfl
    rw [hl1Eq]
    have := norm_sub_norm_le (cn48Val dec) exactC
    have h142 : (1.42 : ℝ) / Q48R ≤ 2 / Q48R := div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    linarith
  refine ⟨?_, hdecNorm⟩
  set midC : ℂ := ∑ k ∈ range K, expI (-betaR * (k : ℝ) ^ 2 + betaR * ((((slot - k : Nat) : ℤ) - ((cIdx + K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2) *
    binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r
  have hexMid : ‖exactC - midC‖ ≤
      3.93 * ((st.l1A : ℝ) / Q40R) / Q40R + 1.45 * (K : ℝ) / Q40R + ∑ k ∈ range K, binSieveErr tcR (bins k) := by
    dsimp only [exactC, midC]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ range K,
        ‖aRealOf (aRe k) (aIm k) * cRealOf (cRe (slot - k)) (cIm (slot - k)) -
          expI (-betaR * (k : ℝ) ^ 2 + betaR * ((((slot - k : Nat) : ℤ) - ((cIdx + K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2) *
            binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ ≤
        3.93 * ‖aRealOf (aRe k) (aIm k)‖ / Q40R + 1.45 / Q40R + binSieveErr tcR (bins k) := by
      intro k hk
      have hkLt : k < K := Finset.mem_range.mp hk
      set φ := betaR * ((((slot - k : Nat) : ℤ) - ((cIdx + K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2
      have hsp : aRealOf (aRe k) (aIm k) * cRealOf (cRe (slot - k)) (cIm (slot - k)) -
          expI (-betaR * (k : ℝ) ^ 2 + φ) * binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r =
          aRealOf (aRe k) (aIm k) * (cRealOf (cRe (slot - k)) (cIm (slot - k)) - expI φ) +
          (aRealOf (aRe k) (aIm k) - expI (-betaR * (k : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r) * expI φ := by
        rw [expI_add]; ring
      rw [hsp]
      have hA : ‖aRealOf (aRe k) (aIm k) * (cRealOf (cRe (slot - k)) (cIm (slot - k)) - expI φ)‖ ≤
          ‖aRealOf (aRe k) (aIm k)‖ * (2.67 / Q40R) := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hcErr (slot - k) (by omega)) (norm_nonneg _)
      have hB : ‖(aRealOf (aRe k) (aIm k) - expI (-betaR * (k : ℝ) ^ 2) *
            binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r) * expI φ‖ ≤
          ‖aRealOf (aRe k) (aIm k)‖ * (1.26 / Q40R) + 1.45 / Q40R + binSieveErr tcR (bins k) := by
        rw [norm_mul, norm_expI, mul_one]; exact haErr k hkLt
      have htri := (norm_add_le _ _).trans (add_le_add hA hB)
      have h669 : ‖aRealOf (aRe k) (aIm k)‖ * (2.67 / Q40R) + ‖aRealOf (aRe k) (aIm k)‖ * (1.26 / Q40R) =
          3.93 * ‖aRealOf (aRe k) (aIm k)‖ / Q40R := by ring
      linarith
    calc _ ≤ ∑ k ∈ range K, (3.93 * ‖aRealOf (aRe k) (aIm k)‖ / Q40R + 1.45 / Q40R + binSieveErr tcR (bins k)) :=
          Finset.sum_le_sum hterm
      _ = 3.93 * (∑ k ∈ range K, ‖aRealOf (aRe k) (aIm k)‖) / Q40R + 1.45 * (K : ℝ) / Q40R +
            ∑ k ∈ range K, binSieveErr tcR (bins k) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.sum_div, ← Finset.mul_sum]; ring
      _ ≤ 3.93 * ((st.l1A : ℝ) / Q40R) / Q40R + 1.45 * (K : ℝ) / Q40R + ∑ k ∈ range K, binSieveErr tcR (bins k) := by
          gcongr
  have hmidTar : ‖midC - target‖ ≤ 100 / Q48R := by
    have hmidEq : midC = expI (betaR * (((m : ℤ) - (cIdx : ℤ) : ℤ) : ℝ) ^ 2) *
        ∑ k ∈ range K, expI (-(((m : ℤ) - (cIdx : ℤ) : ℤ) : ℝ) * (k : ℝ) * (2 * betaR)) *
          binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r := by
      dsimp only [midC]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkLt : k < K := Finset.mem_range.mp hk
      conv_rhs => rw [← mul_assoc, ← expI_add]
      congr 2
      have hcast : ((((slot - k : Nat) : ℤ) - ((cIdx + K - 1 : Nat) : ℤ) : ℤ) : ℝ) =
          (((m : ℤ) - (cIdx : ℤ) : ℤ) : ℝ) - (k : ℝ) := by
        have h1 : ((slot - k : Nat) : ℤ) = (m : ℤ) + (K : ℤ) - 1 - (k : ℤ) := by omega
        have h2 : ((cIdx + K - 1 : Nat) : ℤ) = (cIdx : ℤ) + (K : ℤ) - 1 := by omega
        rw [h1, h2]; push_cast; ring
      rw [hcast]; ring
    rw [hmidEq]; dsimp only [target]
    rw [← mul_sub, norm_mul, norm_expI, one_mul, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ range K,
        ‖expI (-(((m : ℤ) - (cIdx : ℤ) : ℤ) : ℝ) * (k : ℝ) * (2 * betaR)) *
            binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r -
          expI (-(((m : ℤ) - (cIdx : ℤ) : ℤ) : ℝ) * (k : ℝ) * ((2 * halfDuR) * hR_step)) *
            binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ ≤
        (1 / 10 / Q48R) * ‖binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ := by
      intro k hk
      rw [← sub_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_expI_sub_expI_le _ _).trans ?_) (norm_nonneg _)
      have hfac : -(((m : ℤ) - (cIdx : ℤ) : ℤ) : ℝ) * (k : ℝ) * (2 * betaR) -
          -(((m : ℤ) - (cIdx : ℤ) : ℤ) : ℝ) * (k : ℝ) * ((2 * halfDuR) * hR_step) =
          -((((m : ℤ) - (cIdx : ℤ) : ℤ) : ℝ) * (k : ℝ)) * (2 * betaR - (2 * halfDuR) * hR_step) := by ring
      rw [hfac, abs_mul, abs_neg, abs_mul]
      have hmc : |(((m : ℤ) - (cIdx : ℤ) : ℤ) : ℝ)| ≤ 65536 := by
        have hm65 : (m : ℝ) ≤ 65536 := by exact_mod_cast (show m ≤ 65536 by omega)
        have hc65 : (cIdx : ℝ) ≤ 65536 := by exact_mod_cast (show cIdx ≤ 65536 by omega)
        rw [abs_le]; push_cast; constructor <;> linarith
      have hkR : |(k : ℝ)| ≤ 65536 := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (show k ≤ 65536 by have := Finset.mem_range.mp hk; omega)
      calc _ ≤ (65536 * 65536) * (2 / Q96R) :=
            mul_le_mul (mul_le_mul hmc hkR (abs_nonneg _) (by norm_num)) hduAlpha (abs_nonneg _) (by norm_num)
        _ ≤ 1 / 10 / Q48R := by unfold Q96R Q48R Q48; norm_num
    calc _ ≤ ∑ k ∈ range K, (1 / 10 / Q48R) * ‖binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ :=
          Finset.sum_le_sum hterm
      _ = (1 / 10 / Q48R) * ∑ k ∈ range K, ‖binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / 10 / Q48R) * 580 := mul_le_mul_of_nonneg_left hbinSumLe (by positivity)
      _ ≤ 100 / Q48R := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
  have herrCmp : 1.42 / Q48R + 3.93 * ((st.l1A : ℝ) / Q40R) / Q40R + 1.45 * (K : ℝ) / Q40R + 100 / Q48R ≤
      (o.convErr48 : ℝ) / Q48R := by
    have hdef : o.convErr48 = 4 * (Nat.shiftRight st.l1A 32) + 2 * K * 2 ^ 8 + 1024 := by
      dsimp only [o, finalizeOrder40]; unfold OrderPackState40.finish; dsimp only
      simp only [nat_add_eq, nat_mul_eq, nat_shiftLeft_mul, one_mul]
    rw [hdef]; push_cast
    have hsh := (nat_shiftRight_bounds st.l1A 32).2
    have hposL1 : (0 : ℝ) ≤ (st.l1A : ℝ) := Nat.cast_nonneg _
    have hposK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
    unfold Q40R; push_cast at hsh; norm_num at hsh ⊢; linarith only [hsh,hposL1,hposK]
  have htri1 := norm_sub_le_norm_sub_add_norm_sub (cn48Val dec) exactC midC
  have htri2 := norm_sub_le_norm_sub_add_norm_sub (cn48Val dec) midC target
  linarith


#print axioms finalizeOrder_spec40

end Psi094.Q40
