import Opt.OSFFTBridgeCore

/-! # OS-FFT Bridge — Order Packing, Sieve Binning & Kronecker Convolution Soundness -/

namespace Buthe.StageTwo.Opt.OSBridge

open Complex Finset Native Enclosure Zeta.RiemannSiegel
open Buthe.StageTwo Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSKernel

set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 0

/-! ### 3c. `OrderPackState`, `PackBundle`, `advanceBinPack`, and `sieveBinPackAux` -/

noncomputable def aRealOf (ar ai : Nat) : ℂ :=
  ⟨((ar : ℝ) - (KRON_BA : ℝ)) / Q30R, ((ai : ℝ) - (KRON_BA : ℝ)) / Q30R⟩

noncomputable def cRealOf (cr ci : Nat) : ℂ :=
  ⟨((cr : ℝ) - (KRON_BC : ℝ)) / Q30R, ((ci : ℝ) - (KRON_BC : ℝ)) / Q30R⟩

private theorem polyVal_append_singleton (B : Nat) (xs : List Nat) (x : Nat) :
    polyVal B (xs ++ [x]) = polyVal B xs + x * B ^ xs.length := by
  induction xs with
  | nil => simp [polyVal]
  | cons a rest ih =>
    simp only [List.cons_append, polyVal, ih, List.length_cons, pow_succ']
    ring

def _root_.Buthe.StageTwo.Opt.OSKernel.OrderPackState.Good (tcR halfDuR betaR : ℝ) (r kCount slotInChunk : Nat)
    (bins : Nat → Finset Nat) (st : OrderPackState) : Prop :=
  ∃ aRe aIm : Nat → Nat,
    st.chunksRev.length = kCount / 64 ∧
    kCount = 64 * st.chunksRev.length + slotInChunk ∧
    slotInChunk < 64 ∧
    (∀ k < kCount, aRe k ≤ KRON_BA2 ∧ aIm k ≤ KRON_BA2) ∧
    st.sumARe = ∑ k ∈ range kCount, aRe k ∧
    st.sumAIm = ∑ k ∈ range kCount, aIm k ∧
    st.l1A = ∑ k ∈ range kCount,
      ((if Nat.ble KRON_BA (aRe k) then Nat.sub (aRe k) KRON_BA else Nat.sub KRON_BA (aRe k)) +
       (if Nat.ble KRON_BA (aIm k) then Nat.sub (aIm k) KRON_BA else Nat.sub KRON_BA (aIm k))) ∧
    st.curChunk = ∑ i ∈ range slotInChunk,
      (aRe (64 * st.chunksRev.length + i) + aIm (64 * st.chunksRev.length + i) * 2 ^ 88) * (2 ^ 264) ^ i ∧
    polyVal (2 ^ (64 * KRON_SLOT)) st.chunksRev.reverse =
      ∑ k ∈ range (64 * st.chunksRev.length), (aRe k + aIm k * 2 ^ 88) * (2 ^ 264) ^ k ∧
    (∀ k < kCount,
      ‖aRealOf (aRe k) (aIm k) -
        expI (-betaR * (k : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ ≤
        ‖aRealOf (aRe k) (aIm k)‖ * (2.64 / Q30R) + 1.43 / Q30R + binSieveErr tcR (bins k))

theorem orderPackState_empty_good (tcR halfDuR betaR : ℝ) (r : Nat) (bins : Nat → Finset Nat) :
    OrderPackState.empty.Good tcR halfDuR betaR r 0 0 bins :=
  ⟨fun _ => 0, fun _ => 0, rfl, rfl, by decide, fun _ h => by omega,
    by simp [OrderPackState.empty], by simp [OrderPackState.empty],
    by simp [OrderPackState.empty], by simp [OrderPackState.empty],
    by simp [OrderPackState.empty, polyVal], fun _ h => by omega⟩

private theorem pow_64_kron_slot : 2 ^ (64 * KRON_SLOT) = (2 ^ 264) ^ 64 := by
  unfold KRON_SLOT; rw [Nat.mul_comm, pow_mul]

private theorem pow_kron_mul (i c : Nat) :
    (2 ^ 264) ^ i * (2 ^ (64 * KRON_SLOT)) ^ c = (2 ^ 264) ^ (64 * c + i) := by
  rw [pow_64_kron_slot, ← pow_mul (2 ^ 264) 64 c, ← pow_add, Nat.add_comm]

private theorem orderPackState_step_chunk {tcR halfDuR betaR : ℝ} {r kCount slotInChunk ar ai : Nat}
    {bins bins' : Nat → Finset Nat} {st : OrderPackState}
    (hst : st.Good tcR halfDuR betaR r kCount slotInChunk bins)
    (hbinsSame : ∀ k < kCount, bins' k = bins k)
    (har : ar ≤ KRON_BA2) (hai : ai ≤ KRON_BA2)
    (herrNew : ‖aRealOf ar ai -
        expI (-betaR * (kCount : ℝ) ^ 2) *
          binTarget tcR halfDuR (halfDuR + (kCount : ℝ) * (2 * halfDuR)) (bins' kCount) r‖ ≤
        ‖aRealOf ar ai‖ * (2.64 / Q30R) + 1.43 / Q30R + binSieveErr tcR (bins' kCount)) :
    let flush := Nat.beq slotInChunk 63
    let sh := slotInChunk * KRON_SLOT
    let slot := Nat.add ar (Nat.shiftLeft ai KRON_SUB)
    let ch := Nat.add st.curChunk (Nat.shiftLeft slot sh)
    let absR := if Nat.ble KRON_BA ar then Nat.sub ar KRON_BA else Nat.sub KRON_BA ar
    let absI := if Nat.ble KRON_BA ai then Nat.sub ai KRON_BA else Nat.sub KRON_BA ai
    let st' : OrderPackState :=
      if flush then ⟨0, ch :: st.chunksRev, Nat.add st.sumARe ar, Nat.add st.sumAIm ai, Nat.add st.l1A (Nat.add absR absI)⟩
      else ⟨ch, st.chunksRev, Nat.add st.sumARe ar, Nat.add st.sumAIm ai, Nat.add st.l1A (Nat.add absR absI)⟩
    st'.Good tcR halfDuR betaR r (kCount + 1) (if flush then 0 else slotInChunk + 1) bins' := by
  intro flush sh slot ch absR absI st'
  obtain ⟨aRe, aIm, hlen, hkEq, hslLt, hba, hsR, hsI, hl1, hcur, hpoly, herr⟩ := hst
  let aRe' : Nat → Nat := fun k => if k = kCount then ar else aRe k
  let aIm' : Nat → Nat := fun k => if k = kCount then ai else aIm k
  have hslotVal : slot = ar + ai * 2 ^ 88 := by
    dsimp only [slot]; rw [nat_add_eq, nat_shiftLeft_mul]
  have hshVal : Nat.shiftLeft slot sh = (ar + ai * 2 ^ 88) * (2 ^ 264) ^ slotInChunk := by
    dsimp only [sh]; rw [hslotVal, nat_shiftLeft_mul, show slotInChunk * KRON_SLOT = 264 * slotInChunk by unfold KRON_SLOT; ring, pow_mul]
  have hchSum : ch = ∑ i ∈ range (slotInChunk + 1),
      (aRe' (64 * st.chunksRev.length + i) + aIm' (64 * st.chunksRev.length + i) * 2 ^ 88) * (2 ^ 264) ^ i := by
    rw [Finset.sum_range_succ]
    have hlt : ∑ i ∈ range slotInChunk,
        (aRe' (64 * st.chunksRev.length + i) + aIm' (64 * st.chunksRev.length + i) * 2 ^ 88) * (2 ^ 264) ^ i = st.curChunk := by
      rw [hcur]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiLt : i < slotInChunk := Finset.mem_range.mp hi
      have hne : 64 * st.chunksRev.length + i ≠ kCount := by
        rw [hkEq]; exact ne_of_lt (Nat.add_lt_add_left hiLt _)
      simp only [aRe', aIm', hne, ↓reduceIte]
    rw [hlt]
    have heqK : 64 * st.chunksRev.length + slotInChunk = kCount := hkEq.symm
    simp only [aRe', aIm', heqK, ↓reduceIte]
    change st.curChunk + Nat.shiftLeft slot sh = _
    rw [hshVal]
  have hba' : ∀ k < kCount + 1, aRe' k ≤ KRON_BA2 ∧ aIm' k ≤ KRON_BA2 := by
    intro k hk; by_cases hEq : k = kCount
    · subst hEq; simp only [aRe', aIm', ↓reduceIte]; exact ⟨har, hai⟩
    · simp only [aRe', aIm', hEq, ↓reduceIte]
      exact hba k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hEq)
  have hsR' : Nat.add st.sumARe ar = ∑ k ∈ range (kCount + 1), aRe' k := by
    rw [Finset.sum_range_succ]
    have : ∑ k ∈ range kCount, aRe' k = st.sumARe := by
      rw [hsR]; refine Finset.sum_congr rfl fun k hk => by simp only [aRe', (Finset.mem_range.mp hk).ne, ↓reduceIte]
    rw [this]; simp only [aRe', ↓reduceIte, nat_add_eq]
  have hsI' : Nat.add st.sumAIm ai = ∑ k ∈ range (kCount + 1), aIm' k := by
    rw [Finset.sum_range_succ]
    have : ∑ k ∈ range kCount, aIm' k = st.sumAIm := by
      rw [hsI]; refine Finset.sum_congr rfl fun k hk => by simp only [aIm', (Finset.mem_range.mp hk).ne, ↓reduceIte]
    rw [this]; simp only [aIm', ↓reduceIte, nat_add_eq]
  have hl1' : Nat.add st.l1A (Nat.add absR absI) = ∑ k ∈ range (kCount + 1),
      ((if Nat.ble KRON_BA (aRe' k) then Nat.sub (aRe' k) KRON_BA else Nat.sub KRON_BA (aRe' k)) +
       (if Nat.ble KRON_BA (aIm' k) then Nat.sub (aIm' k) KRON_BA else Nat.sub KRON_BA (aIm' k))) := by
    rw [Finset.sum_range_succ]
    have : ∑ k ∈ range kCount,
        ((if Nat.ble KRON_BA (aRe' k) then Nat.sub (aRe' k) KRON_BA else Nat.sub KRON_BA (aRe' k)) +
         (if Nat.ble KRON_BA (aIm' k) then Nat.sub (aIm' k) KRON_BA else Nat.sub KRON_BA (aIm' k))) = st.l1A := by
      rw [hl1]; refine Finset.sum_congr rfl fun k hk => by simp only [aRe', aIm', (Finset.mem_range.mp hk).ne, ↓reduceIte]
    rw [this]; simp only [aRe', aIm', absR, absI, ↓reduceIte, nat_add_eq]
  have herr' : ∀ k < kCount + 1,
      ‖aRealOf (aRe' k) (aIm' k) -
        expI (-betaR * (k : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins' k) r‖ ≤
        ‖aRealOf (aRe' k) (aIm' k)‖ * (2.64 / Q30R) + 1.43 / Q30R + binSieveErr tcR (bins' k) := by
    intro k hk; by_cases hEq : k = kCount
    · subst hEq; simpa only [aRe', aIm', ↓reduceIte] using herrNew
    · have hkLt : k < kCount := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hEq
      simp only [aRe', aIm', hEq, ↓reduceIte, hbinsSame k hkLt]; exact herr k hkLt
  refine ⟨aRe', aIm', ?_⟩
  by_cases hfl : slotInChunk = 63
  · have hflB : flush = true := Nat.beq_eq.mpr hfl
    have hlen' : st.chunksRev.length + 1 = (kCount + 1) / 64 := by
      clear hcur hpoly hchSum hsR hsI hl1 hba herr hsR' hsI' hl1' hba' herr' hslotVal hshVal; omega
    have hkEq' : kCount + 1 = 64 * (st.chunksRev.length + 1) + 0 := by
      clear hcur hpoly hchSum hsR hsI hl1 hba herr hsR' hsI' hl1' hba' herr' hslotVal hshVal; omega
    simp only [st', hflB, ite_true, List.length_cons]
    refine ⟨hlen', hkEq', by decide, hba', hsR', hsI', hl1', by simp only [Finset.range_zero, Finset.sum_empty], ?_, herr'⟩
    rw [List.reverse_cons, polyVal_append_singleton, List.length_reverse, hpoly]
    have h64 : 64 * (st.chunksRev.length + 1) = 64 * st.chunksRev.length + 64 := Nat.mul_succ _ _
    rw [h64, Finset.sum_range_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkLt : k < kCount := Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) (by rw [hkEq]; exact Nat.le_add_right _ _)
      simp only [aRe', aIm', hkLt.ne, ↓reduceIte]
    · rw [hchSum, hfl, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, pow_kron_mul]
  · have hflB : flush = false := Bool.eq_false_iff.mpr fun hb => hfl (Nat.eq_of_beq_eq_true hb)
    have hlen' : st.chunksRev.length = (kCount + 1) / 64 := by
      clear hcur hpoly hchSum hsR hsI hl1 hba herr hsR' hsI' hl1' hba' herr' hslotVal hshVal; omega
    have hkEq' : kCount + 1 = 64 * st.chunksRev.length + (slotInChunk + 1) := by
      clear hcur hpoly hchSum hsR hsI hl1 hba herr hsR' hsI' hl1' hba' herr' hslotVal hshVal; omega
    have hslLt' : slotInChunk + 1 < 64 := by
      clear hcur hpoly hchSum hsR hsI hl1 hba herr hsR' hsI' hl1' hba' herr' hslotVal hshVal; omega
    simp only [st', hflB, Bool.false_eq_true, ite_false]
    refine ⟨hlen', hkEq', hslLt', hba', hsR', hsI', hl1', hchSum, ?_, herr'⟩
    rw [hpoly]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkLt : k < kCount := Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) (by rw [hkEq]; exact Nat.le_add_right _ _)
    simp only [aRe', aIm', hkLt.ne, ↓reduceIte]

private theorem pushBin_unfold (st st' : OrderPackState) (sh : Nat) (flush : Bool) (z : CN48)
    (h : (let rr := Nat.shiftRight z.re 18
          let ii := Nat.shiftRight z.im 18
          if Nat.ble KRON_LO_A rr && Nat.ble rr KRON_HI_A &&
             Nat.ble KRON_LO_A ii && Nat.ble ii KRON_HI_A then
            let ar := Nat.sub rr KRON_LO_A
            let ai := Nat.sub ii KRON_LO_A
            let absR := if Nat.ble KRON_BA ar then Nat.sub ar KRON_BA else Nat.sub KRON_BA ar
            let absI := if Nat.ble KRON_BA ai then Nat.sub ai KRON_BA else Nat.sub KRON_BA ai
            let slot := Nat.add ar (Nat.shiftLeft ai KRON_SUB)
            let ch := Nat.add st.curChunk (Nat.shiftLeft slot sh)
            let sR := Nat.add st.sumARe ar
            let sI := Nat.add st.sumAIm ai
            let l1 := Nat.add st.l1A (Nat.add absR absI)
            if flush then some ⟨0, ch :: st.chunksRev, sR, sI, l1⟩
            else some ⟨ch, st.chunksRev, sR, sI, l1⟩
          else none) = some st') :
    let rr := Nat.shiftRight z.re 18
    let ii := Nat.shiftRight z.im 18
    KRON_LO_A ≤ rr ∧ rr ≤ KRON_HI_A ∧ KRON_LO_A ≤ ii ∧ ii ≤ KRON_HI_A ∧
    let ar := Nat.sub rr KRON_LO_A
    let ai := Nat.sub ii KRON_LO_A
    let absR := if Nat.ble KRON_BA ar then Nat.sub ar KRON_BA else Nat.sub KRON_BA ar
    let absI := if Nat.ble KRON_BA ai then Nat.sub ai KRON_BA else Nat.sub KRON_BA ai
    let slot := Nat.add ar (Nat.shiftLeft ai KRON_SUB)
    let ch := Nat.add st.curChunk (Nat.shiftLeft slot sh)
    st' = if flush then ⟨0, ch :: st.chunksRev, Nat.add st.sumARe ar, Nat.add st.sumAIm ai, Nat.add st.l1A (Nat.add absR absI)⟩
          else ⟨ch, st.chunksRev, Nat.add st.sumARe ar, Nat.add st.sumAIm ai, Nat.add st.l1A (Nat.add absR absI)⟩ := by
  dsimp only at h ⊢
  set rr := Nat.shiftRight z.re 18
  set ii := Nat.shiftRight z.im 18
  by_cases hc : (Nat.ble KRON_LO_A rr && Nat.ble rr KRON_HI_A &&
      Nat.ble KRON_LO_A ii && Nat.ble ii KRON_HI_A) = true
  · rw [if_pos hc] at h
    simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨hloR, hhiR⟩, hloI⟩, hhiI⟩
    refine ⟨Nat.le_of_ble_eq_true hloR, Nat.le_of_ble_eq_true hhiR,
            Nat.le_of_ble_eq_true hloI, Nat.le_of_ble_eq_true hhiI, ?_⟩
    cases flush <;> simp only [Bool.false_eq_true, ite_true, ite_false, Option.some.injEq] at h ⊢ <;> exact h.symm
  · rw [if_neg hc] at h; cases h

private theorem orderPackState_pushBin_good {tcR halfDuR betaR : ℝ} {r kCount slotInChunk : Nat}
    {bins bins' : Nat → Finset Nat} {st st' : OrderPackState} {v pre : CN48}
    (hst : st.Good tcR halfDuR betaR r kCount slotInChunk bins)
    (hbinsSame : ∀ k < kCount, bins' k = bins k)
    (hvBound : |n48Val v.re| ≤ 600 ∧ |n48Val v.im| ≤ 600)
    (hvErr : ‖cn48Val v - binTarget tcR halfDuR (halfDuR + (kCount : ℝ) * (2 * halfDuR)) (bins' kCount) r‖ ≤
      binSieveErr tcR (bins' kCount))
    (hpreErr : ‖cn48Val pre - expI (-betaR * (kCount : ℝ) ^ 2)‖ ≤ 2.63 / Q30R)
    (hpush : st.pushBin (slotInChunk * KRON_SLOT) (Nat.beq slotInChunk 63) v pre = some st') :
    st'.Good tcR halfDuR betaR r (kCount + 1) (if Nat.beq slotInChunk 63 then 0 else slotInChunk + 1) bins' := by
  set z := CN48.mul v pre
  obtain ⟨hloRN, hhiRN, hloIN, hhiIN, hstEq⟩ :=
    pushBin_unfold st st' (slotInChunk * KRON_SLOT) (Nat.beq slotInChunk 63) z hpush
  set rr := Nat.shiftRight z.re 18
  set ii := Nat.shiftRight z.im 18
  set ar := Nat.sub rr KRON_LO_A
  set ai := Nat.sub ii KRON_LO_A
  have hsubBA2 : ∀ {w : Nat}, w ≤ KRON_HI_A → Nat.sub w KRON_LO_A ≤ KRON_BA2 := fun hhi => by
    rw [nat_sub_eq]; exact (Nat.sub_le_sub_right hhi KRON_LO_A).trans (by unfold KRON_HI_A KRON_LO_A KRON_BA2; decide)
  have har : ar ≤ KRON_BA2 := hsubBA2 hhiRN
  have hai : ai ≤ KRON_BA2 := hsubBA2 hhiIN
  have haRound : ‖aRealOf ar ai - cn48Val z‖ ≤ 1.42 / Q30R := by
    have hcoord : ∀ (w : Nat), KRON_LO_A ≤ Nat.shiftRight w 18 →
        |(((Nat.sub (Nat.shiftRight w 18) KRON_LO_A : Nat) : ℝ) - (KRON_BA : ℝ)) / Q30R - n48Val w| ≤ 1 / Q30R := by
      intro w hlo
      have hsh := abs_nat_shiftRight_sub_le w 18
      have hB : (KRON_LO_A : ℝ) + (KRON_BA : ℝ) = B48R / ((2 ^ 18 : Nat) : ℝ) := by
        unfold KRON_LO_A KRON_BA B48R B48; norm_num
      have hQ : Q30R * ((2 ^ 18 : Nat) : ℝ) = Q48R := by unfold Q30R Q48R Q48; norm_num
      have hcast : (((Nat.sub (Nat.shiftRight w 18) KRON_LO_A : Nat) : ℝ) - (KRON_BA : ℝ)) / Q30R - n48Val w =
          (((Nat.shiftRight w 18 : Nat) : ℝ) - (w : ℝ) / ((2 ^ 18 : Nat) : ℝ)) / Q30R := by
        change (((Nat.shiftRight w 18 - KRON_LO_A : Nat) : ℝ) - (KRON_BA : ℝ)) / Q30R - ((w : ℝ) - B48R) / Q48R = _
        rw [Nat.cast_sub hlo, ← hQ]
        have h18 : ((2 ^ 18 : Nat) : ℝ) ≠ 0 := by positivity
        have hB' : B48R = ((KRON_LO_A : ℝ) + (KRON_BA : ℝ)) * ((2 ^ 18 : Nat) : ℝ) := by
          rw [hB, div_mul_cancel₀ _ h18]
        rw [hB']; field_simp [Q30R_pos.ne', h18]; ring
      rw [hcast, abs_div, abs_of_pos Q30R_pos]
      exact div_le_div_of_nonneg_right hsh Q30R_pos.le
    refine (complex_norm_le_sqrt2_of_coords (ε := 1 / Q30R) (by positivity) ?_ ?_).trans_eq (mul_one_div 1.42 Q30R)
    · exact hcoord z.re hloRN
    · exact hcoord z.im hloIN
  have hpreB : |n48Val pre.re| ≤ 1.05 ∧ |n48Val pre.im| ≤ 1.05 ∧ |n48Val pre.re + n48Val pre.im| ≤ 1.5 := by
    have hq : (2.63 : ℝ) / Q30R ≤ 0.01 := by unfold Q30R; norm_num
    have hn : ‖cn48Val pre‖ ≤ 1.01 := by
      have := norm_sub_norm_le (cn48Val pre) (expI (-betaR * (kCount : ℝ) ^ 2))
      rw [norm_expI] at this; linarith
    have hr : |n48Val pre.re| ≤ 1.01 := (Complex.abs_re_le_norm (cn48Val pre)).trans hn
    have hi : |n48Val pre.im| ≤ 1.01 := (Complex.abs_im_le_norm (cn48Val pre)).trans hn
    have hsum : |n48Val pre.re + n48Val pre.im| ≤ 1.5 := by
      have hsq : (n48Val pre.re + n48Val pre.im) ^ 2 ≤ 2 * ‖cn48Val pre‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have : 0 ≤ (n48Val pre.re - n48Val pre.im) ^ 2 := sq_nonneg _
        simp only [cn48Val_re, cn48Val_im]; nlinarith only [this]
      have h2 : 2 * ‖cn48Val pre‖ ^ 2 ≤ 1.5 ^ 2 := by
        have : ‖cn48Val pre‖ ^ 2 ≤ 1.01 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        linarith
      have h3 : (n48Val pre.re + n48Val pre.im) ^ 2 ≤ 1.5 ^ 2 := hsq.trans h2
      rw [← sq_abs] at h3; nlinarith only [h3, abs_nonneg (n48Val pre.re + n48Val pre.im)]
    exact ⟨by linarith, by linarith, hsum⟩
  have hmul := norm_CN48_mul_sub_le_wide hvBound hpreB
  have hpreErrN : ‖cn48Val v * cn48Val pre - expI (-betaR * (kCount : ℝ) ^ 2) * cn48Val v‖ ≤
      ‖cn48Val v‖ * (2.63 / Q30R) := by
    rw [show cn48Val v * cn48Val pre - expI (-betaR * (kCount : ℝ) ^ 2) * cn48Val v =
        cn48Val v * (cn48Val pre - expI (-betaR * (kCount : ℝ) ^ 2)) by ring, norm_mul]
    exact mul_le_mul_of_nonneg_left hpreErr (norm_nonneg _)
  have hnormV : ‖cn48Val v‖ * (2.63 / Q30R) ≤ ‖aRealOf ar ai‖ * (2.64 / Q30R) + 0.005 / Q30R := by
    have hq48 : (4 : ℝ) / Q48R ≤ 0.001 / Q30R := by unfold Q48R Q48 Q30R; norm_num
    have hq30 : (2.63 : ℝ) / Q30R ≤ 1 / 1000000 := by unfold Q30R; norm_num
    have hle1 : ‖cn48Val v‖ ≤ ‖aRealOf ar ai‖ + 1.43 / Q30R + ‖cn48Val v‖ * (2.63 / Q30R) := by
      have h1 : ‖cn48Val v‖ = ‖expI (-betaR * (kCount : ℝ) ^ 2) * cn48Val v‖ := by
        rw [norm_mul, norm_expI, one_mul]
      have h2 := norm_sub_norm_le (expI (-betaR * (kCount : ℝ) ^ 2) * cn48Val v) (aRealOf ar ai)
      have h3 : ‖expI (-betaR * (kCount : ℝ) ^ 2) * cn48Val v - aRealOf ar ai‖ ≤
          1.42 / Q30R + 4 / Q48R + ‖cn48Val v‖ * (2.63 / Q30R) := by
        rw [norm_sub_rev]
        have t1 := norm_sub_le_norm_sub_add_norm_sub (aRealOf ar ai) (cn48Val z) (expI (-betaR * (kCount : ℝ) ^ 2) * cn48Val v)
        have t2 := norm_sub_le_norm_sub_add_norm_sub (cn48Val z) (cn48Val v * cn48Val pre) (expI (-betaR * (kCount : ℝ) ^ 2) * cn48Val v)
        linarith
      linarith
    have hle2 : ‖cn48Val v‖ * (1 - 2.63 / Q30R) ≤ ‖aRealOf ar ai‖ + 1.43 / Q30R := by linarith
    have hfac : 2.63 / Q30R ≤ (2.64 / Q30R) * (1 - 2.63 / Q30R) := by
      have : (2.64 / Q30R) * (1 - 2.63 / Q30R) - 2.63 / Q30R = (0.01 - 2.64 * (2.63 / Q30R)) / Q30R := by ring
      rw [← sub_nonneg, this]; exact div_nonneg (by linarith) Q30R_pos.le
    have h3 : ‖cn48Val v‖ * (2.63 / Q30R) ≤ (2.64 / Q30R) * (‖cn48Val v‖ * (1 - 2.63 / Q30R)) := by
      calc _ ≤ ‖cn48Val v‖ * ((2.64 / Q30R) * (1 - 2.63 / Q30R)) := mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
        _ = _ := by ring
    have h4 : (2.64 / Q30R) * (‖aRealOf ar ai‖ + 1.43 / Q30R) ≤ ‖aRealOf ar ai‖ * (2.64 / Q30R) + 0.005 / Q30R := by
      have : (2.64 / Q30R) * (1.43 / Q30R) ≤ 0.005 / Q30R := by unfold Q30R; norm_num
      linarith
    exact h3.trans ((mul_le_mul_of_nonneg_left hle2 (by positivity)).trans h4)
  have herrNew : ‖aRealOf ar ai -
      expI (-betaR * (kCount : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (kCount : ℝ) * (2 * halfDuR)) (bins' kCount) r‖ ≤
      ‖aRealOf ar ai‖ * (2.64 / Q30R) + 1.43 / Q30R + binSieveErr tcR (bins' kCount) := by
    have hq48 : (4 : ℝ) / Q48R ≤ 0.001 / Q30R := by unfold Q48R Q48 Q30R; norm_num
    have hvRot : ‖expI (-betaR * (kCount : ℝ) ^ 2) * cn48Val v -
        expI (-betaR * (kCount : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (kCount : ℝ) * (2 * halfDuR)) (bins' kCount) r‖ ≤
        binSieveErr tcR (bins' kCount) := by
      rw [← mul_sub, norm_mul, norm_expI, one_mul]; exact hvErr
    have t1 := norm_sub_le_norm_sub_add_norm_sub (aRealOf ar ai) (cn48Val z)
      (expI (-betaR * (kCount : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (kCount : ℝ) * (2 * halfDuR)) (bins' kCount) r)
    have t2 := norm_sub_le_norm_sub_add_norm_sub (cn48Val z) (cn48Val v * cn48Val pre)
      (expI (-betaR * (kCount : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (kCount : ℝ) * (2 * halfDuR)) (bins' kCount) r)
    have t3 := norm_sub_le_norm_sub_add_norm_sub (cn48Val v * cn48Val pre) (expI (-betaR * (kCount : ℝ) ^ 2) * cn48Val v)
      (expI (-betaR * (kCount : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (kCount : ℝ) * (2 * halfDuR)) (bins' kCount) r)
    linarith
  have hstep := orderPackState_step_chunk hst hbinsSame har hai herrNew
  rw [hstEq]
  exact hstep

private theorem orderPackState_pushZeroBin_good {tcR halfDuR betaR : ℝ} {r kCount slotInChunk : Nat}
    {bins bins' : Nat → Finset Nat} {st : OrderPackState}
    (hst : st.Good tcR halfDuR betaR r kCount slotInChunk bins)
    (hbinsSame : ∀ k < kCount, bins' k = bins k)
    (hbinEmpty : bins' kCount = ∅) :
    (st.pushZeroBin (slotInChunk * KRON_SLOT) (Nat.beq slotInChunk 63)).Good
      tcR halfDuR betaR r (kCount + 1) (if Nat.beq slotInChunk 63 then 0 else slotInChunk + 1) bins' := by
  have har : KRON_BA ≤ KRON_BA2 := by unfold KRON_BA KRON_BA2; decide
  have herrNew : ‖aRealOf KRON_BA KRON_BA -
      expI (-betaR * (kCount : ℝ) ^ 2) *
        binTarget tcR halfDuR (halfDuR + (kCount : ℝ) * (2 * halfDuR)) (bins' kCount) r‖ ≤
      ‖aRealOf KRON_BA KRON_BA‖ * (2.64 / Q30R) + 1.43 / Q30R + binSieveErr tcR (bins' kCount) := by
    have ha0 : aRealOf KRON_BA KRON_BA = 0 := by apply Complex.ext <;> simp [aRealOf]
    rw [ha0, hbinEmpty]; simp only [binTarget, binSieveErr, Finset.sum_empty, mul_zero, sub_zero, norm_zero, zero_mul, zero_add, add_zero]
    positivity
  have hstep := orderPackState_step_chunk hst hbinsSame har har herrNew
  unfold OrderPackState.pushZeroBin ZERO_A_SLOT
  have hble : Nat.ble KRON_BA KRON_BA = true := Nat.ble_eq.mpr le_rfl
  have hsub0 : Nat.sub KRON_BA KRON_BA = 0 := Nat.sub_self KRON_BA
  simpa only [hble, ite_true, hsub0, nat_add_eq, Nat.add_zero] using hstep

private theorem orderPackState_finish_good {tcR halfDuR betaR : ℝ} {r kCount slotInChunk : Nat}
    {bins : Nat → Finset Nat} {st : OrderPackState}
    (hkLe : kCount ≤ 65536)
    (hst : st.Good tcR halfDuR betaR r kCount slotInChunk bins) :
    let (pkA, sR, sI, l1) := st.finish (!Nat.beq slotInChunk 0)
    ∃ aRe aIm : Nat → Nat,
      (∀ k < kCount, aRe k ≤ KRON_BA2 ∧ aIm k ≤ KRON_BA2) ∧
      sR = ∑ k ∈ range kCount, aRe k ∧
      sI = ∑ k ∈ range kCount, aIm k ∧
      l1 = ∑ k ∈ range kCount,
        ((if Nat.ble KRON_BA (aRe k) then Nat.sub (aRe k) KRON_BA else Nat.sub KRON_BA (aRe k)) +
         (if Nat.ble KRON_BA (aIm k) then Nat.sub (aIm k) KRON_BA else Nat.sub KRON_BA (aIm k))) ∧
      pkA = ∑ k ∈ range kCount, (aRe k + aIm k * 2 ^ 88) * (2 ^ 264) ^ k ∧
      (∀ k < kCount,
        ‖aRealOf (aRe k) (aIm k) -
          expI (-betaR * (k : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ ≤
          ‖aRealOf (aRe k) (aIm k)‖ * (2.64 / Q30R) + 1.43 / Q30R + binSieveErr tcR (bins k)) := by
  obtain ⟨aRe, aIm, hlen, hkEq, hslLt, hba, hsR, hsI, hl1, hcur, hpoly, herr⟩ := hst
  unfold OrderPackState.finish; dsimp only
  refine ⟨aRe, aIm, hba, hsR, hsI, hl1, ?_, herr⟩
  by_cases hs0 : slotInChunk = 0
  · have hb : (!Nat.beq slotInChunk 0) = false := by rw [Nat.beq_eq.mpr hs0]; rfl
    simp only [hb, Bool.false_eq_true, ite_false]
    have hchLen : st.chunksRev.reverse.length ≤ 2 ^ 16 := by
      clear hcur hpoly hsR hsI hl1 hba herr; rw [List.length_reverse, hlen]; omega
    rw [packBottomUpAux_eq 16 (Nat.mul 64 KRON_SLOT) st.chunksRev.reverse hchLen, nat_mul_eq, hpoly]
    rw [show 64 * st.chunksRev.length = kCount by clear hcur hpoly hsR hsI hl1 hba herr; omega]
  · have hb : (!Nat.beq slotInChunk 0) = true := by
      have : Nat.beq slotInChunk 0 = false := Bool.eq_false_iff.mpr fun h => hs0 (Nat.eq_of_beq_eq_true h)
      rw [this]; rfl
    simp only [hb, ite_true]
    have hchLen : (st.curChunk :: st.chunksRev).reverse.length ≤ 2 ^ 16 := by
      clear hcur hpoly hsR hsI hl1 hba herr; rw [List.length_reverse, List.length_cons, hlen]; omega
    rw [packBottomUpAux_eq 16 (Nat.mul 64 KRON_SLOT) (st.curChunk :: st.chunksRev).reverse hchLen, nat_mul_eq,
      List.reverse_cons, polyVal_append_singleton, List.length_reverse, hpoly, hcur]
    conv_rhs => rw [hkEq, Finset.sum_range_add]
    refine congrArg (_ + ·) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, pow_kron_mul]

def _root_.Buthe.StageTwo.Opt.OSKernel.PackBundle.Good (tcR halfDuR betaR : ℝ) (R : Nat) (bins : Nat → Finset Nat) (pb : PackBundle) : Prop :=
  pb.slotInChunk = pb.kIdx % 64 ∧
  pb.shInChunk = pb.slotInChunk * KRON_SLOT ∧
  pb.kIdx ≤ 65536 ∧
  ‖cn48Val pb.chirpW - expI (-betaR * (2 * (pb.kIdx : ℝ) + 1))‖ ≤
    (320 + 325 * (pb.slotInChunk : ℝ)) / Q48R ∧
  ‖cn48Val pb.chirpZ - expI (-betaR * (pb.kIdx : ℝ) ^ 2)‖ ≤
    (320 + 325 * (pb.slotInChunk : ℝ) + 163 * (pb.slotInChunk : ℝ) ^ 2) / Q48R ∧
  ∀ r < R, (pb.getSt r).Good tcR halfDuR betaR r pb.kIdx pb.slotInChunk bins

theorem packBundle_init_good {tcR halfDuR : ℝ} {R beta96 : Nat} (hbeta : beta96 ≤ 2 ^ 99)
    (bins : Nat → Finset Nat) :
    (PackBundle.init beta96).Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins := by
  refine ⟨rfl, rfl, Nat.zero_le _, ?_, ?_, fun r _ => ?_⟩
  · have ⟨hr, hi⟩ := cosSinNeg48_spec (hbeta.trans (by norm_num : 2 ^ 99 ≤ 2 ^ 140))
    have h1 := norm_cn48Val_sub_expI_of_coords (by positivity) hr hi
    have h2 : 1.42 * (224 / Q48R) ≤ 320 / Q48R := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    have hθ : -((beta96 : ℝ) / Q96R) = -((beta96 : ℝ) / Q96R) * (2 * ((0 : Nat) : ℝ) + 1) := by ring
    rw [hθ] at h1
    simpa [PackBundle.init] using h1.trans h2
  · simp only [PackBundle.init, cn48Val_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      expI_zero, sub_self, norm_zero]
    positivity
  · match r with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 =>
      exact orderPackState_empty_good tcR halfDuR ((beta96 : ℝ) / Q96R) _ bins

private theorem packBundle_advanceChirp_spec {tcR halfDuR : ℝ} {R beta96 : Nat} {step2Neg : CN48}
    {bins : Nat → Finset Nat} {pb : PackBundle}
    (hbeta : beta96 ≤ 2 ^ 99) (hkLt : pb.kIdx < 65536)
    (hstep : ‖cn48Val step2Neg - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R)
    (hpb : pb.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins) :
    let (kN, slN, shN, zN, wN) := pb.advanceChirp beta96 step2Neg
    kN = pb.kIdx + 1 ∧
    slN = (if Nat.beq pb.slotInChunk 63 then 0 else pb.slotInChunk + 1) ∧
    slN = kN % 64 ∧ shN = slN * KRON_SLOT ∧
    ‖cn48Val wN - expI (-((beta96 : ℝ) / Q96R) * (2 * (kN : ℝ) + 1))‖ ≤ (320 + 325 * (slN : ℝ)) / Q48R ∧
    ‖cn48Val zN - expI (-((beta96 : ℝ) / Q96R) * (kN : ℝ) ^ 2)‖ ≤
      (320 + 325 * (slN : ℝ) + 163 * (slN : ℝ) ^ 2) / Q48R := by
  obtain ⟨hslMod, hshEq, _, hw, hz, _⟩ := hpb
  have hslLt : pb.slotInChunk < 64 := by rw [hslMod]; exact Nat.mod_lt _ (by decide)
  unfold PackBundle.advanceChirp; dsimp only
  by_cases h63 : pb.slotInChunk = 63
  · have hb64 : Nat.beq (Nat.add pb.slotInChunk 1) 64 = true := Nat.beq_eq.mpr (by change pb.slotInChunk + 1 = 64; omega)
    have hb63 : Nat.beq pb.slotInChunk 63 = true := Nat.beq_eq.mpr h63
    simp only [hb64, hb63, ite_true]
    have hkNext : Nat.add pb.kIdx 1 = pb.kIdx + 1 := rfl
    have hkLe : pb.kIdx + 1 ≤ 65536 := by omega
    have hmod0 : (pb.kIdx + 1) % 64 = 0 := by omega
    have hargZ : Nat.mul beta96 (Nat.mul (Nat.add pb.kIdx 1) (Nat.add pb.kIdx 1)) ≤ 2 ^ 140 := by
      have hsq : (pb.kIdx + 1) * (pb.kIdx + 1) ≤ 65536 * 65536 := Nat.mul_le_mul hkLe hkLe
      exact (Nat.mul_le_mul hbeta hsq).trans (by norm_num)
    have hargW : Nat.mul beta96 (Nat.add (Nat.mul 2 (Nat.add pb.kIdx 1)) 1) ≤ 2 ^ 140 := by
      have h2 : 2 * (pb.kIdx + 1) + 1 ≤ 2 ^ 18 := by omega
      exact (Nat.mul_le_mul hbeta h2).trans (by norm_num)
    have ⟨hrZ, hiZ⟩ := cosSinNeg48_spec hargZ
    have ⟨hrW, hiW⟩ := cosSinNeg48_spec hargW
    have h2 : 1.42 * (224 / Q48R) ≤ 320 / Q48R := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    refine ⟨trivial, trivial, hmod0.symm, rfl, ?_, ?_⟩
    · have h1 := norm_cn48Val_sub_expI_of_coords (by positivity) hrW hiW
      have hθ : -(((Nat.mul beta96 (Nat.add (Nat.mul 2 (Nat.add pb.kIdx 1)) 1) : Nat) : ℝ) / Q96R) =
          -((beta96 : ℝ) / Q96R) * (2 * ((Nat.add pb.kIdx 1 : Nat) : ℝ) + 1) := by
        simp only [nat_mul_eq, nat_add_eq]; push_cast; ring
      rw [hθ] at h1; simpa using h1.trans h2
    · have h1 := norm_cn48Val_sub_expI_of_coords (by positivity) hrZ hiZ
      have hθ : -(((Nat.mul beta96 (Nat.mul (Nat.add pb.kIdx 1) (Nat.add pb.kIdx 1)) : Nat) : ℝ) / Q96R) =
          -((beta96 : ℝ) / Q96R) * ((Nat.add pb.kIdx 1 : Nat) : ℝ) ^ 2 := by
        simp only [nat_mul_eq, nat_add_eq]; push_cast; ring
      rw [hθ] at h1; simpa using h1.trans h2
  · have hb64 : Nat.beq (Nat.add pb.slotInChunk 1) 64 = false :=
      Bool.eq_false_iff.mpr fun h => h63 (by have := Nat.eq_of_beq_eq_true h; change pb.slotInChunk + 1 = 64 at this; omega)
    have hb63 : Nat.beq pb.slotInChunk 63 = false :=
      Bool.eq_false_iff.mpr fun h => h63 (Nat.eq_of_beq_eq_true h)
    simp only [hb64, hb63, Bool.false_eq_true, ite_false]
    have hslLe62 : (pb.slotInChunk : ℝ) ≤ 62 := by exact_mod_cast (show pb.slotInChunk ≤ 62 by omega)
    have hsl0 : (0 : ℝ) ≤ (pb.slotInChunk : ℝ) := Nat.cast_nonneg _
    have hezSm : (320 + 325 * (pb.slotInChunk : ℝ) + 163 * (pb.slotInChunk : ℝ) ^ 2) / Q48R ≤ 1 / 1000000 := by
      have h1 : 320 + 325 * (pb.slotInChunk : ℝ) + 163 * (pb.slotInChunk : ℝ) ^ 2 ≤ 320 + 325 * 62 + 163 * 62 ^ 2 := by
        have := pow_le_pow_left₀ hsl0 hslLe62 2; linarith
      calc _ ≤ (320 + 325 * 62 + 163 * 62 ^ 2) / Q48R := div_le_div_of_nonneg_right h1 Q48R_pos.le
        _ ≤ 1 / 1000000 := by unfold Q48R Q48; norm_num
    have hewSm : (320 + 325 * (pb.slotInChunk : ℝ)) / Q48R ≤ 100000 / Q48R :=
      div_le_div_of_nonneg_right (by linarith) Q48R_pos.le
    have he2Sm : (320 : ℝ) / Q48R ≤ 100000 / Q48R :=
      div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    have ⟨hzw, hw2⟩ := chirp_recurrence_step (by positivity) (by positivity) (by positivity)
      hezSm hewSm he2Sm hz hw hstep
    refine ⟨trivial, trivial, by change pb.slotInChunk + 1 = (pb.kIdx + 1) % 64; omega,
      by rw [hshEq, nat_add_eq, nat_add_eq]; ring, ?_, ?_⟩
    · have hθ : -((beta96 : ℝ) / Q96R) * (2 * (pb.kIdx : ℝ) + 1) + -2 * ((beta96 : ℝ) / Q96R) =
          -((beta96 : ℝ) / Q96R) * (2 * ((Nat.add pb.kIdx 1 : Nat) : ℝ) + 1) := by
        rw [nat_add_eq]; push_cast; ring
      rw [hθ] at hw2
      refine hw2.trans ?_
      rw [← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
      rw [nat_add_eq]; push_cast; linarith
    · have hθ : -((beta96 : ℝ) / Q96R) * (pb.kIdx : ℝ) ^ 2 + -((beta96 : ℝ) / Q96R) * (2 * (pb.kIdx : ℝ) + 1) =
          -((beta96 : ℝ) / Q96R) * ((Nat.add pb.kIdx 1 : Nat) : ℝ) ^ 2 := by
        rw [nat_add_eq]; push_cast; ring
      rw [hθ] at hzw
      refine hzw.trans ?_
      rw [← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
      rw [nat_add_eq]; push_cast; nlinarith only [hsl0]

private theorem commitBin_body_destruct {R : Nat} {st6 st7 : OrderPackState}
    {o0 o1 o2 o3 o4 o5 o6 o7 : Option OrderPackState}
    {adv : Nat × Nat × Nat × CN48 × CN48} {pb' : PackBundle}
    (h : PackBundle.commitBin.match_8 (fun _ _ _ _ _ _ => Option PackBundle) o0 o1 o2 o3 o4 o5
      (fun s0 s1 s2 s3 s4 s5 =>
        PackBundle.commitBin.match_6 (fun _ => Option PackBundle) adv fun kN slN shN zN wN =>
          if Nat.ble R 6 then
            some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                   st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5, st6 := st6, st7 := st7 }
          else if Nat.beq R 7 then
            PackBundle.commitBin.match_1 (fun _ => Option PackBundle) o6
              (fun s6 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5, st6 := s6, st7 := st7 })
              (fun _ => none)
          else
            PackBundle.commitBin.match_3 (fun _ _ => Option PackBundle) o6 o7
              (fun s6 s7 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                   st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5, st6 := s6, st7 := s7 })
              (fun _ _ => none))
      (fun _ _ _ _ _ _ => none) = some pb') :
    o0 = some pb'.st0 ∧ o1 = some pb'.st1 ∧ o2 = some pb'.st2 ∧
    o3 = some pb'.st3 ∧ o4 = some pb'.st4 ∧ o5 = some pb'.st5 ∧
    pb'.kIdx = adv.1 ∧ pb'.slotInChunk = adv.2.1 ∧ pb'.shInChunk = adv.2.2.1 ∧
    pb'.chirpZ = adv.2.2.2.1 ∧ pb'.chirpW = adv.2.2.2.2 ∧
    (R ≤ 6 ∨ (R = 7 ∧ o6 = some pb'.st6) ∨ (o6 = some pb'.st6 ∧ o7 = some pb'.st7)) := by
  rcases adv with ⟨kN, slN, shN, zN, wN⟩
  unfold PackBundle.commitBin.match_8 PackBundle.commitBin._sparseCasesOn_3 at h
  cases o0 with | none => cases h | some s0 =>
  cases o1 with | none => cases h | some s1 =>
  cases o2 with | none => cases h | some s2 =>
  cases o3 with | none => cases h | some s3 =>
  cases o4 with | none => cases h | some s4 =>
  cases o5 with | none => cases h | some s5 =>
  dsimp only [PackBundle.commitBin.match_6] at h
  by_cases h6 : Nat.ble R 6 = true
  · rw [if_pos h6] at h; cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl (Nat.le_of_ble_eq_true h6)⟩
  · rw [if_neg h6] at h
    by_cases h7 : Nat.beq R 7 = true
    · rw [if_pos h7] at h
      unfold PackBundle.commitBin.match_1 at h
      cases o6 with | none => cases h | some s6 =>
      cases h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inr (.inl ⟨Nat.eq_of_beq_eq_true h7, rfl⟩)⟩
    · rw [if_neg h7] at h
      unfold PackBundle.commitBin.match_3 PackBundle.commitBin._sparseCasesOn_3 at h
      cases o6 with | none => cases h | some s6 =>
      cases o7 with | none => cases h | some s7 =>
      cases h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inr (.inr ⟨rfl, rfl⟩)⟩

private theorem commitBin_eq_raw :
    @PackBundle.commitBin =
    (fun pb R beta96 step2Neg b =>
      have flush := Nat.beq pb.slotInChunk 63
      have sh := pb.shInChunk
      have pre := pb.chirpZ
      PackBundle.commitBin.match_8 (fun _ _ _ _ _ _ => Option PackBundle)
        (pb.st0.pushBin sh flush ⟨b.r0, b.i0⟩ pre) (pb.st1.pushBin sh flush ⟨b.r1, b.i1⟩ pre)
        (pb.st2.pushBin sh flush ⟨b.r2, b.i2⟩ pre) (pb.st3.pushBin sh flush ⟨b.r3, b.i3⟩ pre)
        (pb.st4.pushBin sh flush ⟨b.r4, b.i4⟩ pre) (pb.st5.pushBin sh flush ⟨b.r5, b.i5⟩ pre)
        (fun s0 s1 s2 s3 s4 s5 =>
          PackBundle.commitBin.match_6 (fun _ => Option PackBundle)
            (pb.advanceChirp beta96 step2Neg) fun kN slN shN zN wN =>
            if Nat.ble R 6 then
              some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                     st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                     st6 := pb.st6, st7 := pb.st7 }
            else if Nat.beq R 7 then
              PackBundle.commitBin.match_1 (fun _ => Option PackBundle)
                (pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre)
                (fun s6 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                  st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                                  st6 := s6, st7 := pb.st7 })
                (fun _ => none)
            else
              PackBundle.commitBin.match_3 (fun _ _ => Option PackBundle)
                (pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre) (pb.st7.pushBin sh flush ⟨b.r7, b.i7⟩ pre)
                (fun s6 s7 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                     st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                                     st6 := s6, st7 := s7 })
                (fun _ _ => none))
        (fun _ _ _ _ _ _ => none)) := rfl

private theorem commitBin_destruct_aux {R beta96 : Nat} {pb pb' : PackBundle} {step2Neg : CN48} {b : BinAcc8}
    (hcom : (have flush := Nat.beq pb.slotInChunk 63
      have sh := pb.shInChunk
      have pre := pb.chirpZ
      PackBundle.commitBin.match_8 (fun _ _ _ _ _ _ => Option PackBundle)
        (pb.st0.pushBin sh flush ⟨b.r0, b.i0⟩ pre) (pb.st1.pushBin sh flush ⟨b.r1, b.i1⟩ pre)
        (pb.st2.pushBin sh flush ⟨b.r2, b.i2⟩ pre) (pb.st3.pushBin sh flush ⟨b.r3, b.i3⟩ pre)
        (pb.st4.pushBin sh flush ⟨b.r4, b.i4⟩ pre) (pb.st5.pushBin sh flush ⟨b.r5, b.i5⟩ pre)
        (fun s0 s1 s2 s3 s4 s5 =>
          PackBundle.commitBin.match_6 (fun _ => Option PackBundle)
            (pb.advanceChirp beta96 step2Neg) fun kN slN shN zN wN =>
            if Nat.ble R 6 then
              some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                     st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                     st6 := pb.st6, st7 := pb.st7 }
            else if Nat.beq R 7 then
              PackBundle.commitBin.match_1 (fun _ => Option PackBundle)
                (pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre)
                (fun s6 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                  st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                                  st6 := s6, st7 := pb.st7 })
                (fun _ => none)
            else
              PackBundle.commitBin.match_3 (fun _ _ => Option PackBundle)
                (pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre) (pb.st7.pushBin sh flush ⟨b.r7, b.i7⟩ pre)
                (fun s6 s7 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                     st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                                     st6 := s6, st7 := s7 })
                (fun _ _ => none))
        (fun _ _ _ _ _ _ => none)) = some pb') :
    let flush := Nat.beq pb.slotInChunk 63
    let sh := pb.shInChunk
    let pre := pb.chirpZ
    let adv := pb.advanceChirp beta96 step2Neg
    pb.st0.pushBin sh flush ⟨b.r0, b.i0⟩ pre = some pb'.st0 ∧
    pb.st1.pushBin sh flush ⟨b.r1, b.i1⟩ pre = some pb'.st1 ∧
    pb.st2.pushBin sh flush ⟨b.r2, b.i2⟩ pre = some pb'.st2 ∧
    pb.st3.pushBin sh flush ⟨b.r3, b.i3⟩ pre = some pb'.st3 ∧
    pb.st4.pushBin sh flush ⟨b.r4, b.i4⟩ pre = some pb'.st4 ∧
    pb.st5.pushBin sh flush ⟨b.r5, b.i5⟩ pre = some pb'.st5 ∧
    pb'.kIdx = adv.1 ∧ pb'.slotInChunk = adv.2.1 ∧ pb'.shInChunk = adv.2.2.1 ∧
    pb'.chirpZ = adv.2.2.2.1 ∧ pb'.chirpW = adv.2.2.2.2 ∧
    (R ≤ 6 ∨
     (R = 7 ∧ pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre = some pb'.st6) ∨
     (pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre = some pb'.st6 ∧
      pb.st7.pushBin sh flush ⟨b.r7, b.i7⟩ pre = some pb'.st7)) :=
  @commitBin_body_destruct R pb.st6 pb.st7
    (pb.st0.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r0, b.i0⟩ pb.chirpZ)
    (pb.st1.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r1, b.i1⟩ pb.chirpZ)
    (pb.st2.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r2, b.i2⟩ pb.chirpZ)
    (pb.st3.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r3, b.i3⟩ pb.chirpZ)
    (pb.st4.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r4, b.i4⟩ pb.chirpZ)
    (pb.st5.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r5, b.i5⟩ pb.chirpZ)
    (pb.st6.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r6, b.i6⟩ pb.chirpZ)
    (pb.st7.pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) ⟨b.r7, b.i7⟩ pb.chirpZ)
    (pb.advanceChirp beta96 step2Neg) pb' hcom

private theorem commitBin_destruct {R beta96 : Nat} {pb pb' : PackBundle} {step2Neg : CN48} {b : BinAcc8}
    (hcom : pb.commitBin R beta96 step2Neg b = some pb') :
    let flush := Nat.beq pb.slotInChunk 63
    let sh := pb.shInChunk
    let pre := pb.chirpZ
    let adv := pb.advanceChirp beta96 step2Neg
    pb.st0.pushBin sh flush ⟨b.r0, b.i0⟩ pre = some pb'.st0 ∧
    pb.st1.pushBin sh flush ⟨b.r1, b.i1⟩ pre = some pb'.st1 ∧
    pb.st2.pushBin sh flush ⟨b.r2, b.i2⟩ pre = some pb'.st2 ∧
    pb.st3.pushBin sh flush ⟨b.r3, b.i3⟩ pre = some pb'.st3 ∧
    pb.st4.pushBin sh flush ⟨b.r4, b.i4⟩ pre = some pb'.st4 ∧
    pb.st5.pushBin sh flush ⟨b.r5, b.i5⟩ pre = some pb'.st5 ∧
    pb'.kIdx = adv.1 ∧ pb'.slotInChunk = adv.2.1 ∧ pb'.shInChunk = adv.2.2.1 ∧
    pb'.chirpZ = adv.2.2.2.1 ∧ pb'.chirpW = adv.2.2.2.2 ∧
    (R ≤ 6 ∨
     (R = 7 ∧ pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre = some pb'.st6) ∨
     (pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre = some pb'.st6 ∧
      pb.st7.pushBin sh flush ⟨b.r7, b.i7⟩ pre = some pb'.st7)) :=
  commitBin_destruct_aux ((congrFun (congrFun (congrFun (congrFun (congrFun commitBin_eq_raw pb) R) beta96) step2Neg) b) ▸ hcom)

theorem packBundle_commitBin_good {tcR halfDuR : ℝ} {R beta96 : Nat} {step2Neg : CN48}
    {bins bins' : Nat → Finset Nat} {pb pb' : PackBundle} {b : BinAcc8}
    (hR : R ≤ 8) (hbeta : beta96 ≤ 2 ^ 99) (hkLt : pb.kIdx < 65536)
    (htc0 : 0 ≤ tcR) (htcLe : tcR ≤ 40000000001)
    (hstep : ‖cn48Val step2Neg - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R)
    (hpb : pb.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins)
    (hbinsSame : ∀ k < pb.kIdx, bins' k = bins k)
    (hnsLe : ∀ n ∈ bins' pb.kIdx, n ≤ 80000) (hcard : (bins' pb.kIdx).card ≤ 80000)
    (hb : b.Good tcR halfDuR (halfDuR + (pb.kIdx : ℝ) * (2 * halfDuR)) R (bins' pb.kIdx))
    (hcom : pb.commitBin R beta96 step2Neg b = some pb') :
    pb'.kIdx = pb.kIdx + 1 ∧ pb'.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins' := by
  have hpreErr : ‖cn48Val pb.chirpZ - expI (-((beta96 : ℝ) / Q96R) * (pb.kIdx : ℝ) ^ 2)‖ ≤ 2.63 / Q30R := by
    have hslLe : (pb.slotInChunk : ℝ) ≤ 63 := by
      have : pb.slotInChunk < 64 := by rw [hpb.1]; exact Nat.mod_lt _ (by decide)
      exact_mod_cast (show pb.slotInChunk ≤ 63 by omega)
    have h1 : 320 + 325 * (pb.slotInChunk : ℝ) + 163 * (pb.slotInChunk : ℝ) ^ 2 ≤ 320 + 325 * 63 + 163 * 63 ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg pb.slotInChunk) hslLe 2; linarith
    calc _ ≤ (320 + 325 * (pb.slotInChunk : ℝ) + 163 * (pb.slotInChunk : ℝ) ^ 2) / Q48R := hpb.2.2.2.2.1
      _ ≤ (320 + 325 * 63 + 163 * 63 ^ 2) / Q48R := div_le_div_of_nonneg_right h1 Q48R_pos.le
      _ ≤ 2.63 / Q30R := by unfold Q48R Q48 Q30R; norm_num
  have hadv := packBundle_advanceChirp_spec hbeta hkLt hstep hpb
  have hsh : pb.shInChunk = pb.slotInChunk * KRON_SLOT := hpb.2.1
  have hpush : ∀ r < R, ∀ s', (pb.getSt r).pushBin pb.shInChunk (Nat.beq pb.slotInChunk 63) (b.getR r) pb.chirpZ = some s' →
      s'.Good tcR halfDuR ((beta96 : ℝ) / Q96R) r (pb.kIdx + 1)
        (if Nat.beq pb.slotInChunk 63 then 0 else pb.slotInChunk + 1) bins' := by
    intro r hr s' hp
    rw [hsh] at hp
    exact orderPackState_pushBin_good (hpb.2.2.2.2.2 r hr) hbinsSame
      (binAcc8_norm_le hR htc0 htcLe hnsLe hcard hb hr) (hb.2.2 r hr) hpreErr hp
  obtain ⟨h0, h1, h2, h3, h4, h5, hk', hsl', hsh', hz', hw', hrest⟩ := commitBin_destruct hcom
  rcases hadvEq : pb.advanceChirp beta96 step2Neg with ⟨kN, slN, shN, zN, wN⟩
  rw [hadvEq] at hadv hk' hsl' hsh' hz' hw'
  dsimp only at hk' hsl' hsh' hz' hw'
  obtain ⟨hkN, hslN, hmodN, hshN, hwN, hzN⟩ := hadv
  refine ⟨hk'.trans hkN, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_⟩
  · rw [hsl', hk']; exact hmodN
  · rw [hsh', hsl']; exact hshN
  · rw [hk', hkN]; omega
  · rw [hw', hk', hsl']; exact hwN
  · rw [hz', hk', hsl']; exact hzN
  · rw [hk', hkN, hsl', hslN]
    match r with
    | 0 => exact hpush 0 hr pb'.st0 h0
    | 1 => exact hpush 1 hr pb'.st1 h1
    | 2 => exact hpush 2 hr pb'.st2 h2
    | 3 => exact hpush 3 hr pb'.st3 h3
    | 4 => exact hpush 4 hr pb'.st4 h4
    | 5 => exact hpush 5 hr pb'.st5 h5
    | 6 =>
      rcases hrest with hle6 | ⟨_, h6⟩ | ⟨h6, _⟩
      · omega
      · exact hpush 6 hr pb'.st6 h6
      · exact hpush 6 hr pb'.st6 h6
    | 7 =>
      rcases hrest with hle6 | ⟨heq7, _⟩ | ⟨_, h7⟩
      · omega
      · omega
      · exact hpush 7 hr pb'.st7 h7
    | _ + 8 => omega

theorem packBundle_commitZero_good {tcR halfDuR : ℝ} {R beta96 : Nat} {step2Neg : CN48}
    {bins bins' : Nat → Finset Nat} {pb : PackBundle}
    (hR : R ≤ 8) (hbeta : beta96 ≤ 2 ^ 99) (hkLt : pb.kIdx < 65536)
    (hstep : ‖cn48Val step2Neg - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R)
    (hpb : pb.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins)
    (hbinsSame : ∀ k < pb.kIdx, bins' k = bins k)
    (hbinEmpty : bins' pb.kIdx = ∅) :
    (pb.commitZero R beta96 step2Neg).kIdx = pb.kIdx + 1 ∧
    (pb.commitZero R beta96 step2Neg).Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins' := by
  have hadv := packBundle_advanceChirp_spec hbeta hkLt hstep hpb
  have hsh : pb.shInChunk = pb.slotInChunk * KRON_SLOT := hpb.2.1
  have hpush : ∀ r < R, ((pb.getSt r).pushZeroBin pb.shInChunk (Nat.beq pb.slotInChunk 63)).Good
      tcR halfDuR ((beta96 : ℝ) / Q96R) r (pb.kIdx + 1)
        (if Nat.beq pb.slotInChunk 63 then 0 else pb.slotInChunk + 1) bins' := by
    intro r hr; rw [hsh]
    exact orderPackState_pushZeroBin_good (hpb.2.2.2.2.2 r hr) hbinsSame hbinEmpty
  rcases hadvEq : pb.advanceChirp beta96 step2Neg with ⟨kN, slN, shN, zN, wN⟩
  rw [hadvEq] at hadv
  obtain ⟨hkN, hslN, hmodN, hshN, hwN, hzN⟩ := hadv
  unfold PackBundle.commitZero; rw [hadvEq]; dsimp only
  by_cases hle6 : Nat.ble R 6 = true
  · rw [if_pos hle6]
    have hR6 : R ≤ 6 := Nat.le_of_ble_eq_true hle6
    refine ⟨hkN, hmodN, hshN, by change kN ≤ 65536; omega, hwN, hzN, fun r hr => ?_⟩
    rw [hkN, hslN]
    match r with
    | 0 => exact hpush 0 hr
    | 1 => exact hpush 1 hr
    | 2 => exact hpush 2 hr
    | 3 => exact hpush 3 hr
    | 4 => exact hpush 4 hr
    | 5 => exact hpush 5 hr
    | _ + 6 => omega
  · rw [if_neg hle6]
    by_cases heq7 : Nat.beq R 7 = true
    · rw [if_pos heq7]
      have hR7 : R = 7 := Nat.eq_of_beq_eq_true heq7
      refine ⟨hkN, hmodN, hshN, by change kN ≤ 65536; omega, hwN, hzN, fun r hr => ?_⟩
      rw [hkN, hslN]
      match r with
      | 0 => exact hpush 0 hr
      | 1 => exact hpush 1 hr
      | 2 => exact hpush 2 hr
      | 3 => exact hpush 3 hr
      | 4 => exact hpush 4 hr
      | 5 => exact hpush 5 hr
      | 6 => exact hpush 6 hr
      | _ + 7 => omega
    · rw [if_neg heq7]
      refine ⟨hkN, hmodN, hshN, by change kN ≤ 65536; omega, hwN, hzN, fun r hr => ?_⟩
      rw [hkN, hslN]
      match r with
      | 0 => exact hpush 0 hr
      | 1 => exact hpush 1 hr
      | 2 => exact hpush 2 hr
      | 3 => exact hpush 3 hr
      | 4 => exact hpush 4 hr
      | 5 => exact hpush 5 hr
      | 6 => exact hpush 6 hr
      | 7 => exact hpush 7 hr
      | _ + 8 => omega

theorem padZeroBundles_good {tcR halfDuR : ℝ} {R beta96 : Nat} {step2Neg : CN48}
    (hR : R ≤ 8) (hbeta : beta96 ≤ 2 ^ 99)
    (hstep : ‖cn48Val step2Neg - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R) :
    ∀ (rem : Nat) (bins : Nat → Finset Nat) (pb : PackBundle),
      pb.kIdx + rem ≤ 65536 →
      (∀ k, pb.kIdx ≤ k → k < pb.kIdx + rem → bins k = ∅) →
      pb.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins →
      (padZeroBundles R beta96 step2Neg rem pb).kIdx = pb.kIdx + rem ∧
      (padZeroBundles R beta96 step2Neg rem pb).Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins
  | 0, _, pb, _, _, hpb => ⟨rfl, hpb⟩
  | rem + 1, bins, pb, hkLe, hempty, hpb => by
    unfold padZeroBundles
    have ⟨hk1, hpb1⟩ := packBundle_commitZero_good hR hbeta (by omega) hstep hpb
      (fun _ _ => rfl) (hempty pb.kIdx le_rfl (by omega))
    have ⟨hk2, hpb2⟩ := padZeroBundles_good hR hbeta hstep rem bins (pb.commitZero R beta96 step2Neg)
      (by omega) (fun k hlo hhi => hempty k (by omega) (by omega)) hpb1
    exact ⟨by omega, hpb2⟩

private theorem brecOn_succ_elim {motive : Nat → Type} {P : Prop}
    (F : (n : Nat) → Nat.below (motive := motive) n → motive n) (k : Nat)
    (h : ∀ (p : Nat.below (motive := motive) (k + 1)),
      p.1 = Nat.brecOn (motive := motive) k F →
      Nat.brecOn (motive := motive) (k + 1) F = F (k + 1) p → P) : P := by
  have ⟨rest, heq⟩ : ∃ rest,
      Nat.brecOn (motive := motive) (k + 1) F = F (k + 1) ⟨Nat.brecOn (motive := motive) k F, rest⟩ :=
    ⟨_, rfl⟩
  exact h ⟨Nat.brecOn (motive := motive) k F, rest⟩ rfl heq

private theorem advanceBinPack_eq_brec (du96 maxGap96 R beta96 : Nat) (step2Neg : CN48) (lg96 k uk96 : Nat)
    (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle) :
    advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 k uk96 nonempty cur pb =
      Nat.brecOn (motive := fun _ => Nat → Bool → BinAcc8 → PackBundle → Option (Nat × Nat × Bool × BinAcc8 × PackBundle))
        k (advanceBinPack._f du96 maxGap96 R beta96 step2Neg lg96) uk96 nonempty cur pb := by
  set_option smartUnfolding false in rfl

private theorem sieveBinPackAux_eq_brec (tcNum tShift d halfNu R beta96 : Nat) (sp : SmallPrimes)
    (step2Neg : CN48) (du96 maxGap96 invHalfDu48 nRem n prevLg : Nat) (t : FreqTree4)
    (kRem uk96 : Nat) (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle) :
    sieveBinPackAux tcNum tShift d halfNu R beta96 sp step2Neg du96 maxGap96 invHalfDu48
        nRem n prevLg t kRem uk96 nonempty cur pb =
      Nat.brecOn (motive := fun _ => Nat → Nat → FreqTree4 → Nat → Nat → Bool → BinAcc8 → PackBundle → Option PackBundle)
        nRem (sieveBinPackAux._f tcNum tShift d halfNu R beta96 sp step2Neg du96 maxGap96 invHalfDu48)
        n prevLg t kRem uk96 nonempty cur pb := by
  set_option smartUnfolding false in rfl

section RawDestruct
set_option cleanup.letToHave false

set_option linter.auxLemma false
private def advSucc_raw (du96 maxGap96 : Nat) (lg96 kRem uk96 : Nat)
    (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle)
    (o : Option PackBundle) (pbZ : PackBundle)
    (g : Nat → Bool → BinAcc8 → PackBundle → Option (Nat × Nat × Bool × BinAcc8 × PackBundle)) :
    Option (Nat × Nat × Bool × BinAcc8 × PackBundle) :=
  if lg96.ble (uk96.add maxGap96) = true then
    if uk96.ble (lg96.add maxGap96) = true then some (kRem.add 1, uk96, nonempty, cur, pb)
    else none
  else if nonempty = true then
    advanceBinPack.match_1
      (fun _ => Option (Nat × Nat × Bool × BinAcc8 × PackBundle))
      o (fun _ => none) fun pb1 =>
      g (uk96.add du96) false BinAcc8.zero pb1
  else
    let pb1 := pbZ
    g (uk96.add du96) false BinAcc8.zero pb1

private theorem advanceBinPack_f_succ_eq_p
    (du96 maxGap96 R beta96 : Nat) (step2Neg : CN48) (lg96 kRem uk96 : Nat)
    (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle)
    (p : Nat.below (motive := fun _ => Nat → Bool → BinAcc8 → PackBundle → Option (Nat × Nat × Bool × BinAcc8 × PackBundle)) (kRem + 1)) :
    advanceBinPack._f du96 maxGap96 R beta96 step2Neg lg96 (kRem + 1) p uk96 nonempty cur pb =
    advSucc_raw du96 maxGap96 lg96 kRem uk96 nonempty cur pb
      (pb.commitBin R beta96 step2Neg cur) (pb.commitZero R beta96 step2Neg) p.1 := by
  have hab : p.1 = p.1 := rfl
  conv at hab => lhs; delta PProd.fst
  have h2 := congrArg (advSucc_raw du96 maxGap96 lg96 kRem uk96 nonempty cur pb
    (pb.commitBin R beta96 step2Neg cur) (pb.commitZero R beta96 step2Neg)) hab
  exact Eq.trans rfl h2

private theorem advSucc_raw_destruct {du96 maxGap96 lg96 kRem uk96 : Nat}
    {nonempty : Bool} {cur : BinAcc8} {pb : PackBundle}
    {o : Option PackBundle} {pbZ : PackBundle}
    {g : Nat → Bool → BinAcc8 → PackBundle → Option (Nat × Nat × Bool × BinAcc8 × PackBundle)}
    {res : Nat × Nat × Bool × BinAcc8 × PackBundle}
    (h : advSucc_raw du96 maxGap96 lg96 kRem uk96 nonempty cur pb o pbZ g = some res) :
    (lg96 ≤ uk96 + maxGap96 ∧ uk96 ≤ lg96 + maxGap96 ∧ res = (kRem + 1, uk96, nonempty, cur, pb)) ∨
    (nonempty = true ∧ ∃ pb1, o = some pb1 ∧
      g (Nat.add uk96 du96) false BinAcc8.zero pb1 = some res) ∨
    (nonempty = false ∧
      g (Nat.add uk96 du96) false BinAcc8.zero pbZ = some res) := by
  unfold advSucc_raw at h
  by_cases hle1 : lg96.ble (uk96.add maxGap96) = true
  · simp only [hle1, ↓reduceIte] at h
    by_cases hle2 : uk96.ble (lg96.add maxGap96) = true
    · simp only [hle2, ↓reduceIte] at h; cases h
      exact .inl ⟨Nat.le_of_ble_eq_true hle1, Nat.le_of_ble_eq_true hle2, rfl⟩
    · simp only [hle2] at h; cases h
  · simp only [hle1] at h
    by_cases hne : nonempty = true
    · simp only [hne, ↓reduceIte] at h
      cases o with
      | none => cases h
      | some pb1 => exact .inr (.inl ⟨hne, pb1, rfl, h⟩)
    · simp only [hne] at h
      exact .inr (.inr ⟨Bool.eq_false_iff.mpr hne, h⟩)

private theorem advanceBinPack_succ_destruct {du96 maxGap96 R beta96 : Nat} {step2Neg : CN48}
    {lg96 kRem uk96 : Nat} {nonempty : Bool} {cur : BinAcc8} {pb : PackBundle}
    {res : Nat × Nat × Bool × BinAcc8 × PackBundle}
    (h : advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 (kRem + 1) uk96 nonempty cur pb = some res) :
    (lg96 ≤ uk96 + maxGap96 ∧ uk96 ≤ lg96 + maxGap96 ∧ res = (kRem + 1, uk96, nonempty, cur, pb)) ∨
    (nonempty = true ∧ ∃ pb1, pb.commitBin R beta96 step2Neg cur = some pb1 ∧
      advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 kRem (Nat.add uk96 du96) false BinAcc8.zero pb1 = some res) ∨
    (nonempty = false ∧
      advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 kRem (Nat.add uk96 du96) false BinAcc8.zero
        (pb.commitZero R beta96 step2Neg) = some res) :=
  brecOn_succ_elim
    (motive := fun _ => Nat → Bool → BinAcc8 → PackBundle → Option (Nat × Nat × Bool × BinAcc8 × PackBundle))
    (advanceBinPack._f du96 maxGap96 R beta96 step2Neg lg96) kRem fun p hp hbrec => by
    have h1 := (advanceBinPack_eq_brec du96 maxGap96 R beta96 step2Neg lg96 (kRem + 1) uk96 nonempty cur pb).trans
      (congrFun (congrFun (congrFun (congrFun hbrec uk96) nonempty) cur) pb)
    have h2 := advanceBinPack_f_succ_eq_p du96 maxGap96 R beta96 step2Neg lg96 kRem uk96 nonempty cur pb p
    have hrecEq : p.1 = advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 kRem :=
      hp.trans (funext fun u => funext fun ne => funext fun c => funext fun pb0 =>
        (advanceBinPack_eq_brec du96 maxGap96 R beta96 step2Neg lg96 kRem u ne c pb0).symm)
    have h3 := congrArg (advSucc_raw du96 maxGap96 lg96 kRem uk96 nonempty cur pb
      (pb.commitBin R beta96 step2Neg cur) (pb.commitZero R beta96 step2Neg)) hrecEq
    exact advSucc_raw_destruct ((h1.trans (h2.trans h3)) ▸ h)

private def sieveZero_raw (R beta96 : Nat) (step2Neg : CN48) (kRem : Nat)
    (nonempty : Bool) (o : Option PackBundle) (pbZ : PackBundle) : Option PackBundle :=
  let pb1? := if nonempty = true then o else some pbZ
  advanceBinPack.match_1 (fun _ => Option PackBundle) pb1? (fun _ => none) fun pb1 =>
    some (padZeroBundles R beta96 step2Neg kRem pb1)

private theorem sieveZero_raw_eq (tcNum tShift d halfNu R beta96 : Nat) (sp : SmallPrimes)
    (step2Neg : CN48) (du96 maxGap96 invHalfDu48 n prevLg : Nat) (t : FreqTree4)
    (kRem uk96 : Nat) (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle) :
    sieveBinPackAux tcNum tShift d halfNu R beta96 sp step2Neg du96 maxGap96 invHalfDu48
      0 n prevLg t kRem uk96 nonempty cur pb =
    sieveZero_raw R beta96 step2Neg kRem nonempty
      (pb.commitBin R beta96 step2Neg cur) (pb.commitZero R beta96 step2Neg) := rfl

private theorem sieveZero_raw_destruct {R beta96 : Nat} {step2Neg : CN48} {kRem : Nat}
    {nonempty : Bool} {o : Option PackBundle} {pbZ pbOut : PackBundle}
    (h : sieveZero_raw R beta96 step2Neg kRem nonempty o pbZ = some pbOut) :
    (nonempty = true ∧ ∃ pb1, o = some pb1 ∧ pbOut = padZeroBundles R beta96 step2Neg kRem pb1) ∨
    (nonempty = false ∧ pbOut = padZeroBundles R beta96 step2Neg kRem pbZ) := by
  unfold sieveZero_raw at h
  by_cases hne : nonempty = true
  · simp only [hne, ↓reduceIte] at h
    cases o with
    | none => cases h
    | some pb1 => cases h; exact .inl ⟨hne, pb1, rfl, rfl⟩
  · simp only [hne] at h; cases h
    exact .inr ⟨Bool.eq_false_iff.mpr hne, rfl⟩

private theorem sieveBinPackAux_zero_destruct {tcNum tShift d halfNu R beta96 : Nat} {sp : SmallPrimes}
    {step2Neg : CN48} {du96 maxGap96 invHalfDu48 n prevLg : Nat} {t : FreqTree4}
    {kRem uk96 : Nat} {nonempty : Bool} {cur : BinAcc8} {pb pbOut : PackBundle}
    (h : sieveBinPackAux tcNum tShift d halfNu R beta96 sp step2Neg du96 maxGap96 invHalfDu48
      0 n prevLg t kRem uk96 nonempty cur pb = some pbOut) :
    (nonempty = true ∧ ∃ pb1, pb.commitBin R beta96 step2Neg cur = some pb1 ∧
      pbOut = padZeroBundles R beta96 step2Neg kRem pb1) ∨
    (nonempty = false ∧ pbOut = padZeroBundles R beta96 step2Neg kRem (pb.commitZero R beta96 step2Neg)) :=
  sieveZero_raw_destruct (sieveZero_raw_eq tcNum tShift d halfNu R beta96 sp step2Neg
    du96 maxGap96 invHalfDu48 n prevLg t kRem uk96 nonempty cur pb ▸ h)

private def sieveSucc_raw (d halfNu R invHalfDu48 n : Nat) (t : FreqTree4)
    (kRem uk96 : Nat) (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle)
    (nextOpt : Option OSKernel.FreqEntry)
    (advFn : Nat → Nat → Nat → Bool → BinAcc8 → PackBundle → Option (Nat × Nat × Bool × BinAcc8 × PackBundle))
    (g : Nat → Nat → FreqTree4 → Nat → Nat → Bool → BinAcc8 → PackBundle → Option PackBundle) :
    Option PackBundle :=
  sieveBinPackAux.match_3 (fun _ => Option PackBundle) nextOpt (fun _ => none) fun e =>
    let t1 := if n.ble halfNu = true then FreqTree4.set d t n e else t
    sieveBinPackAux.match_1 (fun _ => Option PackBundle)
      (advFn e.lg kRem uk96 nonempty cur pb) (fun _ => none)
      fun kRem1 uk961 _fst cur1 pb1 =>
      let x48 :=
        if uk961.ble e.lg = true then
          B48.add (((e.lg.sub uk961).mul invHalfDu48).shiftRight 96)
        else
          B48.sub (((uk961.sub e.lg).mul invHalfDu48).shiftRight 96)
      let cur2 := cur1.addTerm R x48 e.rot
      g (n.add 1) e.lg t1 kRem1 uk961 true cur2 pb1

private theorem sieveBinPackAux_f_succ_eq_p
    (tcNum tShift d halfNu R beta96 : Nat) (sp : SmallPrimes) (step2Neg : CN48)
    (du96 maxGap96 invHalfDu48 nRem n prevLg : Nat) (t : FreqTree4)
    (kRem uk96 : Nat) (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle)
    (p : Nat.below (motive := fun _ => Nat → Nat → FreqTree4 → Nat → Nat → Bool → BinAcc8 → PackBundle → Option PackBundle) (nRem + 1)) :
    sieveBinPackAux._f tcNum tShift d halfNu R beta96 sp step2Neg du96 maxGap96 invHalfDu48
      (nRem + 1) p n prevLg t kRem uk96 nonempty cur pb =
    sieveSucc_raw d halfNu R invHalfDu48 n t kRem uk96 nonempty cur pb
      (nextFreqEntry tcNum tShift d sp t n prevLg)
      (advanceBinPack du96 maxGap96 R beta96 step2Neg) p.1 := by
  have hab : p.1 = p.1 := rfl
  conv at hab => lhs; delta PProd.fst
  have h2 := congrArg (sieveSucc_raw d halfNu R invHalfDu48 n t kRem uk96 nonempty cur pb
    (nextFreqEntry tcNum tShift d sp t n prevLg)
    (advanceBinPack du96 maxGap96 R beta96 step2Neg)) hab
  exact Eq.trans rfl h2

private theorem sieveSucc_raw_destruct {d halfNu R invHalfDu48 n : Nat} {t : FreqTree4}
    {kRem uk96 : Nat} {nonempty : Bool} {cur : BinAcc8} {pb pbOut : PackBundle}
    {nextOpt : Option OSKernel.FreqEntry}
    {advFn : Nat → Nat → Nat → Bool → BinAcc8 → PackBundle → Option (Nat × Nat × Bool × BinAcc8 × PackBundle)}
    {g : Nat → Nat → FreqTree4 → Nat → Nat → Bool → BinAcc8 → PackBundle → Option PackBundle}
    (h : sieveSucc_raw d halfNu R invHalfDu48 n t kRem uk96 nonempty cur pb nextOpt advFn g = some pbOut) :
    ∃ e kRem1 uk961 ne1 cur1 pb1,
      nextOpt = some e ∧
      advFn e.lg kRem uk96 nonempty cur pb = some (kRem1, uk961, ne1, cur1, pb1) ∧
      g (Nat.add n 1) e.lg (if Nat.ble n halfNu then FreqTree4.set d t n e else t) kRem1 uk961 true
        (cur1.addTerm R
          (if Nat.ble uk961 e.lg then Nat.add B48 (Nat.shiftRight (Nat.mul (Nat.sub e.lg uk961) invHalfDu48) 96)
           else Nat.sub B48 (Nat.shiftRight (Nat.mul (Nat.sub uk961 e.lg) invHalfDu48) 96)) e.rot) pb1 = some pbOut := by
  unfold sieveSucc_raw at h
  cases nextOpt with
  | none => cases h
  | some e =>
    dsimp only at h
    cases hadv : advFn e.lg kRem uk96 nonempty cur pb with
    | none => rw [hadv] at h; cases h
    | some v =>
      rcases v with ⟨kRem1, uk961, ne1, cur1, pb1⟩
      rw [hadv] at h
      exact ⟨e, kRem1, uk961, ne1, cur1, pb1, rfl, hadv, h⟩

private theorem sieveBinPackAux_succ_destruct {tcNum tShift d halfNu R beta96 : Nat} {sp : SmallPrimes}
    {step2Neg : CN48} {du96 maxGap96 invHalfDu48 nRem n prevLg : Nat} {t : FreqTree4}
    {kRem uk96 : Nat} {nonempty : Bool} {cur : BinAcc8} {pb pbOut : PackBundle}
    (h : sieveBinPackAux tcNum tShift d halfNu R beta96 sp step2Neg du96 maxGap96 invHalfDu48
      (nRem + 1) n prevLg t kRem uk96 nonempty cur pb = some pbOut) :
    ∃ e kRem1 uk961 ne1 cur1 pb1,
      nextFreqEntry tcNum tShift d sp t n prevLg = some e ∧
      advanceBinPack du96 maxGap96 R beta96 step2Neg e.lg kRem uk96 nonempty cur pb = some (kRem1, uk961, ne1, cur1, pb1) ∧
      sieveBinPackAux tcNum tShift d halfNu R beta96 sp step2Neg du96 maxGap96 invHalfDu48
        nRem (Nat.add n 1) e.lg (if Nat.ble n halfNu then FreqTree4.set d t n e else t) kRem1 uk961 true
        (cur1.addTerm R
          (if Nat.ble uk961 e.lg then Nat.add B48 (Nat.shiftRight (Nat.mul (Nat.sub e.lg uk961) invHalfDu48) 96)
           else Nat.sub B48 (Nat.shiftRight (Nat.mul (Nat.sub uk961 e.lg) invHalfDu48) 96)) e.rot) pb1 = some pbOut :=
  brecOn_succ_elim
    (motive := fun _ => Nat → Nat → FreqTree4 → Nat → Nat → Bool → BinAcc8 → PackBundle → Option PackBundle)
    (sieveBinPackAux._f tcNum tShift d halfNu R beta96 sp step2Neg du96 maxGap96 invHalfDu48) nRem fun p hp hbrec => by
    have h1 := (sieveBinPackAux_eq_brec tcNum tShift d halfNu R beta96 sp step2Neg du96 maxGap96 invHalfDu48
        (nRem + 1) n prevLg t kRem uk96 nonempty cur pb).trans
      (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun hbrec n) prevLg) t) kRem) uk96) nonempty) cur) pb)
    have h2 := sieveBinPackAux_f_succ_eq_p tcNum tShift d halfNu R beta96 sp step2Neg
      du96 maxGap96 invHalfDu48 nRem n prevLg t kRem uk96 nonempty cur pb p
    have hrecEq : p.1 = sieveBinPackAux tcNum tShift d halfNu R beta96 sp step2Neg du96 maxGap96 invHalfDu48 nRem :=
      hp.trans (funext fun a => funext fun b => funext fun c => funext fun d1 => funext fun e => funext fun f => funext fun g => funext fun h0 =>
        (sieveBinPackAux_eq_brec tcNum tShift d halfNu R beta96 sp step2Neg du96 maxGap96 invHalfDu48 nRem a b c d1 e f g h0).symm)
    have h3 := congrArg (sieveSucc_raw d halfNu R invHalfDu48 n t kRem uk96 nonempty cur pb
      (nextFreqEntry tcNum tShift d sp t n prevLg)
      (advanceBinPack du96 maxGap96 R beta96 step2Neg)) hrecEq
    exact sieveSucc_raw_destruct ((h1.trans (h2.trans h3)) ▸ h)

end RawDestruct

private theorem advanceBinPack_zero_eq (du96 maxGap96 R beta96 : Nat) (step2Neg : CN48) (lg96 uk96 : Nat)
    (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle) :
    advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 0 uk96 nonempty cur pb =
    (if (lg96.ble (uk96.add maxGap96) && uk96.ble (lg96.add maxGap96)) = true then
      some (0, uk96, nonempty, cur, pb)
    else none) := rfl

private theorem advanceBinPack_zero_destruct {du96 maxGap96 R beta96 : Nat} {step2Neg : CN48}
    {lg96 uk96 : Nat} {nonempty : Bool} {cur : BinAcc8} {pb : PackBundle}
    {res : Nat × Nat × Bool × BinAcc8 × PackBundle}
    (h : advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 0 uk96 nonempty cur pb = some res) :
    lg96 ≤ uk96 + maxGap96 ∧ uk96 ≤ lg96 + maxGap96 ∧ res = (0, uk96, nonempty, cur, pb) := by
  rw [advanceBinPack_zero_eq] at h
  by_cases hc : (lg96.ble (uk96.add maxGap96) && uk96.ble (lg96.add maxGap96)) = true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at h
    simp only [Bool.and_eq_true] at hc
    exact ⟨Nat.le_of_ble_eq_true hc.1, Nat.le_of_ble_eq_true hc.2, h.symm⟩
  · simp only [hc] at h; cases h

theorem advanceBinPack_spec {tcR halfDuR : ℝ} {du96 maxGap96 R beta96 K : Nat}
    {step2Neg : CN48}
    (hR : R ≤ 8) (hK : K ≤ 65536) (hbeta : beta96 ≤ 2 ^ 99)
    (htc0 : 0 ≤ tcR) (htcLe : tcR ≤ 40000000001)
    (hstep : ‖cn48Val step2Neg - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R)
    (hduEq : du96 = 2 * (du96 / 2))
    (hduR : (du96 : ℝ) / Q96R = 2 * halfDuR) :
    ∀ (lg96 kRem uk96 : Nat) (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle)
      (bins : Nat → Finset Nat) (curNs : Finset Nat)
      (kRem' uk96' : Nat) (nonempty' : Bool) (cur' : BinAcc8) (pb' : PackBundle),
      pb.kIdx + kRem + 1 = K →
      uk96 = du96 / 2 + pb.kIdx * du96 →
      (nonempty = false → curNs = ∅) →
      (∀ m ∈ curNs, m ≤ 80000) → curNs.card ≤ 80000 →
      cur.Good tcR halfDuR (halfDuR + (pb.kIdx : ℝ) * (2 * halfDuR)) R curNs →
      pb.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins →
      advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 kRem uk96 nonempty cur pb =
        some (kRem', uk96', nonempty', cur', pb') →
      ∃ (bins' : Nat → Finset Nat) (curNs' : Finset Nat),
        pb.kIdx ≤ pb'.kIdx ∧
        pb'.kIdx + kRem' + 1 = K ∧
        uk96' = du96 / 2 + pb'.kIdx * du96 ∧
        lg96 ≤ uk96' + maxGap96 ∧ uk96' ≤ lg96 + maxGap96 ∧
        (∀ k < pb.kIdx, bins' k = bins k) ∧
        (pb'.kIdx = pb.kIdx ∧ curNs' = curNs ∨
         pb.kIdx < pb'.kIdx ∧ bins' pb.kIdx = curNs ∧
         (∀ k, pb.kIdx < k → k < pb'.kIdx → bins' k = ∅) ∧ curNs' = ∅) ∧
        cur'.Good tcR halfDuR (halfDuR + (pb'.kIdx : ℝ) * (2 * halfDuR)) R curNs' ∧
        pb'.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins' := by
  intro lg96 kRem
  induction kRem with
  | zero =>
    intro uk96 nonempty cur pb bins curNs kRem' uk96' nonempty' cur' pb' hkSum huk _ _ _ hcur hpb h
    obtain ⟨h1, h2, hEq⟩ := advanceBinPack_zero_destruct h
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨bins, curNs, le_rfl, hkSum, huk, h1, h2,
      fun _ _ => rfl, .inl ⟨rfl, rfl⟩, hcur, hpb⟩
  | succ kRem ih =>
    intro uk96 nonempty cur pb bins curNs kRem' uk96' nonempty' cur' pb' hkSum huk hne0 hcurLe hcurCard hcur hpb h
    rcases advanceBinPack_succ_destruct h with
      ⟨hle1, hle2, hEq⟩ | ⟨hne, pb1, hcom, hrec⟩ | ⟨hneF, hrec⟩
    · simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨bins, curNs, le_rfl, hkSum, huk, hle1, hle2,
        fun _ _ => rfl, .inl ⟨rfl, rfl⟩, hcur, hpb⟩
    · let bins1 : Nat → Finset Nat := fun k => if k = pb.kIdx then curNs else bins k
      have ⟨hk1, hpb1⟩ := packBundle_commitBin_good (bins' := bins1) hR hbeta (by omega) htc0 htcLe hstep hpb
        (fun k hk => by simp [bins1, hk.ne]) (by simpa [bins1] using hcurLe)
        (by simpa [bins1] using hcurCard) (by simpa [bins1] using hcur) hcom
      have hzeroGood : BinAcc8.zero.Good tcR halfDuR (halfDuR + (pb1.kIdx : ℝ) * (2 * halfDuR)) R ∅ :=
        ⟨by simp, by simp, fun r _ => by simp [BinAcc8.getR_zero, cn48Val_zero, binTarget, binSieveErr]⟩
      have huk1 : Nat.add uk96 du96 = du96 / 2 + pb1.kIdx * du96 := by
        rw [nat_add_eq, huk, hk1]; ring
      obtain ⟨bins', curNs', hleIdx, hkSum', huk', hg1, hg2, hsame1, hcases, hcur', hpb'⟩ :=
        ih (Nat.add uk96 du96) false BinAcc8.zero pb1 bins1 ∅ kRem' uk96' nonempty' cur' pb'
          (by omega) huk1 (fun _ => rfl) (by simp) (by simp) hzeroGood hpb1 hrec
      refine ⟨bins', curNs', by omega, hkSum', huk', hg1, hg2,
        fun k hk => by rw [hsame1 k (by omega)]; simp [bins1, hk.ne], .inr ?_, hcur', hpb'⟩
      rcases hcases with ⟨heq1, hns1⟩ | ⟨hlt1, hbp1, hem1, hns1⟩
      · refine ⟨by omega, ?_, fun k h1 h2 => by omega, hns1⟩
        rw [hsame1 pb.kIdx (by omega)]; simp [bins1]
      · refine ⟨by omega, ?_, fun k h1 h2 => ?_, hns1⟩
        · rw [hsame1 pb.kIdx (by omega)]; simp [bins1]
        · by_cases hEq : k = pb1.kIdx
          · rw [hEq, hbp1]
          · exact hem1 k (by omega) h2
    · have hcurEmpty : curNs = ∅ := hne0 hneF
      let bins1 : Nat → Finset Nat := fun k => if k = pb.kIdx then ∅ else bins k
      have ⟨hk1, hpb1⟩ := packBundle_commitZero_good (bins' := bins1) hR hbeta (by omega) hstep hpb
        (fun k hk => by simp [bins1, hk.ne]) (by simp [bins1])
      set pb1 := pb.commitZero R beta96 step2Neg
      have hzeroGood : BinAcc8.zero.Good tcR halfDuR (halfDuR + (pb1.kIdx : ℝ) * (2 * halfDuR)) R ∅ :=
        ⟨by simp, by simp, fun r _ => by simp [BinAcc8.getR_zero, cn48Val_zero, binTarget, binSieveErr]⟩
      have huk1 : Nat.add uk96 du96 = du96 / 2 + pb1.kIdx * du96 := by
        rw [nat_add_eq, huk, hk1]; ring
      obtain ⟨bins', curNs', hleIdx, hkSum', huk', hg1, hg2, hsame1, hcases, hcur', hpb'⟩ :=
        ih (Nat.add uk96 du96) false BinAcc8.zero pb1 bins1 ∅ kRem' uk96' nonempty' cur' pb'
          (by omega) huk1 (fun _ => rfl) (by simp) (by simp) hzeroGood hpb1 hrec
      refine ⟨bins', curNs', by omega, hkSum', huk', hg1, hg2,
        fun k hk => by rw [hsame1 k (by omega)]; simp [bins1, hk.ne], .inr ?_, hcur', hpb'⟩
      rcases hcases with ⟨heq1, hns1⟩ | ⟨hlt1, hbp1, hem1, hns1⟩
      · refine ⟨by omega, ?_, fun k h1 h2 => by omega, hns1⟩
        rw [hsame1 pb.kIdx (by omega), hcurEmpty]; simp [bins1]
      · refine ⟨by omega, ?_, fun k h1 h2 => ?_, hns1⟩
        · rw [hsame1 pb.kIdx (by omega), hcurEmpty]; simp [bins1]
        · by_cases hEq : k = pb1.kIdx
          · rw [hEq, hbp1]
          · exact hem1 k (by omega) h2

private theorem packBundle_advanceChirp_kIdx (pb : PackBundle) (beta96 : Nat) (step2Neg : CN48) :
    (pb.advanceChirp beta96 step2Neg).1 = pb.kIdx + 1 := by
  unfold PackBundle.advanceChirp; dsimp only
  by_cases h : Nat.beq (Nat.add pb.slotInChunk 1) 64 = true
  · simp only [h, ↓reduceIte]
  · simp only [h]; rfl

private theorem packBundle_commitBin_kIdx {pb pb1 : PackBundle} {R beta96 : Nat} {step2Neg : CN48} {cur : BinAcc8}
    (hcom : pb.commitBin R beta96 step2Neg cur = some pb1) : pb1.kIdx = pb.kIdx + 1 :=
  (commitBin_destruct hcom).2.2.2.2.2.2.1.trans (packBundle_advanceChirp_kIdx pb beta96 step2Neg)

private theorem packBundle_commitZero_kIdx (pb : PackBundle) (R beta96 : Nat) (step2Neg : CN48) :
    (pb.commitZero R beta96 step2Neg).kIdx = pb.kIdx + 1 := by
  have hadv1 := packBundle_advanceChirp_kIdx pb beta96 step2Neg
  rcases hadvEq : pb.advanceChirp beta96 step2Neg with ⟨kN, slN, shN, zN, wN⟩
  rw [hadvEq] at hadv1
  unfold PackBundle.commitZero; rw [hadvEq]; dsimp only
  by_cases h6 : Nat.ble R 6 = true
  · rw [if_pos h6]; exact hadv1
  · rw [if_neg h6]
    by_cases h7 : Nat.beq R 7 = true
    · rw [if_pos h7]; exact hadv1
    · rw [if_neg h7]; exact hadv1

/-- Lightweight helper extracting `uk96'` and `lg96 ≤ uk96' + maxGap96` from `advanceBinPack`. -/
private theorem advanceBinPack_uk_spec {du96 maxGap96 R beta96 K : Nat} {step2Neg : CN48}
    (hduEq : du96 = 2 * (du96 / 2)) :
    ∀ (lg96 kRem uk96 : Nat) (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle)
      (kRem' uk96' : Nat) (nonempty' : Bool) (cur' : BinAcc8) (pb' : PackBundle),
      pb.kIdx + kRem + 1 = K →
      uk96 = du96 / 2 + pb.kIdx * du96 →
      advanceBinPack du96 maxGap96 R beta96 step2Neg lg96 kRem uk96 nonempty cur pb =
        some (kRem', uk96', nonempty', cur', pb') →
      pb'.kIdx + kRem' + 1 = K ∧ uk96' = du96 / 2 + pb'.kIdx * du96 ∧ lg96 ≤ uk96' + maxGap96 := by
  intro lg96 kRem
  induction kRem with
  | zero =>
    intro uk96 nonempty cur pb kRem' uk96' nonempty' cur' pb' hkSum huk h
    obtain ⟨h1, _, hEq⟩ := advanceBinPack_zero_destruct h
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨hkSum, huk, h1⟩
  | succ kRem ih =>
    intro uk96 nonempty cur pb kRem' uk96' nonempty' cur' pb' hkSum huk h
    rcases advanceBinPack_succ_destruct h with
      ⟨hle1, _, hEq⟩ | ⟨_, pb1, hcom, hrec⟩ | ⟨_, hrec⟩
    · simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨hkSum, huk, hle1⟩
    · have hk1 : pb1.kIdx = pb.kIdx + 1 := packBundle_commitBin_kIdx hcom
      have huk1 : Nat.add uk96 du96 = du96 / 2 + pb1.kIdx * du96 := by
        rw [nat_add_eq, huk, hk1]; ring
      exact ih (Nat.add uk96 du96) false BinAcc8.zero pb1 kRem' uk96' nonempty' cur' pb'
        (by omega) huk1 hrec
    · set pb1 := pb.commitZero R beta96 step2Neg
      have hk1 : pb1.kIdx = pb.kIdx + 1 := packBundle_commitZero_kIdx pb R beta96 step2Neg
      have huk1 : Nat.add uk96 du96 = du96 / 2 + pb1.kIdx * du96 := by
        rw [nat_add_eq, huk, hk1]; ring
      exact ih (Nat.add uk96 du96) false BinAcc8.zero pb1 kRem' uk96' nonempty' cur' pb'
        (by omega) huk1 hrec

/-- Unconditional lower bound `2^77 ≤ halfDu96` from `sieveBinPackAux` succeeding with `2 ≤ ν`! -/
theorem sieve_halfDu_lb {tcNum tShift d R beta96 K du96 maxGap96 invHalfDu48 ν : Nat}
    {sp : SmallPrimes} {step2Neg : CN48} {pbOut : PackBundle}
    (hν : 2 ≤ ν) (hK1 : 1 ≤ K) (hKLe : K ≤ 65536) (hd : Nat.shiftRight ν 1 < 4 ^ d)
    (hduEq : du96 = 2 * (du96 / 2))
    (hgap : maxGap96 ≤ du96 / 2 + (du96 / 2) / 1024)
    (h : sieveBinPackAux tcNum tShift d (Nat.shiftRight ν 1) R beta96 sp step2Neg
          du96 maxGap96 invHalfDu48 ν 1 0 (FreqTree4.empty d) (K - 1) (du96 / 2) false
          BinAcc8.zero (PackBundle.init beta96) = some pbOut) :
    2 ^ 77 ≤ du96 / 2 := by
  have hνSplit : ∃ m, ν = m + 2 := ⟨ν - 2, by omega⟩
  obtain ⟨m, rfl⟩ := hνSplit
  obtain ⟨e1, kRem1, uk1, ne1, cur1, pb1, hnext1, hadv1, hrec1⟩ := sieveBinPackAux_succ_destruct h
  have hnext1Eq : nextFreqEntry tcNum tShift d sp (FreqTree4.empty d) 1 0 = some ⟨0, CN48.one⟩ := by
    unfold nextFreqEntry; rfl
  rw [hnext1Eq] at hnext1; cases hnext1
  have hhalfGe1 : 1 ≤ Nat.shiftRight (m + 2) 1 := by rw [nat_shiftRight_div]; omega
  have hble1 : Nat.ble 1 (Nat.shiftRight (m + 2) 1) = true := Nat.ble_eq.mpr hhalfGe1
  simp only [hble1, ↓reduceIte] at hrec1
  have ⟨hk1, huk1, _⟩ := advanceBinPack_uk_spec (K := K) hduEq 0 (K - 1) (du96 / 2) false BinAcc8.zero
    (PackBundle.init beta96) kRem1 uk1 ne1 cur1 pb1 (by simp [PackBundle.init]; omega)
    (by simp [PackBundle.init]) hadv1
  obtain ⟨e2, kRem2, uk2, ne2, cur2, pb2, hnext2, hadv2, _⟩ := sieveBinPackAux_succ_destruct hrec1
  have hget1 : ((FreqTree4.empty d).set d 1 (OSKernel.FreqEntry.mk 0 CN48.one)).get d 1 =
      some (OSKernel.FreqEntry.mk 0 CN48.one) :=
    FreqTree4.get_set_eq d (FreqTree4.empty d) 1 (OSKernel.FreqEntry.mk 0 CN48.one)
      (FreqTree4.empty_full d) (by omega)
  have hnext2Eq : nextFreqEntry tcNum tShift d sp ((FreqTree4.empty d).set d 1 (OSKernel.FreqEntry.mk 0 CN48.one)) (Nat.add 1 1) 0 =
      some (OSKernel.FreqEntry.mk (Nat.add 0 log2_96) (CN48.mul sp.r2 CN48.one)) := by
    unfold nextFreqEntry; dsimp only
    change (match ((FreqTree4.empty d).set d 1 (OSKernel.FreqEntry.mk 0 CN48.one)).get d 1 with
      | some em => some (OSKernel.FreqEntry.mk (Nat.add em.lg log2_96) (CN48.mul sp.r2 em.rot))
      | none => none) = _
    rw [hget1]
  rw [hnext2Eq] at hnext2; cases hnext2
  have ⟨hk2, huk2, hlgLe⟩ := advanceBinPack_uk_spec hduEq (Nat.add 0 log2_96) kRem1 uk1 true
    (cur1.addTerm R _ CN48.one) pb1 kRem2 uk2 ne2 cur2 pb2 hk1 huk1 hadv2
  have hlog2Ge : 2 ^ 95 ≤ log2_96 := by unfold log2_96; decide
  have hk2Lt : pb2.kIdx < 65536 := by omega
  have hbd : log2_96 ≤ 2 ^ 18 * (du96 / 2) := by
    have h1 : log2_96 ≤ du96 / 2 + pb2.kIdx * du96 + maxGap96 := by
      simpa [nat_add_eq, huk2] using hlgLe
    have h2 : maxGap96 ≤ 2 * (du96 / 2) := by omega
    have h3 : du96 / 2 + pb2.kIdx * (2 * (du96 / 2)) + 2 * (du96 / 2) =
        (2 * pb2.kIdx + 3) * (du96 / 2) := by ring
    have h4 : 2 * pb2.kIdx + 3 ≤ 2 ^ 18 := by omega
    calc log2_96 ≤ du96 / 2 + pb2.kIdx * du96 + maxGap96 := h1
      _ ≤ du96 / 2 + pb2.kIdx * (2 * (du96 / 2)) + 2 * (du96 / 2) := by rw [← hduEq]; omega
      _ = (2 * pb2.kIdx + 3) * (du96 / 2) := h3
      _ ≤ 2 ^ 18 * (du96 / 2) := Nat.mul_le_mul_right _ h4
  have hmul : 2 ^ 18 * 2 ^ 77 ≤ 2 ^ 18 * (du96 / 2) := by
    calc 2 ^ 18 * 2 ^ 77 = 2 ^ 95 := by decide
      _ ≤ log2_96 := hlog2Ge
      _ ≤ 2 ^ 18 * (du96 / 2) := hbd
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Exact accuracy of the binned relative coordinate `x48` computed inside `sieveBinPackAux`. -/
theorem x48_bin_approx {halfDu96 maxGap96 lg uk96 n : Nat}
    (hduLb : 2 ^ 77 ≤ halfDu96) (hduUb : halfDu96 ≤ 2 ^ 98)
    (hgap : maxGap96 ≤ halfDu96 + halfDu96 / 1024)
    (hnLe : n ≤ 80000)
    (hlg : |((lg : ℝ) / Q96R) - Real.log n| ≤ 64 * ((n - 1 : Nat) : ℝ) / Q96R)
    (hlo : lg ≤ uk96 + maxGap96) (hhi : uk96 ≤ lg + maxGap96) :
    let invHalfDu48 := Nat.div (Nat.shiftLeft 1 144) halfDu96
    let x48 :=
      if Nat.ble uk96 lg then
        Nat.add B48 (Nat.shiftRight (Nat.mul (Nat.sub lg uk96) invHalfDu48) 96)
      else
        Nat.sub B48 (Nat.shiftRight (Nat.mul (Nat.sub uk96 lg) invHalfDu48) 96)
    let halfDuR := (halfDu96 : ℝ) / Q96R
    let ukR := (uk96 : ℝ) / Q96R
    let xR := (Real.log n - ukR) / halfDuR
    |xR| ≤ 1.001 ∧ |n48Val x48 - xR| ≤ 5.05 / Q48R := by
  intro invHalfDu48 x48 halfDuR ukR xR
  have hhdPosNat : 0 < halfDu96 := lt_of_lt_of_le (by decide) hduLb
  have hhdPos : (0 : ℝ) < (halfDu96 : ℝ) := by exact_mod_cast hhdPosNat
  have hhdRPos : 0 < halfDuR := div_pos hhdPos Q96R_pos
  have hhdGe : (1 : ℝ) / (2 ^ 19 : Nat) ≤ halfDuR := by
    dsimp only [halfDuR]
    rw [div_le_div_iff₀ (by positivity) Q96R_pos, one_mul]
    have h1 : ((2 ^ 77 : Nat) : ℝ) ≤ (halfDu96 : ℝ) := by exact_mod_cast hduLb
    have h2 : Q96R = ((2 ^ 77 : Nat) : ℝ) * ((2 ^ 19 : Nat) : ℝ) := by unfold Q96R; norm_num
    rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hlgScaled : |((lg : ℝ) / Q96R - Real.log n) / halfDuR| ≤ 0.01 / Q48R := by
    rw [abs_div, abs_of_pos hhdRPos]
    have hnum : |((lg : ℝ) / Q96R) - Real.log n| ≤ (64 * 80000 : ℝ) / Q96R := by
      have hn1 : ((n - 1 : Nat) : ℝ) ≤ 80000 := by exact_mod_cast (Nat.sub_le n 1).trans hnLe
      exact hlg.trans (div_le_div_of_nonneg_right (by linarith) Q96R_pos.le)
    calc _ ≤ ((64 * 80000 : ℝ) / Q96R) / ((1 : ℝ) / (2 ^ 19 : Nat)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hhdGe
      _ ≤ 0.01 / Q48R := by unfold Q96R Q48R Q48; norm_num
  have hinvEq : invHalfDu48 = 2 ^ 144 / halfDu96 := by
    dsimp only [invHalfDu48]; rw [nat_shiftLeft_mul, one_mul]; rfl
  have hinvErr : |(invHalfDu48 : ℝ) - ((2 ^ 144 : Nat) : ℝ) / (halfDu96 : ℝ)| ≤ 1 := by
    rw [hinvEq]; exact abs_nat_div_sub_le (2 ^ 144) halfDu96 hhdPosNat
  have hinvMulLe : invHalfDu48 * halfDu96 ≤ 2 ^ 144 := by
    rw [hinvEq]; exact Nat.div_mul_le_self _ _
  have hgapR : (maxGap96 : ℝ) / (halfDu96 : ℝ) ≤ 1 + 1 / 1024 := by
    have h1 : (maxGap96 : ℝ) ≤ (halfDu96 : ℝ) + (halfDu96 : ℝ) / 1024 := by
      have hdiv : ((halfDu96 / 1024 : Nat) : ℝ) ≤ (halfDu96 : ℝ) / 1024 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1024)]
        exact_mod_cast Nat.div_mul_le_self halfDu96 1024
      have hg : (maxGap96 : ℝ) ≤ (halfDu96 : ℝ) + ((halfDu96 / 1024 : Nat) : ℝ) := by exact_mod_cast hgap
      linarith
    rw [div_le_iff₀ hhdPos]; linarith
  have hmagErr : ∀ d : Nat, d ≤ maxGap96 →
      let q := Nat.shiftRight (Nat.mul d invHalfDu48) 96
      q ≤ B48 ∧ |(q : ℝ) / Q48R - (d : ℝ) / (halfDu96 : ℝ)| ≤ 5.01 / Q48R := by
    intro d hd q
    have hdLe2 : d ≤ 2 * halfDu96 := by
      calc d ≤ maxGap96 := hd
        _ ≤ halfDu96 + halfDu96 / 1024 := hgap
        _ ≤ halfDu96 + halfDu96 := Nat.add_le_add_left (Nat.div_le_self _ _) _
        _ = 2 * halfDu96 := (Nat.two_mul _).symm
    have hqLe : q ≤ B48 := by
      dsimp only [q]; rw [nat_shiftRight_div, nat_mul_eq]
      have h1 : d * invHalfDu48 ≤ 2 * 2 ^ 144 := by
        calc d * invHalfDu48 ≤ (2 * halfDu96) * invHalfDu48 := Nat.mul_le_mul_right _ hdLe2
          _ = 2 * (invHalfDu48 * halfDu96) := by ring
          _ ≤ 2 * 2 ^ 144 := Nat.mul_le_mul_left _ hinvMulLe
      have h2 : d * invHalfDu48 / 2 ^ 96 ≤ 2 * 2 ^ 48 :=
        (Nat.div_le_div_right h1).trans (by decide)
      exact h2.trans (by unfold B48; decide)
    refine ⟨hqLe, ?_⟩
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul d invHalfDu48) 96
    have h1 : |(q : ℝ) / Q48R - ((d : ℝ) * (invHalfDu48 : ℝ)) / ((2 ^ 144 : Nat) : ℝ)| ≤ 1 / Q48R := by
      have h144 : ((2 ^ 144 : Nat) : ℝ) = ((2 ^ 96 : Nat) : ℝ) * Q48R := by unfold Q48R Q48; norm_num
      have heq : (q : ℝ) / Q48R - ((d : ℝ) * (invHalfDu48 : ℝ)) / ((2 ^ 144 : Nat) : ℝ) =
          ((q : ℝ) - ((Nat.mul d invHalfDu48 : Nat) : ℝ) / ((2 ^ 96 : Nat) : ℝ)) / Q48R := by
        rw [h144, nat_mul_eq, Nat.cast_mul]; field_simp [Q48R_pos.ne']
      rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hsh Q48R_pos.le
    have h2 : |((d : ℝ) * (invHalfDu48 : ℝ)) / ((2 ^ 144 : Nat) : ℝ) - (d : ℝ) / (halfDu96 : ℝ)| ≤ 4.01 / Q48R := by
      have h144pos : (0 : ℝ) < ((2 ^ 144 : Nat) : ℝ) := by positivity
      have heq : ((d : ℝ) * (invHalfDu48 : ℝ)) / ((2 ^ 144 : Nat) : ℝ) - (d : ℝ) / (halfDu96 : ℝ) =
          ((d : ℝ) / ((2 ^ 144 : Nat) : ℝ)) * ((invHalfDu48 : ℝ) - ((2 ^ 144 : Nat) : ℝ) / (halfDu96 : ℝ)) := by
        field_simp [h144pos.ne', hhdPos.ne']
      rw [heq, abs_mul, abs_of_nonneg (by positivity)]
      have hdR : (d : ℝ) ≤ (1 + 1 / 1024) * ((2 ^ 98 : Nat) : ℝ) := by
        have h1d : (d : ℝ) / (halfDu96 : ℝ) ≤ 1 + 1 / 1024 :=
          (div_le_div_of_nonneg_right (by exact_mod_cast hd) hhdPos.le).trans hgapR
        have h2d : (d : ℝ) ≤ (1 + 1 / 1024) * (halfDu96 : ℝ) := (div_le_iff₀ hhdPos).mp h1d
        have h3d : (halfDu96 : ℝ) ≤ ((2 ^ 98 : Nat) : ℝ) := by exact_mod_cast hduUb
        exact h2d.trans (mul_le_mul_of_nonneg_left h3d (by norm_num))
      calc _ ≤ (((1 + 1 / 1024) * ((2 ^ 98 : Nat) : ℝ)) / ((2 ^ 144 : Nat) : ℝ)) * 1 :=
            mul_le_mul (div_le_div_of_nonneg_right hdR h144pos.le) hinvErr (abs_nonneg _) (by positivity)
        _ ≤ 4.01 / Q48R := by unfold Q48R Q48; norm_num
    have h501 : (1 : ℝ) / Q48R + 4.01 / Q48R = 5.01 / Q48R := by ring
    calc |(q : ℝ) / Q48R - (d : ℝ) / (halfDu96 : ℝ)|
        ≤ |(q : ℝ) / Q48R - ((d : ℝ) * (invHalfDu48 : ℝ)) / ((2 ^ 144 : Nat) : ℝ)| +
          |((d : ℝ) * (invHalfDu48 : ℝ)) / ((2 ^ 144 : Nat) : ℝ) - (d : ℝ) / (halfDu96 : ℝ)| :=
          abs_sub_le _ _ _
      _ ≤ 1 / Q48R + 4.01 / Q48R := add_le_add h1 h2
      _ = 5.01 / Q48R := h501
  by_cases hle : uk96 ≤ lg
  · have hb : Nat.ble uk96 lg = true := Nat.ble_eq.mpr hle
    have hx48Eq : x48 = Nat.add B48 (Nat.shiftRight (Nat.mul (Nat.sub lg uk96) invHalfDu48) 96) := by
      dsimp only [x48]; rw [hb]; rfl
    have hsubLe : lg - uk96 ≤ maxGap96 := Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact hlo)
    have ⟨_, hme⟩ := hmagErr (lg - uk96) hsubLe
    have hval : n48Val x48 = ((Nat.shiftRight (Nat.mul (lg - uk96) invHalfDu48) 96 : Nat) : ℝ) / Q48R := by
      rw [hx48Eq]; unfold n48Val B48R; rw [nat_add_eq, nat_sub_eq, Nat.cast_add]; ring
    have hfrac : ((lg - uk96 : Nat) : ℝ) / (halfDu96 : ℝ) = ((lg : ℝ) / Q96R - ukR) / halfDuR := by
      rw [Nat.cast_sub hle]; dsimp only [ukR, halfDuR]; field_simp [Q96R_pos.ne', hhdPos.ne']
    have hdiff : ((lg : ℝ) / Q96R - ukR) / halfDuR - xR = ((lg : ℝ) / Q96R - Real.log n) / halfDuR := by
      dsimp only [xR]; ring
    have hfracLe : |((lg : ℝ) / Q96R - ukR) / halfDuR| ≤ 1 + 1 / 1024 := by
      rw [← hfrac, abs_of_nonneg (by positivity)]
      exact (div_le_div_of_nonneg_right (by exact_mod_cast hsubLe) hhdPos.le).trans hgapR
    have hq01 : (0.01 : ℝ) / Q48R ≤ 0.00001 := by unfold Q48R Q48; norm_num
    have hdx : |xR - ((lg : ℝ) / Q96R - ukR) / halfDuR| ≤ 0.01 / Q48R := by
      rw [abs_sub_comm, hdiff]; exact hlgScaled
    constructor
    · linarith [abs_sub_abs_le_abs_sub xR (((lg : ℝ) / Q96R - ukR) / halfDuR)]
    · rw [hval]; rw [hfrac] at hme
      linarith [abs_sub_le (((Nat.shiftRight (Nat.mul (lg - uk96) invHalfDu48) 96 : Nat) : ℝ) / Q48R)
        (((lg : ℝ) / Q96R - ukR) / halfDuR) xR, hdiff ▸ hlgScaled]
  · have hlt : lg < uk96 := Nat.lt_of_not_le hle
    have hb : Nat.ble uk96 lg = false := Bool.eq_false_iff.mpr fun hc => hle (Nat.le_of_ble_eq_true hc)
    have hx48Eq : x48 = Nat.sub B48 (Nat.shiftRight (Nat.mul (Nat.sub uk96 lg) invHalfDu48) 96) := by
      dsimp only [x48]; rw [hb]; rfl
    have hsubLe : uk96 - lg ≤ maxGap96 := Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact hhi)
    have ⟨hqLe, hme⟩ := hmagErr (uk96 - lg) hsubLe
    have hval : n48Val x48 = -(((Nat.shiftRight (Nat.mul (uk96 - lg) invHalfDu48) 96 : Nat) : ℝ) / Q48R) := by
      rw [hx48Eq]; unfold n48Val B48R; rw [nat_sub_eq, nat_sub_eq, Nat.cast_sub hqLe]; ring
    have hfrac : -(((uk96 - lg : Nat) : ℝ) / (halfDu96 : ℝ)) = ((lg : ℝ) / Q96R - ukR) / halfDuR := by
      rw [Nat.cast_sub hlt.le]; dsimp only [ukR, halfDuR]; field_simp [Q96R_pos.ne', hhdPos.ne']; ring
    have hdiff : ((lg : ℝ) / Q96R - ukR) / halfDuR - xR = ((lg : ℝ) / Q96R - Real.log n) / halfDuR := by
      dsimp only [xR]; ring
    have hfracLe : |((lg : ℝ) / Q96R - ukR) / halfDuR| ≤ 1 + 1 / 1024 := by
      rw [← hfrac, abs_neg, abs_of_nonneg (by positivity)]
      exact (div_le_div_of_nonneg_right (by exact_mod_cast hsubLe) hhdPos.le).trans hgapR
    have hq01 : (0.01 : ℝ) / Q48R ≤ 0.00001 := by unfold Q48R Q48; norm_num
    have hdx : |xR - ((lg : ℝ) / Q96R - ukR) / halfDuR| ≤ 0.01 / Q48R := by
      rw [abs_sub_comm, hdiff]; exact hlgScaled
    constructor
    · linarith [abs_sub_abs_le_abs_sub xR (((lg : ℝ) / Q96R - ukR) / halfDuR)]
    · have hme' : |n48Val x48 - ((lg : ℝ) / Q96R - ukR) / halfDuR| ≤ 5.01 / Q48R := by
        rw [hval, ← hfrac]
        rw [show -(((Nat.shiftRight (Nat.mul (uk96 - lg) invHalfDu48) 96 : Nat) : ℝ) / Q48R) -
            -(((uk96 - lg : Nat) : ℝ) / (halfDu96 : ℝ)) =
          -((((Nat.shiftRight (Nat.mul (uk96 - lg) invHalfDu48) 96 : Nat) : ℝ) / Q48R) -
            ((uk96 - lg : Nat) : ℝ) / (halfDu96 : ℝ)) by ring, abs_neg]
        exact hme
      linarith [abs_sub_le (n48Val x48) (((lg : ℝ) / Q96R - ukR) / halfDuR) xR, hdiff ▸ hlgScaled]

/-- Full fused single-pass sieve + binning + pre-chirp + Kronecker packing soundness! -/
theorem sieveBinPackAux_spec {tcNum tShift d R beta96 K du96 maxGap96 invHalfDu48 ν : Nat}
    {tcR halfDuR : ℝ} {step2Neg : CN48}
    (hR : R ≤ 8) (hK1 : 1 ≤ K) (hKLe : K ≤ 65536) (hνLe : ν ≤ 80000)
    (hbeta : beta96 ≤ 2 ^ 99) (hd : Nat.shiftRight ν 1 < 4 ^ d)
    (htcEq : tcR = (tcNum : ℝ) / ((2 ^ tShift : Nat) : ℝ)) (htcLe : tcR ≤ 40000000001)
    (hstep : ‖cn48Val step2Neg - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R)
    (hduEq : du96 = 2 * (du96 / 2))
    (hduR : (du96 : ℝ) / Q96R = 2 * halfDuR)
    (hhdEq : halfDuR = ((du96 / 2 : Nat) : ℝ) / Q96R)
    (hduLb : 2 ^ 77 ≤ du96 / 2) (hduUb : du96 / 2 ≤ 2 ^ 98)
    (hgap : maxGap96 ≤ du96 / 2 + (du96 / 2) / 1024)
    (hinvDef : invHalfDu48 = Nat.div (Nat.shiftLeft 1 144) (du96 / 2)) :
    ∀ (nRem n prevLg : Nat) (t : FreqTree4) (kRem uk96 : Nat) (nonempty : Bool)
      (cur : BinAcc8) (pb : PackBundle)
      (bins : Nat → Finset Nat) (curNs : Finset Nat) (pbOut : PackBundle),
      1 ≤ n → n + nRem = ν + 1 →
      t.EntriesValid tcR d →
      (2 ≤ n → |((prevLg : ℝ) / Q96R) - Real.log ((n - 1 : Nat) : ℝ)| ≤ 64 * ((n - 2 : Nat) : ℝ) / Q96R) →
      pb.kIdx + kRem + 1 = K →
      uk96 = du96 / 2 + pb.kIdx * du96 →
      (nonempty = false → curNs = ∅) →
      (∀ k < pb.kIdx, ∀ m ∈ bins k, 1 ≤ m ∧ m < n) →
      (∀ m ∈ curNs, 1 ≤ m ∧ m < n) →
      (∀ k < pb.kIdx, ∀ m ∈ bins k,
        |Real.log m - (halfDuR + (k : ℝ) * (2 * halfDuR))| ≤
          (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) →
      (∀ m ∈ curNs,
        |Real.log m - (halfDuR + (pb.kIdx : ℝ) * (2 * halfDuR))| ≤
          (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) →
      (∀ k1 < pb.kIdx, ∀ k2 < pb.kIdx, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) →
      (∀ k < pb.kIdx, Disjoint (bins k) curNs) →
      (∀ m, 1 ≤ m → m < n → m ∈ curNs ∨ ∃ k < pb.kIdx, m ∈ bins k) →
      cur.Good tcR halfDuR (halfDuR + (pb.kIdx : ℝ) * (2 * halfDuR)) R curNs →
      pb.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins →
      sieveBinPackAux tcNum tShift d (Nat.shiftRight ν 1) R beta96 (buildSmallPrimes tcNum tShift) step2Neg
        du96 maxGap96 invHalfDu48 nRem n prevLg t kRem uk96 nonempty cur pb = some pbOut →
      ∃ binsOut : Nat → Finset Nat,
        pbOut.kIdx = K ∧
        (∀ k < K, ∀ m ∈ binsOut k, 1 ≤ m ∧ m ≤ ν) ∧
        (∀ k < K, ∀ m ∈ binsOut k,
          |Real.log m - (halfDuR + (k : ℝ) * (2 * halfDuR))| ≤
            (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) ∧
        (∀ k1 < K, ∀ k2 < K, k1 ≠ k2 → Disjoint (binsOut k1) (binsOut k2)) ∧
        (∀ m, 1 ≤ m → m ≤ ν → ∃ k < K, m ∈ binsOut k) ∧
        pbOut.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R binsOut := by
  have htc0 : 0 ≤ tcR := by rw [htcEq]; positivity
  intro nRem
  induction nRem with
  | zero =>
    intro n prevLg t kRem uk96 nonempty cur pb bins curNs pbOut hn1 hnSum _ _ hkSum _ hne0
      hbinsB hcurB hbinsG hcurG hdisj hdisjC hcov hcur hpb h
    have hnEq : n = ν + 1 := by omega
    have hcurLe : ∀ m ∈ curNs, m ≤ 80000 := fun m hm => by have := hcurB m hm; omega
    have hcurCard : curNs.card ≤ 80000 := by
      have hsub : curNs ⊆ Finset.Icc 1 ν := fun m hm =>
        Finset.mem_Icc.mpr ⟨(hcurB m hm).1, by have := (hcurB m hm).2; omega⟩
      exact (Finset.card_le_card hsub).trans (by simp; omega)
    let binsOut : Nat → Finset Nat := fun k =>
      if k < pb.kIdx then bins k else if k = pb.kIdx then curNs else ∅
    have hbinsBOut : ∀ k < K, ∀ m ∈ binsOut k, 1 ≤ m ∧ m ≤ ν := by
      intro k _ m hm; dsimp only [binsOut] at hm
      split_ifs at hm with h1 h2
      · have := hbinsB k h1 m hm; omega
      · have := hcurB m hm; omega
      · simp at hm
    have hbinsGOut : ∀ k < K, ∀ m ∈ binsOut k,
        |Real.log m - (halfDuR + (k : ℝ) * (2 * halfDuR))| ≤
          (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R := by
      intro k _ m hm; dsimp only [binsOut] at hm
      split_ifs at hm with h1 h2
      · exact hbinsG k h1 m hm
      · rw [h2]; exact hcurG m hm
      · simp at hm
    have hdisjOut : ∀ k1 < K, ∀ k2 < K, k1 ≠ k2 → Disjoint (binsOut k1) (binsOut k2) := by
      intro k1 _ k2 _ hne; dsimp only [binsOut]
      by_cases h1 : k1 < pb.kIdx
      · simp only [h1, ↓reduceIte]
        by_cases h2 : k2 < pb.kIdx
        · simp only [h2, ↓reduceIte]; exact hdisj k1 h1 k2 h2 hne
        · by_cases h2e : k2 = pb.kIdx
          · simp only [h2, h2e, lt_irrefl, ↓reduceIte]; exact hdisjC k1 h1
          · simp only [h2, h2e, ↓reduceIte, Finset.disjoint_empty_right]
      · by_cases h1e : k1 = pb.kIdx
        · simp only [h1, h1e, lt_irrefl, ↓reduceIte]
          by_cases h2 : k2 < pb.kIdx
          · simp only [h2, ↓reduceIte]; exact (hdisjC k2 h2).symm
          · by_cases h2e : k2 = pb.kIdx
            · exact (hne (h1e.trans h2e.symm)).elim
            · simp only [h2, h2e, ↓reduceIte, Finset.disjoint_empty_right]
        · simp only [h1, h1e, ↓reduceIte, Finset.disjoint_empty_left]
    have hcovOut : ∀ m, 1 ≤ m → m ≤ ν → ∃ k < K, m ∈ binsOut k := by
      intro m hm1 hmLe
      rcases hcov m hm1 (by omega) with hmC | ⟨k, hk, hmk⟩
      · exact ⟨pb.kIdx, by omega, by simp [binsOut, hmC]⟩
      · exact ⟨k, by omega, by simp [binsOut, hk, hmk]⟩
    rcases sieveBinPackAux_zero_destruct h with ⟨hne, pb1, hcom, rfl⟩ | ⟨hneF, rfl⟩
    · have ⟨hk1, hpb1⟩ := packBundle_commitBin_good (bins' := binsOut) hR hbeta (by omega) htc0 htcLe hstep hpb
        (fun k hk => by simp [binsOut, hk])
        (by simpa [binsOut] using hcurLe) (by simpa [binsOut] using hcurCard)
        (by simpa [binsOut] using hcur) hcom
      have ⟨hk2, hpb2⟩ := padZeroBundles_good hR hbeta hstep kRem binsOut pb1 (by omega)
        (fun k hlo _ => by simp [binsOut, show ¬(k < pb.kIdx) by omega, show k ≠ pb.kIdx by omega]) hpb1
      exact ⟨binsOut, by omega, hbinsBOut, hbinsGOut, hdisjOut, hcovOut, hpb2⟩
    · have hcurE : curNs = ∅ := hne0 hneF
      have ⟨hk1, hpb1⟩ := packBundle_commitZero_good (bins' := binsOut) hR hbeta (by omega) hstep hpb
        (fun k hk => by simp [binsOut, hk]) (by simp [binsOut, hcurE])
      have ⟨hk2, hpb2⟩ := padZeroBundles_good hR hbeta hstep kRem binsOut (pb.commitZero R beta96 step2Neg)
        (by omega) (fun k hlo _ => by simp [binsOut, show ¬(k < pb.kIdx) by omega, show k ≠ pb.kIdx by omega]) hpb1
      exact ⟨binsOut, by omega, hbinsBOut, hbinsGOut, hdisjOut, hcovOut, hpb2⟩
  | succ nRem ih =>
    intro n prevLg t kRem uk96 nonempty cur pb bins curNs pbOut hn1 hnSum htV hprev hkSum huk hne0
      hbinsB hcurB hbinsG hcurG hdisj hdisjC hcov hcur hpb h
    have hnLe : n ≤ 80000 := by omega
    have hnHalf : n / 2 < 4 ^ d := by
      have hsh : Nat.shiftRight ν 1 = ν / 2 := by rw [nat_shiftRight_div]; rfl
      have hdiv : n / 2 ≤ ν / 2 := Nat.div_le_div_right (by omega)
      omega
    obtain ⟨e, kRem', uk96', ne', cur', pb', hnext, hadv, hrec⟩ := sieveBinPackAux_succ_destruct h
    have heV := nextFreqEntry_spec hn1 hnLe hnHalf htcEq htcLe htV hprev hnext
    set t' := if Nat.ble n (Nat.shiftRight ν 1) then t.set d n e else t
    have htV' : t'.EntriesValid tcR d := by
      dsimp only [t']; split_ifs with hbn
      · exact FreqTree4.entriesValid_set htV (by have := Nat.le_of_ble_eq_true hbn; omega) heV
      · exact htV
    have hcurLe : ∀ m ∈ curNs, m ≤ 80000 := fun m hm => by have := hcurB m hm; omega
    have hcurCard : curNs.card ≤ 80000 := by
      have hsub : curNs ⊆ Finset.Icc 1 ν := fun m hm =>
        Finset.mem_Icc.mpr ⟨(hcurB m hm).1, by have := (hcurB m hm).2; omega⟩
      exact (Finset.card_le_card hsub).trans (by simp; omega)
    obtain ⟨bins', curNs', hleIdx, hkSum', huk', hgap1, hgap2, hsameB, hcases, hcur', hpb'⟩ :=
      advanceBinPack_spec hR hKLe hbeta htc0 htcLe hstep hduEq hduR
        e.lg kRem uk96 nonempty cur pb bins curNs kRem' uk96' ne' cur' pb'
        hkSum huk hne0 hcurLe hcurCard hcur hpb hadv
    have hbinsB' : ∀ k < pb'.kIdx, ∀ m ∈ bins' k, 1 ≤ m ∧ m < n + 1 := by
      intro k hk m hm
      rcases hcases with ⟨heq, _⟩ | ⟨hlt, hbp, hem, _⟩
      · rw [hsameB k (by omega)] at hm; have := hbinsB k (by omega) m hm; omega
      · by_cases hk1 : k < pb.kIdx
        · rw [hsameB k hk1] at hm; have := hbinsB k hk1 m hm; omega
        · by_cases hk2 : k = pb.kIdx
          · rw [hk2, hbp] at hm; have := hcurB m hm; omega
          · rw [hem k (by omega) hk] at hm; simp at hm
    have hcurB' : ∀ m ∈ curNs', 1 ≤ m ∧ m < n := by
      intro m hm
      rcases hcases with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
      · exact hcurB m hm
      · simp at hm
    have hnNotMem : n ∉ curNs' := fun hm => by have := (hcurB' n hm).2; omega
    have hcurLe' : ∀ m ∈ curNs', m ≤ 80000 := fun m hm => by have := hcurB' m hm; omega
    have hcurCard' : curNs'.card ≤ 80000 := by
      have hsub : curNs' ⊆ Finset.Icc 1 ν := fun m hm =>
        Finset.mem_Icc.mpr ⟨(hcurB' m hm).1, by have := (hcurB' m hm).2; omega⟩
      exact (Finset.card_le_card hsub).trans (by simp; omega)
    have hsumIns : ∑ m ∈ insert n curNs', (1 : ℝ) / Real.sqrt m ≤ 570 := by
      have hsub : insert n curNs' ⊆ Finset.Icc 1 ν := by
        intro m hm; rcases Finset.mem_insert.mp hm with rfl | hmem
        · exact Finset.mem_Icc.mpr ⟨hn1, by omega⟩
        · exact Finset.mem_Icc.mpr ⟨(hcurB' m hmem).1, by have := (hcurB' m hmem).2; omega⟩
      have h1 : ∑ m ∈ insert n curNs', (1 : ℝ) / Real.sqrt m ≤ ∑ m ∈ Finset.Icc 1 ν, (1 : ℝ) / Real.sqrt m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      have h2 := sum_inv_sqrt_le ν
      have hsq : Real.sqrt ν ≤ 285 := by
        have hνR : (ν : ℝ) ≤ 80000 := by exact_mod_cast hνLe
        have hν2 : (ν : ℝ) ≤ 285 ^ 2 := by linarith
        exact (Real.sqrt_le_sqrt hν2).trans (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 285)])
      linarith
    have hukR : (uk96' : ℝ) / Q96R = halfDuR + (pb'.kIdx : ℝ) * (2 * halfDuR) := by
      rw [huk', Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc, hduR, hhdEq]
    have hxA := x48_bin_approx hduLb hduUb hgap hnLe heV.2.1 hgap1 hgap2
    rw [← hinvDef, ← hhdEq, hukR] at hxA
    have hcur'' := binAcc8_addTerm_good hR hn1 hnLe hnNotMem htc0 htcLe hcurLe' hcurCard' hsumIns
      rfl hxA.1 hxA.2 heV.2.2 hcur'
    have hdisj' : ∀ k1 < pb'.kIdx, ∀ k2 < pb'.kIdx, k1 ≠ k2 → Disjoint (bins' k1) (bins' k2) := by
      intro k1 hk1 k2 hk2 hne
      rcases hcases with ⟨heq, _⟩ | ⟨hlt, hbp, hem, _⟩
      · rw [hsameB k1 (by omega), hsameB k2 (by omega)]; exact hdisj k1 (by omega) k2 (by omega) hne
      · by_cases h1 : k1 < pb.kIdx
        · by_cases h2 : k2 < pb.kIdx
          · rw [hsameB k1 h1, hsameB k2 h2]; exact hdisj k1 h1 k2 h2 hne
          · by_cases h2e : k2 = pb.kIdx
            · rw [hsameB k1 h1, h2e, hbp]; exact hdisjC k1 h1
            · rw [hem k2 (by omega) hk2]; simp
        · by_cases h1e : k1 = pb.kIdx
          · by_cases h2 : k2 < pb.kIdx
            · rw [h1e, hbp, hsameB k2 h2]; exact (hdisjC k2 h2).symm
            · by_cases h2e : k2 = pb.kIdx
              · omega
              · rw [hem k2 (by omega) hk2]; simp
          · rw [hem k1 (by omega) hk1]; simp
    have hdisjC' : ∀ k < pb'.kIdx, Disjoint (bins' k) (insert n curNs') := by
      intro k hk
      rw [Finset.disjoint_insert_right]
      refine ⟨fun hm => ?_, ?_⟩
      · rcases hcases with ⟨heq, _⟩ | ⟨hlt, hbp, hem, _⟩
        · rw [hsameB k (by omega)] at hm; have := (hbinsB k (by omega) n hm).2; omega
        · by_cases h1 : k < pb.kIdx
          · rw [hsameB k h1] at hm; have := (hbinsB k h1 n hm).2; omega
          · by_cases h1e : k = pb.kIdx
            · rw [h1e, hbp] at hm; have := (hcurB n hm).2; omega
            · rw [hem k (by omega) hk] at hm; simp at hm
      · rcases hcases with ⟨heq, rfl⟩ | ⟨_, _, _, rfl⟩
        · rw [hsameB k (by omega)]; exact hdisjC k (by omega)
        · simp
    have hcov' : ∀ m, 1 ≤ m → m < n + 1 → m ∈ insert n curNs' ∨ ∃ k < pb'.kIdx, m ∈ bins' k := by
      intro m hm1 hmLt
      by_cases hmn : m = n
      · exact .inl (by rw [hmn]; exact Finset.mem_insert_self n curNs')
      · rcases hcov m hm1 (by omega) with hmC | ⟨k, hk, hmk⟩
        · rcases hcases with ⟨_, rfl⟩ | ⟨hlt, hbp, _, _⟩
          · exact .inl (Finset.mem_insert_of_mem hmC)
          · exact .inr ⟨pb.kIdx, hlt, by rw [hbp]; exact hmC⟩
        · exact .inr ⟨k, by omega, by rw [hsameB k hk]; exact hmk⟩
    have hbinsG' : ∀ k < pb'.kIdx, ∀ m ∈ bins' k,
        |Real.log m - (halfDuR + (k : ℝ) * (2 * halfDuR))| ≤
          (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R := by
      intro k hk m hm
      rcases hcases with ⟨heq, _⟩ | ⟨hlt, hbp, hem, _⟩
      · rw [hsameB k (by omega)] at hm; exact hbinsG k (by omega) m hm
      · by_cases hk1 : k < pb.kIdx
        · rw [hsameB k hk1] at hm; exact hbinsG k hk1 m hm
        · by_cases hk2 : k = pb.kIdx
          · rw [hk2, hbp] at hm; rw [hk2]; exact hcurG m hm
          · rw [hem k (by omega) hk] at hm; simp at hm
    have hcurG' : ∀ m ∈ insert n curNs',
        |Real.log m - (halfDuR + (pb'.kIdx : ℝ) * (2 * halfDuR))| ≤
          (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R := by
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hmem
      · rw [← hukR]
        have hlgUk : |(e.lg : ℝ) / Q96R - (uk96' : ℝ) / Q96R| ≤ (maxGap96 : ℝ) / Q96R := by
          rw [← sub_div, abs_div, abs_of_pos Q96R_pos]
          refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
          rw [abs_le]
          have h1 : (e.lg : ℝ) ≤ (uk96' : ℝ) + (maxGap96 : ℝ) := by exact_mod_cast hgap1
          have h2 : (uk96' : ℝ) ≤ (e.lg : ℝ) + (maxGap96 : ℝ) := by exact_mod_cast hgap2
          constructor <;> linarith
        have hlgErr : |Real.log m - (e.lg : ℝ) / Q96R| ≤ 64 * ((m - 1 : Nat) : ℝ) / Q96R := by
          rw [abs_sub_comm]; exact heV.2.1
        calc |Real.log m - (uk96' : ℝ) / Q96R|
            ≤ |Real.log m - (e.lg : ℝ) / Q96R| + |(e.lg : ℝ) / Q96R - (uk96' : ℝ) / Q96R| :=
              abs_sub_le _ _ _
          _ ≤ 64 * ((m - 1 : Nat) : ℝ) / Q96R + (maxGap96 : ℝ) / Q96R := add_le_add hlgErr hlgUk
          _ = (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R := add_comm _ _
      · rcases hcases with ⟨heq, rfl⟩ | ⟨_, _, _, rfl⟩
        · rw [heq]; exact hcurG m hmem
        · simp at hmem
    exact ih (Nat.add n 1) e.lg t' kRem' uk96' true _ pb' bins' (insert n curNs') pbOut
      (by rw [nat_add_eq]; omega) (by rw [nat_add_eq]; omega) htV'
      (fun _ => by simpa [nat_add_eq] using heV.2.1)
      hkSum' huk' (by simp) hbinsB'
      (fun m hm => by
        rcases Finset.mem_insert.mp hm with rfl | hmem
        · exact ⟨hn1, by rw [nat_add_eq]; omega⟩
        · have := hcurB' m hmem; rw [nat_add_eq]; omega)
      hbinsG' hcurG' hdisj' hdisjC' hcov' hcur'' hpb' hrec

/-- Exact algebraic + analytic specification of ONE finalized convolution order `finalizeOrder`! -/
theorem finalizeOrder_spec {tcR halfDuR betaR hR_step : ℝ} {K M cIdx r pConv : Nat}
    {cRe cIm : Nat → Nat} {bins : Nat → Finset Nat} {st : OrderPackState} {slotInChunk : Nat}
    (hK1 : 1 ≤ K) (hKLe : K ≤ 65536) (hM1 : 1 ≤ M) (hMLe : M ≤ 65536)
    (hcIdx : cIdx < M)
    (hduAlpha : |2 * betaR - (2 * halfDuR) * hR_step| ≤ 2 / Q96R)
    (hpConv : pConv = ∑ j ∈ range (K + M - 1), (cRe j + cIm j * 2 ^ 88) * (2 ^ 264) ^ j)
    (hcBound : ∀ j < K + M - 1, cRe j ≤ KRON_BC2 ∧ cIm j ≤ KRON_BC2)
    (hcErr : ∀ j < K + M - 1,
      ‖cRealOf (cRe j) (cIm j) - expI (betaR * (((j : ℤ) - ((cIdx + K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2)‖ ≤ 4.05 / Q30R)
    (hst : st.Good tcR halfDuR betaR r K slotInChunk bins)
    (hl1Le : st.l1A ≤ Nat.shiftLeft 1000 30)
    (hbinSumLe : ∑ k ∈ range K, ‖binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ ≤ 580) :
    let o := finalizeOrder K pConv (!Nat.beq slotInChunk 0) st
    o.l1A = st.l1A ∧
    o.sumARe = st.sumARe ∧ o.sumAIm = st.sumAIm ∧
    ∀ m < M,
      let slot := m + (K - 1)
      let raw264 := Nat.land (Nat.shiftRight o.bigProd (slot * KRON_SLOT)) KRON_MASK264
      let wRe := ∑ k ∈ range K, cRe (slot - k)
      let wIm := ∑ k ∈ range K, cIm (slot - k)
      let kBaBc2 := Nat.mul (Nat.mul (Nat.mul 2 K) KRON_BA) KRON_BC
      let dec := decodeSlotCN48 kBaBc2 o.sumARe o.sumAIm wRe wIm raw264
      let target := expI (betaR * (((m : ℤ) - (cIdx : ℤ) : ℤ) : ℝ) ^ 2) *
        ∑ k ∈ range K, expI (-(((m : ℤ) - (cIdx : ℤ) : ℤ) : ℝ) * (k : ℝ) * ((2 * halfDuR) * hR_step)) *
          binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r
      ‖cn48Val dec - target‖ ≤ (o.convErr48 : ℝ) / Q48R + ∑ k ∈ range K, binSieveErr tcR (bins k) ∧
      ‖cn48Val dec‖ ≤ 1.01 * ((o.l1A : ℝ) / Q30R) + 2 / Q48R := by
  intro o
  obtain ⟨aRe, aIm, haB, hsR, hsI, hl1, hpkA, haErr⟩ := orderPackState_finish_good hKLe hst
  refine ⟨rfl, rfl, rfl, fun m hm => ?_⟩
  intro slot raw264 wRe wIm kBaBc2 dec target
  have hslotLt : slot < K + M - 1 := by omega
  have hslotGe : K - 1 ≤ slot := by omega
  have hL1Sum : ∑ k ∈ range K, ‖aRealOf (aRe k) (aIm k)‖ ≤ (st.l1A : ℝ) / Q30R := by
    rw [hl1, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := Complex.norm_le_abs_re_add_abs_im (aRealOf (aRe k) (aIm k))
    have hre : |(aRealOf (aRe k) (aIm k)).re| =
        ((if Nat.ble KRON_BA (aRe k) then Nat.sub (aRe k) KRON_BA else Nat.sub KRON_BA (aRe k) : Nat) : ℝ) / Q30R := by
      dsimp only [aRealOf]; rw [abs_div, abs_of_pos Q30R_pos]
      by_cases hle : KRON_BA ≤ aRe k
      · have hb : Nat.ble KRON_BA (aRe k) = true := Nat.ble_eq.mpr hle
        rw [hb, if_pos rfl, nat_sub_eq, Nat.cast_sub hle]
        rw [abs_of_nonneg (by linarith [show (KRON_BA : ℝ) ≤ (aRe k : ℝ) by exact_mod_cast hle])]
      · have hb : Nat.ble KRON_BA (aRe k) = false := Bool.eq_false_iff.mpr fun hc => hle (Nat.le_of_ble_eq_true hc)
        have hlt : aRe k < KRON_BA := Nat.lt_of_not_le hle
        rw [hb, if_neg (by decide), nat_sub_eq, Nat.cast_sub hlt.le]
        rw [abs_of_neg (by linarith [show (aRe k : ℝ) < (KRON_BA : ℝ) by exact_mod_cast hlt])]; ring
    have him : |(aRealOf (aRe k) (aIm k)).im| =
        ((if Nat.ble KRON_BA (aIm k) then Nat.sub (aIm k) KRON_BA else Nat.sub KRON_BA (aIm k) : Nat) : ℝ) / Q30R := by
      dsimp only [aRealOf]; rw [abs_div, abs_of_pos Q30R_pos]
      by_cases hle : KRON_BA ≤ aIm k
      · have hb : Nat.ble KRON_BA (aIm k) = true := Nat.ble_eq.mpr hle
        rw [hb, if_pos rfl, nat_sub_eq, Nat.cast_sub hle]
        rw [abs_of_nonneg (by linarith [show (KRON_BA : ℝ) ≤ (aIm k : ℝ) by exact_mod_cast hle])]
      · have hb : Nat.ble KRON_BA (aIm k) = false := Bool.eq_false_iff.mpr fun hc => hle (Nat.le_of_ble_eq_true hc)
        have hlt : aIm k < KRON_BA := Nat.lt_of_not_le hle
        rw [hb, if_neg (by decide), nat_sub_eq, Nat.cast_sub hlt.le]
        rw [abs_of_neg (by linarith [show (aIm k : ℝ) < (KRON_BA : ℝ) by exact_mod_cast hlt])]; ring
    rw [hre, him, ← add_div] at h1; exact_mod_cast h1
  have hl1R : (st.l1A : ℝ) / Q30R ≤ 1000 := by
    have h1 : (st.l1A : ℝ) ≤ 1000 * Q30R := by
      have : st.l1A ≤ 1000 * 2 ^ 30 := by simpa [nat_shiftLeft_mul] using hl1Le
      unfold Q30R; exact_mod_cast this
    exact (div_le_iff₀ Q30R_pos).mpr h1
  have hconv := kron_slot_extract hK1 hKLe hm
    (fun k hk => (haB k hk).1) (fun k hk => (haB k hk).2)
    (fun j hj => (hcBound j hj).1) (fun j hj => (hcBound j hj).2)
  have hsEq : m + K - 1 = slot := by clear hpkA hpConv hconv; omega
  have hrawEq : Nat.land (Nat.shiftRight
      (Nat.mul (∑ k ∈ range K, (aRe k + aIm k * 2 ^ 88) * (2 ^ 264) ^ k)
        (∑ j ∈ range (K + M - 1), (cRe j + cIm j * 2 ^ 88) * (2 ^ 264) ^ j))
      ((m + K - 1) * 264)) KRON_MASK264 = raw264 := by
    dsimp only [raw264, o, finalizeOrder, KRON_SLOT]; rw [← hpkA, ← hpConv, hsEq]
    unfold OrderPackState.finish; rfl
  dsimp only at hconv
  rw [hrawEq, hsEq] at hconv
  set exactC : ℂ := ∑ k ∈ range K, aRealOf (aRe k) (aIm k) * cRealOf (cRe (slot - k)) (cIm (slot - k))
  have hcNorm : ∀ k < K, ‖cRealOf (cRe (slot - k)) (cIm (slot - k))‖ ≤ 1.01 := by
    intro k hk
    have hlt : slot - k < K + M - 1 := by omega
    have hce := hcErr (slot - k) hlt
    have hq : (4.05 : ℝ) / Q30R ≤ 0.01 := by unfold Q30R; norm_num
    have := norm_sub_norm_le (cRealOf (cRe (slot - k)) (cIm (slot - k)))
      (expI (betaR * ((((slot - k : Nat) : ℤ) - ((cIdx + K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2))
    rw [norm_expI] at this; linarith
  have hexNorm : ‖exactC‖ ≤ 1.01 * ((st.l1A : ℝ) / Q30R) := by
    calc ‖exactC‖ ≤ ∑ k ∈ range K, ‖aRealOf (aRe k) (aIm k) * cRealOf (cRe (slot - k)) (cIm (slot - k))‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ range K, ‖aRealOf (aRe k) (aIm k)‖ * ‖cRealOf (cRe (slot - k)) (cIm (slot - k))‖ := by
          refine Finset.sum_congr rfl fun k _ => norm_mul _ _
      _ ≤ ∑ k ∈ range K, ‖aRealOf (aRe k) (aIm k)‖ * 1.01 :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hcNorm k (Finset.mem_range.mp hk)) (norm_nonneg _)
      _ = 1.01 * ∑ k ∈ range K, ‖aRealOf (aRe k) (aIm k)‖ := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ 1.01 * ((st.l1A : ℝ) / Q30R) := mul_le_mul_of_nonneg_left hL1Sum (by norm_num)
  have hQ60 : Q60R = Q30R * Q30R := by unfold Q60R Q30R; norm_num
  have hreEq : exactC.re * Q60R = ∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) * ((cRe (slot - k) : ℝ) - (KRON_BC : ℝ)) -
      ((aIm k : ℝ) - (KRON_BA : ℝ)) * ((cIm (slot - k) : ℝ) - (KRON_BC : ℝ))) := by
    dsimp only [exactC]; rw [Complex.re_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [aRealOf, cRealOf]; rw [Complex.mul_re, hQ60]; field_simp [Q30R_pos.ne']
  have himEq : exactC.im * Q60R = ∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) * ((cIm (slot - k) : ℝ) - (KRON_BC : ℝ)) +
      ((aIm k : ℝ) - (KRON_BA : ℝ)) * ((cRe (slot - k) : ℝ) - (KRON_BC : ℝ))) := by
    dsimp only [exactC]; rw [Complex.im_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [aRealOf, cRealOf]; rw [Complex.mul_im, hQ60]; field_simp [Q30R_pos.ne']
  have hQ60Pos : 0 < Q60R := by unfold Q60R; positivity
  have hdecB : |∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) * ((cRe (slot - k) : ℝ) - (KRON_BC : ℝ)) -
        ((aIm k : ℝ) - (KRON_BA : ℝ)) * ((cIm (slot - k) : ℝ) - (KRON_BC : ℝ)))| ≤ 2048 * Q60R ∧
      |∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) * ((cIm (slot - k) : ℝ) - (KRON_BC : ℝ)) +
        ((aIm k : ℝ) - (KRON_BA : ℝ)) * ((cRe (slot - k) : ℝ) - (KRON_BC : ℝ)))| ≤ 2048 * Q60R := by
    rw [← hreEq, ← himEq, abs_mul, abs_mul, abs_of_pos hQ60Pos]
    constructor
    · exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm exactC).trans (by linarith)) hQ60Pos.le
    · exact mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm exactC).trans (by linarith)) hQ60Pos.le
  have hdecRaw := decodeSlotCN48_spec (cRe := fun k => cRe (slot - k)) (cIm := fun k => cIm (slot - k))
    hdecB hconv.1 hconv.2.1 hconv.2.2
  have hdecErr : ‖cn48Val dec - exactC‖ ≤ 1.42 / Q48R := by
    have hreM : |(cn48Val dec - exactC).re| ≤ 1 / Q48R := by
      have hEq1 : (cn48Val dec - exactC).re = n48Val dec.re -
          (∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) / Q30R * (((cRe (slot - k) : ℝ) - (KRON_BC : ℝ)) / Q30R) -
            ((aIm k : ℝ) - (KRON_BA : ℝ)) / Q30R * (((cIm (slot - k) : ℝ) - (KRON_BC : ℝ)) / Q30R))) := by
        rw [Complex.sub_re, cn48Val_re]; congr 1
        dsimp only [exactC]; rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => by dsimp only [aRealOf, cRealOf]; rw [Complex.mul_re]
      rw [hEq1]
      have hd1 := hdecRaw.1
      have hdecEq : dec = decodeSlotCN48 kBaBc2 (∑ k ∈ range K, aRe k) (∑ k ∈ range K, aIm k) wRe wIm raw264 := by
        have hoSR : o.sumARe = st.sumARe := rfl
        have hoSI : o.sumAIm = st.sumAIm := rfl
        dsimp only [dec]; rw [hoSR, hoSI, hsR, hsI]
      rw [hdecEq]; exact hd1
    have himM : |(cn48Val dec - exactC).im| ≤ 1 / Q48R := by
      have hEq2 : (cn48Val dec - exactC).im = n48Val dec.im -
          (∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) / Q30R * (((cIm (slot - k) : ℝ) - (KRON_BC : ℝ)) / Q30R) +
            ((aIm k : ℝ) - (KRON_BA : ℝ)) / Q30R * (((cRe (slot - k) : ℝ) - (KRON_BC : ℝ)) / Q30R))) := by
        rw [Complex.sub_im, cn48Val_im]; congr 1
        dsimp only [exactC]; rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun k _ => by dsimp only [aRealOf, cRealOf]; rw [Complex.mul_im]
      rw [hEq2]
      have hd2 := hdecRaw.2
      have hdecEq : dec = decodeSlotCN48 kBaBc2 (∑ k ∈ range K, aRe k) (∑ k ∈ range K, aIm k) wRe wIm raw264 := by
        have hoSR : o.sumARe = st.sumARe := rfl
        have hoSI : o.sumAIm = st.sumAIm := rfl
        dsimp only [dec]; rw [hoSR, hoSI, hsR, hsI]
      rw [hdecEq]; exact hd2
    exact (complex_norm_le_sqrt2_of_coords (ε := 1 / Q48R) (by positivity) hreM himM).trans_eq (mul_one_div 1.42 Q48R)
  have hdecNorm : ‖cn48Val dec‖ ≤ 1.01 * ((o.l1A : ℝ) / Q30R) + 2 / Q48R := by
    have hl1Eq : o.l1A = st.l1A := rfl
    rw [hl1Eq]
    have := norm_sub_norm_le (cn48Val dec) exactC
    have h142 : (1.42 : ℝ) / Q48R ≤ 2 / Q48R := div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    linarith
  refine ⟨?_, hdecNorm⟩
  set midC : ℂ := ∑ k ∈ range K, expI (-betaR * (k : ℝ) ^ 2 + betaR * ((((slot - k : Nat) : ℤ) - ((cIdx + K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2) *
    binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r
  have hexMid : ‖exactC - midC‖ ≤
      6.69 * ((st.l1A : ℝ) / Q30R) / Q30R + 1.43 * (K : ℝ) / Q30R + ∑ k ∈ range K, binSieveErr tcR (bins k) := by
    dsimp only [exactC, midC]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ range K,
        ‖aRealOf (aRe k) (aIm k) * cRealOf (cRe (slot - k)) (cIm (slot - k)) -
          expI (-betaR * (k : ℝ) ^ 2 + betaR * ((((slot - k : Nat) : ℤ) - ((cIdx + K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2) *
            binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ ≤
        6.69 * ‖aRealOf (aRe k) (aIm k)‖ / Q30R + 1.43 / Q30R + binSieveErr tcR (bins k) := by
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
          ‖aRealOf (aRe k) (aIm k)‖ * (4.05 / Q30R) := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hcErr (slot - k) (by omega)) (norm_nonneg _)
      have hB : ‖(aRealOf (aRe k) (aIm k) - expI (-betaR * (k : ℝ) ^ 2) *
            binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r) * expI φ‖ ≤
          ‖aRealOf (aRe k) (aIm k)‖ * (2.64 / Q30R) + 1.43 / Q30R + binSieveErr tcR (bins k) := by
        rw [norm_mul, norm_expI, mul_one]; exact haErr k hkLt
      have htri := (norm_add_le _ _).trans (add_le_add hA hB)
      have h669 : ‖aRealOf (aRe k) (aIm k)‖ * (4.05 / Q30R) + ‖aRealOf (aRe k) (aIm k)‖ * (2.64 / Q30R) =
          6.69 * ‖aRealOf (aRe k) (aIm k)‖ / Q30R := by ring
      linarith
    calc _ ≤ ∑ k ∈ range K, (6.69 * ‖aRealOf (aRe k) (aIm k)‖ / Q30R + 1.43 / Q30R + binSieveErr tcR (bins k)) :=
          Finset.sum_le_sum hterm
      _ = 6.69 * (∑ k ∈ range K, ‖aRealOf (aRe k) (aIm k)‖) / Q30R + 1.43 * (K : ℝ) / Q30R +
            ∑ k ∈ range K, binSieveErr tcR (bins k) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.sum_div, ← Finset.mul_sum]; ring
      _ ≤ 6.69 * ((st.l1A : ℝ) / Q30R) / Q30R + 1.43 * (K : ℝ) / Q30R + ∑ k ∈ range K, binSieveErr tcR (bins k) := by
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
  have herrCmp : 1.42 / Q48R + 6.69 * ((st.l1A : ℝ) / Q30R) / Q30R + 1.43 * (K : ℝ) / Q30R + 100 / Q48R ≤
      (o.convErr48 : ℝ) / Q48R := by
    have hdef : o.convErr48 = 9 * (Nat.shiftRight st.l1A 12) + 2 * K * 2 ^ 18 + 1024 := by
      dsimp only [o, finalizeOrder]; unfold OrderPackState.finish; dsimp only
      simp only [nat_add_eq, nat_mul_eq, nat_shiftLeft_mul, one_mul]
    rw [hdef]; push_cast
    have hsh := (nat_shiftRight_bounds st.l1A 12).2
    have hposL1 : (0 : ℝ) ≤ (st.l1A : ℝ) := Nat.cast_nonneg _
    have hposK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
    push_cast at hsh; norm_num at hsh ⊢; linarith
  have htri1 := norm_sub_le_norm_sub_add_norm_sub (cn48Val dec) exactC midC
  have htri2 := norm_sub_le_norm_sub_add_norm_sub (cn48Val dec) midC target
  linarith

/-- Soundness of `extractCombineOrders`: combines `R` orders into the truncated Taylor sum of `headSumC`! -/
theorem extractCombineOrders_spec {shBits kBaBc2 wRe wIm zMag48 : Nat} {zNeg : Bool} {zR : ℝ}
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
        let raw := Nat.land (Nat.shiftRight chunks[i] shBits) KRON_MASK264
        let c := decodeSlotCN48 kBaBc2 (orderSums[i]).1 (orderSums[i]).2 wRe wIm raw
        ‖cn48Val c - targets (r + i)‖ ≤ ordErrs (r + i) ∧
        ‖cn48Val c‖ ≤ 1.01 * maxL1R + 2 / Q48R) →
      let out := extractCombineOrders shBits kBaBc2 wRe wIm zNeg zMag48 r sNeg sMag accRe accIm chunks orderSums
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
    | nil => simp [extractCombineOrders]
    | cons _ _ => simp at hlen
  | cons ch chs ih =>
    intro r sNeg sMag accRe accIm orderSums targets ordErrs maxL1R hrLen hlen hL0 hL1000 hord0 haccR haccI hsErr hsMagLe hdec
    cases orderSums with
    | nil => simp at hlen
    | cons sPair ss =>
      rcases sPair with ⟨sR, sI⟩
      simp only [List.length_cons] at hrLen hlen
      unfold extractCombineOrders; dsimp only
      set raw := Nat.land (Nat.shiftRight ch shBits) KRON_MASK264
      set c := decodeSlotCN48 kBaBc2 sR sI wRe wIm raw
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
      calc ‖cn48Val (extractCombineOrders shBits kBaBc2 wRe wIm zNeg zMag48 (Nat.add r 1) sNegNext sMagNext
                (n48Add accRe dRe) (n48Add accIm dIm) chs ss) -
              (cn48Val ⟨accRe, accIm⟩ +
                ((∑ i ∈ range chs.length, ((-Complex.I * (zR : ℂ)) ^ (Nat.add r 1 + i) / (Nat.factorial (Nat.add r 1 + i) : ℂ)) * targets (Nat.add r 1 + i)) +
                  ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * targets r))‖
          = ‖(cn48Val (extractCombineOrders shBits kBaBc2 wRe wIm zNeg zMag48 (Nat.add r 1) sNegNext sMagNext
                (n48Add accRe dRe) (n48Add accIm dIm) chs ss) -
                (cn48Val ⟨accRe, accIm⟩ + cn48Val ⟨dRe, dIm⟩ +
                  ∑ i ∈ range chs.length, ((-Complex.I * (zR : ℂ)) ^ (Nat.add r 1 + i) / (Nat.factorial (Nat.add r 1 + i) : ℂ)) * targets (Nat.add r 1 + i))) +
              (cn48Val ⟨dRe, dIm⟩ - ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * targets r)‖ := by
              congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add hih hterm0)


end Buthe.StageTwo.Opt.OSBridge
