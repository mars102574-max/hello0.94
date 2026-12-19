import Psi094.Q40.Kernel
import Opt.OSFFTKroneckerQ40

namespace Psi094.Q40
open Complex Finset Native Enclosure Zeta.RiemannSiegel
open Buthe.StageTwo Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.StageTwo.Opt.OSKroneckerQ40 (Q40R Q40R_pos Q80R)
set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def PackBundle40.getSt (pb : PackBundle40) : Nat → OrderPackState40
  | 0 => pb.st0
  | 1 => pb.st1
  | 2 => pb.st2
  | 3 => pb.st3
  | 4 => pb.st4
  | 5 => pb.st5
  | 6 => pb.st6
  | 7 => pb.st7
  | _ => OrderPackState40.empty

noncomputable def aRealOf (ar ai : Nat) : ℂ :=
  ⟨((ar : ℝ) - (KRON40_BA : ℝ)) / Q40R, ((ai : ℝ) - (KRON40_BA : ℝ)) / Q40R⟩

noncomputable def cRealOf (cr ci : Nat) : ℂ :=
  ⟨((cr : ℝ) - (KRON40_BC : ℝ)) / Q40R, ((ci : ℝ) - (KRON40_BC : ℝ)) / Q40R⟩

private theorem polyVal_append_singleton (B : Nat) (xs : List Nat) (x : Nat) :
    polyVal B (xs ++ [x]) = polyVal B xs + x * B ^ xs.length := by
  induction xs with
  | nil => simp [polyVal]
  | cons a rest ih =>
    simp only [List.cons_append, polyVal, ih, List.length_cons, pow_succ']
    ring

def OrderPackState40.Good (tcR halfDuR betaR : ℝ) (r kCount slotInChunk : Nat)
    (bins : Nat → Finset Nat) (st : OrderPackState40) : Prop :=
  ∃ aRe aIm : Nat → Nat,
    st.chunksRev.length = kCount / 64 ∧
    kCount = 64 * st.chunksRev.length + slotInChunk ∧
    slotInChunk < 64 ∧
    (∀ k < kCount, aRe k ≤ KRON40_BA2 ∧ aIm k ≤ KRON40_BA2) ∧
    st.sumARe = ∑ k ∈ range kCount, aRe k ∧
    st.sumAIm = ∑ k ∈ range kCount, aIm k ∧
    st.l1A = ∑ k ∈ range kCount,
      ((if Nat.ble KRON40_BA (aRe k) then Nat.sub (aRe k) KRON40_BA else Nat.sub KRON40_BA (aRe k)) +
       (if Nat.ble KRON40_BA (aIm k) then Nat.sub (aIm k) KRON40_BA else Nat.sub KRON40_BA (aIm k))) ∧
    st.curChunk = ∑ i ∈ range slotInChunk,
      (aRe (64 * st.chunksRev.length + i) + aIm (64 * st.chunksRev.length + i) * 2 ^ 108) * (2 ^ 324) ^ i ∧
    polyVal (2 ^ (64 * KRON40_SLOT)) st.chunksRev.reverse =
      ∑ k ∈ range (64 * st.chunksRev.length), (aRe k + aIm k * 2 ^ 108) * (2 ^ 324) ^ k ∧
    (∀ k < kCount,
      ‖aRealOf (aRe k) (aIm k) -
        expI (-betaR * (k : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ ≤
        ‖aRealOf (aRe k) (aIm k)‖ * (1.26 / Q40R) + 1.45 / Q40R + binSieveErr tcR (bins k))

theorem orderPackState_empty_good (tcR halfDuR betaR : ℝ) (r : Nat) (bins : Nat → Finset Nat) :
    OrderPackState40.empty.Good tcR halfDuR betaR r 0 0 bins :=
  ⟨fun _ => 0, fun _ => 0, rfl, rfl, by decide, fun _ h => by omega,
    by simp [OrderPackState40.empty], by simp [OrderPackState40.empty],
    by simp [OrderPackState40.empty], by simp [OrderPackState40.empty],
    by simp [OrderPackState40.empty, polyVal], fun _ h => by omega⟩

private theorem pow_64_kron_slot : 2 ^ (64 * KRON40_SLOT) = (2 ^ 324) ^ 64 := by
  unfold KRON40_SLOT; rw [Nat.mul_comm, pow_mul]

private theorem pow_kron_mul (i c : Nat) :
    (2 ^ 324) ^ i * (2 ^ (64 * KRON40_SLOT)) ^ c = (2 ^ 324) ^ (64 * c + i) := by
  rw [pow_64_kron_slot, ← pow_mul (2 ^ 324) 64 c, ← pow_add, Nat.add_comm]

private theorem orderPackState_step_chunk {tcR halfDuR betaR : ℝ} {r kCount slotInChunk ar ai : Nat}
    {bins bins' : Nat → Finset Nat} {st : OrderPackState40}
    (hst : st.Good tcR halfDuR betaR r kCount slotInChunk bins)
    (hbinsSame : ∀ k < kCount, bins' k = bins k)
    (har : ar ≤ KRON40_BA2) (hai : ai ≤ KRON40_BA2)
    (herrNew : ‖aRealOf ar ai -
        expI (-betaR * (kCount : ℝ) ^ 2) *
          binTarget tcR halfDuR (halfDuR + (kCount : ℝ) * (2 * halfDuR)) (bins' kCount) r‖ ≤
        ‖aRealOf ar ai‖ * (1.26 / Q40R) + 1.45 / Q40R + binSieveErr tcR (bins' kCount)) :
    let flush := Nat.beq slotInChunk 63
    let sh := slotInChunk * KRON40_SLOT
    let slot := Nat.add ar (Nat.shiftLeft ai KRON40_SUB)
    let ch := Nat.add st.curChunk (Nat.shiftLeft slot sh)
    let absR := if Nat.ble KRON40_BA ar then Nat.sub ar KRON40_BA else Nat.sub KRON40_BA ar
    let absI := if Nat.ble KRON40_BA ai then Nat.sub ai KRON40_BA else Nat.sub KRON40_BA ai
    let st' : OrderPackState40 :=
      if flush then ⟨0, ch :: st.chunksRev, Nat.add st.sumARe ar, Nat.add st.sumAIm ai, Nat.add st.l1A (Nat.add absR absI)⟩
      else ⟨ch, st.chunksRev, Nat.add st.sumARe ar, Nat.add st.sumAIm ai, Nat.add st.l1A (Nat.add absR absI)⟩
    st'.Good tcR halfDuR betaR r (kCount + 1) (if flush then 0 else slotInChunk + 1) bins' := by
  intro flush sh slot ch absR absI st'
  obtain ⟨aRe, aIm, hlen, hkEq, hslLt, hba, hsR, hsI, hl1, hcur, hpoly, herr⟩ := hst
  let aRe' : Nat → Nat := fun k => if k = kCount then ar else aRe k
  let aIm' : Nat → Nat := fun k => if k = kCount then ai else aIm k
  have hslotVal : slot = ar + ai * 2 ^ 108 := by
    dsimp only [slot]; rw [nat_add_eq, nat_shiftLeft_mul]
  have hshVal : Nat.shiftLeft slot sh = (ar + ai * 2 ^ 108) * (2 ^ 324) ^ slotInChunk := by
    dsimp only [sh]; rw [hslotVal, nat_shiftLeft_mul, show slotInChunk * KRON40_SLOT = 324 * slotInChunk by unfold KRON40_SLOT; ring, pow_mul]
  have hchSum : ch = ∑ i ∈ range (slotInChunk + 1),
      (aRe' (64 * st.chunksRev.length + i) + aIm' (64 * st.chunksRev.length + i) * 2 ^ 108) * (2 ^ 324) ^ i := by
    rw [Finset.sum_range_succ]
    have hlt : ∑ i ∈ range slotInChunk,
        (aRe' (64 * st.chunksRev.length + i) + aIm' (64 * st.chunksRev.length + i) * 2 ^ 108) * (2 ^ 324) ^ i = st.curChunk := by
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
  have hba' : ∀ k < kCount + 1, aRe' k ≤ KRON40_BA2 ∧ aIm' k ≤ KRON40_BA2 := by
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
      ((if Nat.ble KRON40_BA (aRe' k) then Nat.sub (aRe' k) KRON40_BA else Nat.sub KRON40_BA (aRe' k)) +
       (if Nat.ble KRON40_BA (aIm' k) then Nat.sub (aIm' k) KRON40_BA else Nat.sub KRON40_BA (aIm' k))) := by
    rw [Finset.sum_range_succ]
    have : ∑ k ∈ range kCount,
        ((if Nat.ble KRON40_BA (aRe' k) then Nat.sub (aRe' k) KRON40_BA else Nat.sub KRON40_BA (aRe' k)) +
         (if Nat.ble KRON40_BA (aIm' k) then Nat.sub (aIm' k) KRON40_BA else Nat.sub KRON40_BA (aIm' k))) = st.l1A := by
      rw [hl1]; refine Finset.sum_congr rfl fun k hk => by simp only [aRe', aIm', (Finset.mem_range.mp hk).ne, ↓reduceIte]
    rw [this]; simp only [aRe', aIm', absR, absI, ↓reduceIte, nat_add_eq]
  have herr' : ∀ k < kCount + 1,
      ‖aRealOf (aRe' k) (aIm' k) -
        expI (-betaR * (k : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins' k) r‖ ≤
        ‖aRealOf (aRe' k) (aIm' k)‖ * (1.26 / Q40R) + 1.45 / Q40R + binSieveErr tcR (bins' k) := by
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

private theorem pushBin_unfold (st st' : OrderPackState40) (sh : Nat) (flush : Bool) (z : CN48)
    (h : (let rr := Nat.shiftRight z.re 8
          let ii := Nat.shiftRight z.im 8
          if Nat.ble KRON40_LO_A rr && Nat.ble rr KRON40_HI_A &&
             Nat.ble KRON40_LO_A ii && Nat.ble ii KRON40_HI_A then
            let ar := Nat.sub rr KRON40_LO_A
            let ai := Nat.sub ii KRON40_LO_A
            let absR := if Nat.ble KRON40_BA ar then Nat.sub ar KRON40_BA else Nat.sub KRON40_BA ar
            let absI := if Nat.ble KRON40_BA ai then Nat.sub ai KRON40_BA else Nat.sub KRON40_BA ai
            let slot := Nat.add ar (Nat.shiftLeft ai KRON40_SUB)
            let ch := Nat.add st.curChunk (Nat.shiftLeft slot sh)
            let sR := Nat.add st.sumARe ar
            let sI := Nat.add st.sumAIm ai
            let l1 := Nat.add st.l1A (Nat.add absR absI)
            if flush then some ⟨0, ch :: st.chunksRev, sR, sI, l1⟩
            else some ⟨ch, st.chunksRev, sR, sI, l1⟩
          else none) = some st') :
    let rr := Nat.shiftRight z.re 8
    let ii := Nat.shiftRight z.im 8
    KRON40_LO_A ≤ rr ∧ rr ≤ KRON40_HI_A ∧ KRON40_LO_A ≤ ii ∧ ii ≤ KRON40_HI_A ∧
    let ar := Nat.sub rr KRON40_LO_A
    let ai := Nat.sub ii KRON40_LO_A
    let absR := if Nat.ble KRON40_BA ar then Nat.sub ar KRON40_BA else Nat.sub KRON40_BA ar
    let absI := if Nat.ble KRON40_BA ai then Nat.sub ai KRON40_BA else Nat.sub KRON40_BA ai
    let slot := Nat.add ar (Nat.shiftLeft ai KRON40_SUB)
    let ch := Nat.add st.curChunk (Nat.shiftLeft slot sh)
    st' = if flush then ⟨0, ch :: st.chunksRev, Nat.add st.sumARe ar, Nat.add st.sumAIm ai, Nat.add st.l1A (Nat.add absR absI)⟩
          else ⟨ch, st.chunksRev, Nat.add st.sumARe ar, Nat.add st.sumAIm ai, Nat.add st.l1A (Nat.add absR absI)⟩ := by
  dsimp only at h ⊢
  set rr := Nat.shiftRight z.re 8
  set ii := Nat.shiftRight z.im 8
  by_cases hc : (Nat.ble KRON40_LO_A rr && Nat.ble rr KRON40_HI_A &&
      Nat.ble KRON40_LO_A ii && Nat.ble ii KRON40_HI_A) = true
  · rw [if_pos hc] at h
    simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨hloR, hhiR⟩, hloI⟩, hhiI⟩
    refine ⟨Nat.le_of_ble_eq_true hloR, Nat.le_of_ble_eq_true hhiR,
            Nat.le_of_ble_eq_true hloI, Nat.le_of_ble_eq_true hhiI, ?_⟩
    cases flush <;> simp only [Bool.false_eq_true, ite_true, ite_false, Option.some.injEq] at h ⊢ <;> exact h.symm
  · rw [if_neg hc] at h; cases h

theorem orderPackState_pushBin_good {tcR halfDuR betaR : ℝ} {r kCount slotInChunk : Nat}
    {bins bins' : Nat → Finset Nat} {st st' : OrderPackState40} {v pre : CN48}
    (hst : st.Good tcR halfDuR betaR r kCount slotInChunk bins)
    (hbinsSame : ∀ k < kCount, bins' k = bins k)
    (hvBound : |n48Val v.re| ≤ 600 ∧ |n48Val v.im| ≤ 600)
    (hvErr : ‖cn48Val v - binTarget tcR halfDuR (halfDuR + (kCount : ℝ) * (2 * halfDuR)) (bins' kCount) r‖ ≤
      binSieveErr tcR (bins' kCount))
    (hpreErr : ‖cn48Val pre - expI (-betaR * (kCount : ℝ) ^ 2)‖ ≤ 1.25 / Q40R)
    (hpush : st.pushBin (slotInChunk * KRON40_SLOT) (Nat.beq slotInChunk 63) v pre = some st') :
    st'.Good tcR halfDuR betaR r (kCount + 1) (if Nat.beq slotInChunk 63 then 0 else slotInChunk + 1) bins' := by
  have hQ40R : 0 < Q40R := Q40R_pos
  have hrnd : (1.42:ℝ)/Q40R + 4/Q48R ≤ 1.45/Q40R := by unfold Q40R Q48R Q48; norm_num
  have hrnd2 : (1.42:ℝ)/Q40R + 4/Q48R + 0.005/Q40R ≤ 1.45/Q40R := by unfold Q40R Q48R Q48; norm_num
  set z := CN48.mul v pre
  obtain ⟨hloRN, hhiRN, hloIN, hhiIN, hstEq⟩ :=
    pushBin_unfold st st' (slotInChunk * KRON40_SLOT) (Nat.beq slotInChunk 63) z hpush
  set rr := Nat.shiftRight z.re 8
  set ii := Nat.shiftRight z.im 8
  set ar := Nat.sub rr KRON40_LO_A
  set ai := Nat.sub ii KRON40_LO_A
  have hsubBA2 : ∀ {w : Nat}, w ≤ KRON40_HI_A → Nat.sub w KRON40_LO_A ≤ KRON40_BA2 := fun hhi => by
    rw [nat_sub_eq]; exact (Nat.sub_le_sub_right hhi KRON40_LO_A).trans (by unfold KRON40_HI_A KRON40_LO_A KRON40_BA2; decide)
  have har : ar ≤ KRON40_BA2 := hsubBA2 hhiRN
  have hai : ai ≤ KRON40_BA2 := hsubBA2 hhiIN
  have haRound : ‖aRealOf ar ai - cn48Val z‖ ≤ 1.42 / Q40R := by
    have hcoord : ∀ (w : Nat), KRON40_LO_A ≤ Nat.shiftRight w 8 →
        |(((Nat.sub (Nat.shiftRight w 8) KRON40_LO_A : Nat) : ℝ) - (KRON40_BA : ℝ)) / Q40R - n48Val w| ≤ 1 / Q40R := by
      intro w hlo
      have hsh := abs_nat_shiftRight_sub_le w 8
      have hB : (KRON40_LO_A : ℝ) + (KRON40_BA : ℝ) = B48R / ((2 ^ 8 : Nat) : ℝ) := by
        unfold KRON40_LO_A KRON40_BA B48R B48; norm_num
      have hQ : Q40R * ((2 ^ 8 : Nat) : ℝ) = Q48R := by unfold Q40R Q48R Q48; norm_num
      have hcast : (((Nat.sub (Nat.shiftRight w 8) KRON40_LO_A : Nat) : ℝ) - (KRON40_BA : ℝ)) / Q40R - n48Val w =
          (((Nat.shiftRight w 8 : Nat) : ℝ) - (w : ℝ) / ((2 ^ 8 : Nat) : ℝ)) / Q40R := by
        change (((Nat.shiftRight w 8 - KRON40_LO_A : Nat) : ℝ) - (KRON40_BA : ℝ)) / Q40R - ((w : ℝ) - B48R) / Q48R = _
        rw [Nat.cast_sub hlo, ← hQ]
        have h18 : ((2 ^ 8 : Nat) : ℝ) ≠ 0 := by positivity
        have hB' : B48R = ((KRON40_LO_A : ℝ) + (KRON40_BA : ℝ)) * ((2 ^ 8 : Nat) : ℝ) := by
          rw [hB, div_mul_cancel₀ _ h18]
        rw [hB']; field_simp [Q40R_pos.ne', h18]; ring
      rw [hcast, abs_div, abs_of_pos Q40R_pos]
      exact div_le_div_of_nonneg_right hsh Q40R_pos.le
    refine (complex_norm_le_sqrt2_of_coords (ε := 1 / Q40R) (by positivity) ?_ ?_).trans_eq (mul_one_div 1.42 Q40R)
    · exact hcoord z.re hloRN
    · exact hcoord z.im hloIN
  have hpreB : |n48Val pre.re| ≤ 1.05 ∧ |n48Val pre.im| ≤ 1.05 ∧ |n48Val pre.re + n48Val pre.im| ≤ 1.5 := by
    have hq : (1.25 : ℝ) / Q40R ≤ 0.01 := by unfold Q40R; norm_num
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
      ‖cn48Val v‖ * (1.25 / Q40R) := by
    rw [show cn48Val v * cn48Val pre - expI (-betaR * (kCount : ℝ) ^ 2) * cn48Val v =
        cn48Val v * (cn48Val pre - expI (-betaR * (kCount : ℝ) ^ 2)) by ring, norm_mul]
    exact mul_le_mul_of_nonneg_left hpreErr (norm_nonneg _)
  have hnormV : ‖cn48Val v‖ * (1.25 / Q40R) ≤ ‖aRealOf ar ai‖ * (1.26 / Q40R) + 0.005 / Q40R := by
    have hq48 : (4 : ℝ) / Q48R ≤ 0.016 / Q40R := by unfold Q48R Q48 Q40R; norm_num
    have hq30 : (1.25 : ℝ) / Q40R ≤ 1 / 1000000 := by unfold Q40R; norm_num
    have hle1 : ‖cn48Val v‖ ≤ ‖aRealOf ar ai‖ + 1.45 / Q40R + ‖cn48Val v‖ * (1.25 / Q40R) := by
      have h1 : ‖cn48Val v‖ = ‖expI (-betaR * (kCount : ℝ) ^ 2) * cn48Val v‖ := by
        rw [norm_mul, norm_expI, one_mul]
      have h2 := norm_sub_norm_le (expI (-betaR * (kCount : ℝ) ^ 2) * cn48Val v) (aRealOf ar ai)
      have h3 : ‖expI (-betaR * (kCount : ℝ) ^ 2) * cn48Val v - aRealOf ar ai‖ ≤
          1.42 / Q40R + 4 / Q48R + ‖cn48Val v‖ * (1.25 / Q40R) := by
        rw [norm_sub_rev]
        have t1 := norm_sub_le_norm_sub_add_norm_sub (aRealOf ar ai) (cn48Val z) (expI (-betaR * (kCount : ℝ) ^ 2) * cn48Val v)
        have t2 := norm_sub_le_norm_sub_add_norm_sub (cn48Val z) (cn48Val v * cn48Val pre) (expI (-betaR * (kCount : ℝ) ^ 2) * cn48Val v)
        linarith
      linarith
    have hle2 : ‖cn48Val v‖ * (1 - 1.25 / Q40R) ≤ ‖aRealOf ar ai‖ + 1.45 / Q40R := by linarith
    have hfac : 1.25 / Q40R ≤ (1.26 / Q40R) * (1 - 1.25 / Q40R) := by
      have : (1.26 / Q40R) * (1 - 1.25 / Q40R) - 1.25 / Q40R = (0.01 - 1.26 * (1.25 / Q40R)) / Q40R := by ring
      rw [← sub_nonneg, this]; exact div_nonneg (by linarith) Q40R_pos.le
    have h3 : ‖cn48Val v‖ * (1.25 / Q40R) ≤ (1.26 / Q40R) * (‖cn48Val v‖ * (1 - 1.25 / Q40R)) := by
      calc _ ≤ ‖cn48Val v‖ * ((1.26 / Q40R) * (1 - 1.25 / Q40R)) := mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
        _ = _ := by ring
    have h4 : (1.26 / Q40R) * (‖aRealOf ar ai‖ + 1.45 / Q40R) ≤ ‖aRealOf ar ai‖ * (1.26 / Q40R) + 0.005 / Q40R := by
      have : (1.26 / Q40R) * (1.45 / Q40R) ≤ 0.005 / Q40R := by unfold Q40R; norm_num
      linarith
    exact h3.trans ((mul_le_mul_of_nonneg_left hle2 (by positivity)).trans h4)
  have herrNew : ‖aRealOf ar ai -
      expI (-betaR * (kCount : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (kCount : ℝ) * (2 * halfDuR)) (bins' kCount) r‖ ≤
      ‖aRealOf ar ai‖ * (1.26 / Q40R) + 1.45 / Q40R + binSieveErr tcR (bins' kCount) := by
    have hq48 : (4 : ℝ) / Q48R ≤ 0.016 / Q40R := by unfold Q48R Q48 Q40R; norm_num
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

theorem orderPackState_pushZeroBin_good {tcR halfDuR betaR : ℝ} {r kCount slotInChunk : Nat}
    {bins bins' : Nat → Finset Nat} {st : OrderPackState40}
    (hst : st.Good tcR halfDuR betaR r kCount slotInChunk bins)
    (hbinsSame : ∀ k < kCount, bins' k = bins k)
    (hbinEmpty : bins' kCount = ∅) :
    (st.pushZeroBin (slotInChunk * KRON40_SLOT) (Nat.beq slotInChunk 63)).Good
      tcR halfDuR betaR r (kCount + 1) (if Nat.beq slotInChunk 63 then 0 else slotInChunk + 1) bins' := by
  have har : KRON40_BA ≤ KRON40_BA2 := by unfold KRON40_BA KRON40_BA2; decide
  have herrNew : ‖aRealOf KRON40_BA KRON40_BA -
      expI (-betaR * (kCount : ℝ) ^ 2) *
        binTarget tcR halfDuR (halfDuR + (kCount : ℝ) * (2 * halfDuR)) (bins' kCount) r‖ ≤
      ‖aRealOf KRON40_BA KRON40_BA‖ * (1.26 / Q40R) + 1.45 / Q40R + binSieveErr tcR (bins' kCount) := by
    have ha0 : aRealOf KRON40_BA KRON40_BA = 0 := by apply Complex.ext <;> simp [aRealOf]
    rw [ha0, hbinEmpty]; simp only [binTarget, binSieveErr, Finset.sum_empty, mul_zero, sub_zero, norm_zero, zero_mul, zero_add, add_zero]
    unfold Q40R; positivity
  have hstep := orderPackState_step_chunk hst hbinsSame har har herrNew
  unfold OrderPackState40.pushZeroBin ZERO_A_SLOT40
  have hble : Nat.ble KRON40_BA KRON40_BA = true := Nat.ble_eq.mpr le_rfl
  have hsub0 : Nat.sub KRON40_BA KRON40_BA = 0 := Nat.sub_self KRON40_BA
  simpa only [hble, ite_true, hsub0, nat_add_eq, Nat.add_zero] using hstep

theorem orderPackState_finish_good {tcR halfDuR betaR : ℝ} {r kCount slotInChunk : Nat}
    {bins : Nat → Finset Nat} {st : OrderPackState40}
    (hkLe : kCount ≤ 65536)
    (hst : st.Good tcR halfDuR betaR r kCount slotInChunk bins) :
    let (pkA, sR, sI, l1) := st.finish (!Nat.beq slotInChunk 0)
    ∃ aRe aIm : Nat → Nat,
      (∀ k < kCount, aRe k ≤ KRON40_BA2 ∧ aIm k ≤ KRON40_BA2) ∧
      sR = ∑ k ∈ range kCount, aRe k ∧
      sI = ∑ k ∈ range kCount, aIm k ∧
      l1 = ∑ k ∈ range kCount,
        ((if Nat.ble KRON40_BA (aRe k) then Nat.sub (aRe k) KRON40_BA else Nat.sub KRON40_BA (aRe k)) +
         (if Nat.ble KRON40_BA (aIm k) then Nat.sub (aIm k) KRON40_BA else Nat.sub KRON40_BA (aIm k))) ∧
      pkA = ∑ k ∈ range kCount, (aRe k + aIm k * 2 ^ 108) * (2 ^ 324) ^ k ∧
      (∀ k < kCount,
        ‖aRealOf (aRe k) (aIm k) -
          expI (-betaR * (k : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ ≤
          ‖aRealOf (aRe k) (aIm k)‖ * (1.26 / Q40R) + 1.45 / Q40R + binSieveErr tcR (bins k)) := by
  obtain ⟨aRe, aIm, hlen, hkEq, hslLt, hba, hsR, hsI, hl1, hcur, hpoly, herr⟩ := hst
  unfold OrderPackState40.finish; dsimp only
  refine ⟨aRe, aIm, hba, hsR, hsI, hl1, ?_, herr⟩
  by_cases hs0 : slotInChunk = 0
  · have hb : (!Nat.beq slotInChunk 0) = false := by rw [Nat.beq_eq.mpr hs0]; rfl
    simp only [hb, Bool.false_eq_true, ite_false]
    have hchLen : st.chunksRev.reverse.length ≤ 2 ^ 16 := by
      clear hcur hpoly hsR hsI hl1 hba herr; rw [List.length_reverse, hlen]; omega
    rw [packBottomUpAux_eq 16 (Nat.mul 64 KRON40_SLOT) st.chunksRev.reverse hchLen, nat_mul_eq, hpoly]
    rw [show 64 * st.chunksRev.length = kCount by clear hcur hpoly hsR hsI hl1 hba herr; omega]
  · have hb : (!Nat.beq slotInChunk 0) = true := by
      have : Nat.beq slotInChunk 0 = false := Bool.eq_false_iff.mpr fun h => hs0 (Nat.eq_of_beq_eq_true h)
      rw [this]; rfl
    simp only [hb, ite_true]
    have hchLen : (st.curChunk :: st.chunksRev).reverse.length ≤ 2 ^ 16 := by
      clear hcur hpoly hsR hsI hl1 hba herr; rw [List.length_reverse, List.length_cons, hlen]; omega
    rw [packBottomUpAux_eq 16 (Nat.mul 64 KRON40_SLOT) (st.curChunk :: st.chunksRev).reverse hchLen, nat_mul_eq,
      List.reverse_cons, polyVal_append_singleton, List.length_reverse, hpoly, hcur]
    conv_rhs => rw [hkEq, Finset.sum_range_add]
    refine congrArg (_ + ·) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, pow_kron_mul]


#print axioms orderPackState_finish_good

end Psi094.Q40
