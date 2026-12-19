import Psi094.Q40.Order

namespace Psi094.Q40
open Complex Finset Native Enclosure Zeta.RiemannSiegel
open Buthe.StageTwo Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.StageTwo.Opt.OSKroneckerQ40 (Q40R Q40R_pos Q80R)
set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def PackBundle40.Good (tcR halfDuR betaR : ℝ) (R : Nat) (bins : Nat → Finset Nat) (pb : PackBundle40) : Prop :=
  pb.slotInChunk = pb.kIdx % 64 ∧
  pb.shInChunk = pb.slotInChunk * KRON40_SLOT ∧
  pb.kIdx ≤ 65536 ∧
  ‖cn48Val pb.chirpW - expI (-betaR * (2 * (pb.kIdx : ℝ) + 1))‖ ≤
    320 / Q48R ∧
  ‖cn48Val pb.chirpZ - expI (-betaR * (pb.kIdx : ℝ) ^ 2)‖ ≤
    320 / Q48R ∧
  ∀ r < R, (pb.getSt r).Good tcR halfDuR betaR r pb.kIdx pb.slotInChunk bins

theorem packBundle_init_good40 {tcR halfDuR : ℝ} {R beta96 : Nat} (hbeta : beta96 ≤ 2 ^ 99)
    (bins : Nat → Finset Nat) :
    (PackBundle40.init beta96).Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins := by
  refine ⟨rfl, rfl, Nat.zero_le _, ?_, ?_, fun r _ => ?_⟩
  · have ⟨hr, hi⟩ := cosSinNeg48_spec (hbeta.trans (by norm_num : 2 ^ 99 ≤ 2 ^ 140))
    have h1 := norm_cn48Val_sub_expI_of_coords (by positivity) hr hi
    have h2 : 1.42 * (224 / Q48R) ≤ 320 / Q48R := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    have hθ : -((beta96 : ℝ) / Q96R) = -((beta96 : ℝ) / Q96R) * (2 * ((0 : Nat) : ℝ) + 1) := by ring
    rw [hθ] at h1
    simpa [PackBundle40.init] using h1.trans h2
  · simp only [PackBundle40.init, cn48Val_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      expI_zero, sub_self, norm_zero]
    positivity
  · match r with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 =>
      exact orderPackState_empty_good tcR halfDuR ((beta96 : ℝ) / Q96R) _ bins

private theorem packBundle_advanceChirp_spec {tcR halfDuR : ℝ} {R beta96 : Nat} {step2Neg : CN48}
    {bins : Nat → Finset Nat} {pb : PackBundle40}
    (hbeta : beta96 ≤ 2 ^ 99) (hkLt : pb.kIdx < 65536)
    (_hstep : ‖cn48Val step2Neg - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R)
    (hpb : pb.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins) :
    let (kN, slN, shN, zN, wN) := pb.advanceChirp beta96 step2Neg
    kN = pb.kIdx + 1 ∧
    slN = (if Nat.beq pb.slotInChunk 63 then 0 else pb.slotInChunk + 1) ∧
    slN = kN % 64 ∧ shN = slN * KRON40_SLOT ∧
    ‖cn48Val wN - expI (-((beta96 : ℝ) / Q96R) * (2 * (kN : ℝ) + 1))‖ ≤ 320 / Q48R ∧
    ‖cn48Val zN - expI (-((beta96 : ℝ) / Q96R) * (kN : ℝ) ^ 2)‖ ≤
      320 / Q48R := by
  obtain ⟨hslMod, hshEq, _, _, _, _⟩ := hpb
  have hslLt : pb.slotInChunk < 64 := by rw [hslMod]; exact Nat.mod_lt _ (by decide)
  unfold PackBundle40.advanceChirp; dsimp only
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
    have hkLe : pb.kIdx + 1 ≤ 65536 := by omega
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
    refine ⟨trivial, trivial, by change pb.slotInChunk + 1 = (pb.kIdx + 1) % 64; omega,
      by rw [hshEq, nat_add_eq, nat_add_eq]; ring, ?_, ?_⟩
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
private theorem commitBin_body_destruct {R : Nat} {st6 st7 : OrderPackState40}
    {o0 o1 o2 o3 o4 o5 o6 o7 : Option OrderPackState40}
    {adv : Nat × Nat × Nat × CN48 × CN48} {pb' : PackBundle40}
    (h : PackBundle40.commitBin.match_8 (fun _ _ _ _ _ _ => Option PackBundle40) o0 o1 o2 o3 o4 o5
      (fun s0 s1 s2 s3 s4 s5 =>
        PackBundle40.commitBin.match_6 (fun _ => Option PackBundle40) adv fun kN slN shN zN wN =>
          if Nat.ble R 6 then
            some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                   st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5, st6 := st6, st7 := st7 }
          else if Nat.beq R 7 then
            PackBundle40.commitBin.match_1 (fun _ => Option PackBundle40) o6
              (fun s6 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5, st6 := s6, st7 := st7 })
              (fun _ => none)
          else
            PackBundle40.commitBin.match_3 (fun _ _ => Option PackBundle40) o6 o7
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
  unfold PackBundle40.commitBin.match_8 PackBundle40.commitBin._sparseCasesOn_3 at h
  cases o0 with | none => cases h | some s0 =>
  cases o1 with | none => cases h | some s1 =>
  cases o2 with | none => cases h | some s2 =>
  cases o3 with | none => cases h | some s3 =>
  cases o4 with | none => cases h | some s4 =>
  cases o5 with | none => cases h | some s5 =>
  dsimp only [PackBundle40.commitBin.match_6] at h
  by_cases h6 : Nat.ble R 6 = true
  · rw [if_pos h6] at h; cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl (Nat.le_of_ble_eq_true h6)⟩
  · rw [if_neg h6] at h
    by_cases h7 : Nat.beq R 7 = true
    · rw [if_pos h7] at h
      unfold PackBundle40.commitBin.match_1 at h
      cases o6 with | none => cases h | some s6 =>
      cases h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inr (.inl ⟨Nat.eq_of_beq_eq_true h7, rfl⟩)⟩
    · rw [if_neg h7] at h
      unfold PackBundle40.commitBin.match_3 PackBundle40.commitBin._sparseCasesOn_3 at h
      cases o6 with | none => cases h | some s6 =>
      cases o7 with | none => cases h | some s7 =>
      cases h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inr (.inr ⟨rfl, rfl⟩)⟩

private theorem commitBin_eq_raw :
    @PackBundle40.commitBin =
    (fun pb R beta96 step2Neg b =>
      have flush := Nat.beq pb.slotInChunk 63
      have sh := pb.shInChunk
      have pre := pb.chirpZ
      PackBundle40.commitBin.match_8 (fun _ _ _ _ _ _ => Option PackBundle40)
        (pb.st0.pushBin sh flush ⟨b.r0, b.i0⟩ pre) (pb.st1.pushBin sh flush ⟨b.r1, b.i1⟩ pre)
        (pb.st2.pushBin sh flush ⟨b.r2, b.i2⟩ pre) (pb.st3.pushBin sh flush ⟨b.r3, b.i3⟩ pre)
        (pb.st4.pushBin sh flush ⟨b.r4, b.i4⟩ pre) (pb.st5.pushBin sh flush ⟨b.r5, b.i5⟩ pre)
        (fun s0 s1 s2 s3 s4 s5 =>
          PackBundle40.commitBin.match_6 (fun _ => Option PackBundle40)
            (pb.advanceChirp beta96 step2Neg) fun kN slN shN zN wN =>
            if Nat.ble R 6 then
              some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                     st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                     st6 := pb.st6, st7 := pb.st7 }
            else if Nat.beq R 7 then
              PackBundle40.commitBin.match_1 (fun _ => Option PackBundle40)
                (pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre)
                (fun s6 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                  st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                                  st6 := s6, st7 := pb.st7 })
                (fun _ => none)
            else
              PackBundle40.commitBin.match_3 (fun _ _ => Option PackBundle40)
                (pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre) (pb.st7.pushBin sh flush ⟨b.r7, b.i7⟩ pre)
                (fun s6 s7 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                     st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                                     st6 := s6, st7 := s7 })
                (fun _ _ => none))
        (fun _ _ _ _ _ _ => none)) := rfl

private theorem commitBin_destruct_aux {R beta96 : Nat} {pb pb' : PackBundle40} {step2Neg : CN48} {b : BinAcc8}
    (hcom : (have flush := Nat.beq pb.slotInChunk 63
      have sh := pb.shInChunk
      have pre := pb.chirpZ
      PackBundle40.commitBin.match_8 (fun _ _ _ _ _ _ => Option PackBundle40)
        (pb.st0.pushBin sh flush ⟨b.r0, b.i0⟩ pre) (pb.st1.pushBin sh flush ⟨b.r1, b.i1⟩ pre)
        (pb.st2.pushBin sh flush ⟨b.r2, b.i2⟩ pre) (pb.st3.pushBin sh flush ⟨b.r3, b.i3⟩ pre)
        (pb.st4.pushBin sh flush ⟨b.r4, b.i4⟩ pre) (pb.st5.pushBin sh flush ⟨b.r5, b.i5⟩ pre)
        (fun s0 s1 s2 s3 s4 s5 =>
          PackBundle40.commitBin.match_6 (fun _ => Option PackBundle40)
            (pb.advanceChirp beta96 step2Neg) fun kN slN shN zN wN =>
            if Nat.ble R 6 then
              some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                     st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                     st6 := pb.st6, st7 := pb.st7 }
            else if Nat.beq R 7 then
              PackBundle40.commitBin.match_1 (fun _ => Option PackBundle40)
                (pb.st6.pushBin sh flush ⟨b.r6, b.i6⟩ pre)
                (fun s6 => some { kIdx := kN, slotInChunk := slN, shInChunk := shN, chirpZ := zN, chirpW := wN,
                                  st0 := s0, st1 := s1, st2 := s2, st3 := s3, st4 := s4, st5 := s5,
                                  st6 := s6, st7 := pb.st7 })
                (fun _ => none)
            else
              PackBundle40.commitBin.match_3 (fun _ _ => Option PackBundle40)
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

private theorem commitBin_destruct {R beta96 : Nat} {pb pb' : PackBundle40} {step2Neg : CN48} {b : BinAcc8}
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

theorem packBundle_commitBin_good40 {tcR halfDuR : ℝ} {R beta96 : Nat} {step2Neg : CN48}
    {bins bins' : Nat → Finset Nat} {pb pb' : PackBundle40} {b : BinAcc8}
    (hR : R ≤ 8) (hbeta : beta96 ≤ 2 ^ 99) (hkLt : pb.kIdx < 65536)
    (htc0 : 0 ≤ tcR) (htcLe : tcR ≤ 40000000001)
    (hstep : ‖cn48Val step2Neg - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R)
    (hpb : pb.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins)
    (hbinsSame : ∀ k < pb.kIdx, bins' k = bins k)
    (hnsLe : ∀ n ∈ bins' pb.kIdx, n ≤ 80000) (hcard : (bins' pb.kIdx).card ≤ 80000)
    (hb : b.Good tcR halfDuR (halfDuR + (pb.kIdx : ℝ) * (2 * halfDuR)) R (bins' pb.kIdx))
    (hcom : pb.commitBin R beta96 step2Neg b = some pb') :
    pb'.kIdx = pb.kIdx + 1 ∧ pb'.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins' := by
  have hpreErr : ‖cn48Val pb.chirpZ - expI (-((beta96 : ℝ) / Q96R) * (pb.kIdx : ℝ) ^ 2)‖ ≤ 1.25 / Q40R := by
    exact hpb.2.2.2.2.1.trans (by unfold Q48R Q48 Q40R; norm_num)
  have hadv := packBundle_advanceChirp_spec hbeta hkLt hstep hpb
  have hsh : pb.shInChunk = pb.slotInChunk * KRON40_SLOT := hpb.2.1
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
  · rw [hw', hk']; exact hwN
  · rw [hz', hk']; exact hzN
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

theorem packBundle_commitZero_good40 {tcR halfDuR : ℝ} {R beta96 : Nat} {step2Neg : CN48}
    {bins bins' : Nat → Finset Nat} {pb : PackBundle40}
    (hR : R ≤ 8) (hbeta : beta96 ≤ 2 ^ 99) (hkLt : pb.kIdx < 65536)
    (hstep : ‖cn48Val step2Neg - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R)
    (hpb : pb.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins)
    (hbinsSame : ∀ k < pb.kIdx, bins' k = bins k)
    (hbinEmpty : bins' pb.kIdx = ∅) :
    (pb.commitZero R beta96 step2Neg).kIdx = pb.kIdx + 1 ∧
    (pb.commitZero R beta96 step2Neg).Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins' := by
  have hadv := packBundle_advanceChirp_spec hbeta hkLt hstep hpb
  have hsh : pb.shInChunk = pb.slotInChunk * KRON40_SLOT := hpb.2.1
  have hpush : ∀ r < R, ((pb.getSt r).pushZeroBin pb.shInChunk (Nat.beq pb.slotInChunk 63)).Good
      tcR halfDuR ((beta96 : ℝ) / Q96R) r (pb.kIdx + 1)
        (if Nat.beq pb.slotInChunk 63 then 0 else pb.slotInChunk + 1) bins' := by
    intro r hr; rw [hsh]
    exact orderPackState_pushZeroBin_good (hpb.2.2.2.2.2 r hr) hbinsSame hbinEmpty
  rcases hadvEq : pb.advanceChirp beta96 step2Neg with ⟨kN, slN, shN, zN, wN⟩
  rw [hadvEq] at hadv
  obtain ⟨hkN, hslN, hmodN, hshN, hwN, hzN⟩ := hadv
  unfold PackBundle40.commitZero; rw [hadvEq]; dsimp only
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

theorem padZeroBundles_good40 {tcR halfDuR : ℝ} {R beta96 : Nat} {step2Neg : CN48}
    (hR : R ≤ 8) (hbeta : beta96 ≤ 2 ^ 99)
    (hstep : ‖cn48Val step2Neg - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R) :
    ∀ (rem : Nat) (bins : Nat → Finset Nat) (pb : PackBundle40),
      pb.kIdx + rem ≤ 65536 →
      (∀ k, pb.kIdx ≤ k → k < pb.kIdx + rem → bins k = ∅) →
      pb.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins →
      (padZeroBundles40 R beta96 step2Neg rem pb).kIdx = pb.kIdx + rem ∧
      (padZeroBundles40 R beta96 step2Neg rem pb).Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins
  | 0, _, pb, _, _, hpb => ⟨rfl, hpb⟩
  | rem + 1, bins, pb, hkLe, hempty, hpb => by
    unfold padZeroBundles40
    have ⟨hk1, hpb1⟩ := packBundle_commitZero_good40 hR hbeta (by omega) hstep hpb
      (fun _ _ => rfl) (hempty pb.kIdx le_rfl (by omega))
    have ⟨hk2, hpb2⟩ := padZeroBundles_good40 hR hbeta hstep rem bins (pb.commitZero R beta96 step2Neg)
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
    (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle40) :
    advanceBinPack40 du96 maxGap96 R beta96 step2Neg lg96 k uk96 nonempty cur pb =
      Nat.brecOn (motive := fun _ => Nat → Bool → BinAcc8 → PackBundle40 → Option (Nat × Nat × Bool × BinAcc8 × PackBundle40))
        k (advanceBinPack40._f du96 maxGap96 R beta96 step2Neg lg96) uk96 nonempty cur pb := by
  set_option smartUnfolding false in rfl

section RawDestruct
set_option cleanup.letToHave false

set_option linter.auxLemma false
private def advSucc_raw (du96 maxGap96 : Nat) (lg96 kRem uk96 : Nat)
    (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle40)
    (o : Option PackBundle40) (pbZ : PackBundle40)
    (g : Nat → Bool → BinAcc8 → PackBundle40 → Option (Nat × Nat × Bool × BinAcc8 × PackBundle40)) :
    Option (Nat × Nat × Bool × BinAcc8 × PackBundle40) :=
  if lg96.ble (uk96.add maxGap96) = true then
    if uk96.ble (lg96.add maxGap96) = true then some (kRem.add 1, uk96, nonempty, cur, pb)
    else none
  else if nonempty = true then
    advanceBinPack40.match_1
      (fun _ => Option (Nat × Nat × Bool × BinAcc8 × PackBundle40))
      o (fun _ => none) fun pb1 =>
      g (uk96.add du96) false BinAcc8.zero pb1
  else
    let pb1 := pbZ
    g (uk96.add du96) false BinAcc8.zero pb1

private theorem advanceBinPack_f_succ_eq_p
    (du96 maxGap96 R beta96 : Nat) (step2Neg : CN48) (lg96 kRem uk96 : Nat)
    (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle40)
    (p : Nat.below (motive := fun _ => Nat → Bool → BinAcc8 → PackBundle40 → Option (Nat × Nat × Bool × BinAcc8 × PackBundle40)) (kRem + 1)) :
    advanceBinPack40._f du96 maxGap96 R beta96 step2Neg lg96 (kRem + 1) p uk96 nonempty cur pb =
    advSucc_raw du96 maxGap96 lg96 kRem uk96 nonempty cur pb
      (pb.commitBin R beta96 step2Neg cur) (pb.commitZero R beta96 step2Neg) p.1 := by
  have hab : p.1 = p.1 := rfl
  conv at hab => lhs; delta PProd.fst
  have h2 := congrArg (advSucc_raw du96 maxGap96 lg96 kRem uk96 nonempty cur pb
    (pb.commitBin R beta96 step2Neg cur) (pb.commitZero R beta96 step2Neg)) hab
  exact Eq.trans rfl h2

private theorem advSucc_raw_destruct {du96 maxGap96 lg96 kRem uk96 : Nat}
    {nonempty : Bool} {cur : BinAcc8} {pb : PackBundle40}
    {o : Option PackBundle40} {pbZ : PackBundle40}
    {g : Nat → Bool → BinAcc8 → PackBundle40 → Option (Nat × Nat × Bool × BinAcc8 × PackBundle40)}
    {res : Nat × Nat × Bool × BinAcc8 × PackBundle40}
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
    {lg96 kRem uk96 : Nat} {nonempty : Bool} {cur : BinAcc8} {pb : PackBundle40}
    {res : Nat × Nat × Bool × BinAcc8 × PackBundle40}
    (h : advanceBinPack40 du96 maxGap96 R beta96 step2Neg lg96 (kRem + 1) uk96 nonempty cur pb = some res) :
    (lg96 ≤ uk96 + maxGap96 ∧ uk96 ≤ lg96 + maxGap96 ∧ res = (kRem + 1, uk96, nonempty, cur, pb)) ∨
    (nonempty = true ∧ ∃ pb1, pb.commitBin R beta96 step2Neg cur = some pb1 ∧
      advanceBinPack40 du96 maxGap96 R beta96 step2Neg lg96 kRem (Nat.add uk96 du96) false BinAcc8.zero pb1 = some res) ∨
    (nonempty = false ∧
      advanceBinPack40 du96 maxGap96 R beta96 step2Neg lg96 kRem (Nat.add uk96 du96) false BinAcc8.zero
        (pb.commitZero R beta96 step2Neg) = some res) :=
  brecOn_succ_elim
    (motive := fun _ => Nat → Bool → BinAcc8 → PackBundle40 → Option (Nat × Nat × Bool × BinAcc8 × PackBundle40))
    (advanceBinPack40._f du96 maxGap96 R beta96 step2Neg lg96) kRem fun p hp hbrec => by
    have h1 := (advanceBinPack_eq_brec du96 maxGap96 R beta96 step2Neg lg96 (kRem + 1) uk96 nonempty cur pb).trans
      (congrFun (congrFun (congrFun (congrFun hbrec uk96) nonempty) cur) pb)
    have h2 := advanceBinPack_f_succ_eq_p du96 maxGap96 R beta96 step2Neg lg96 kRem uk96 nonempty cur pb p
    have hrecEq : p.1 = advanceBinPack40 du96 maxGap96 R beta96 step2Neg lg96 kRem :=
      hp.trans (funext fun u => funext fun ne => funext fun c => funext fun pb0 =>
        (advanceBinPack_eq_brec du96 maxGap96 R beta96 step2Neg lg96 kRem u ne c pb0).symm)
    have h3 := congrArg (advSucc_raw du96 maxGap96 lg96 kRem uk96 nonempty cur pb
      (pb.commitBin R beta96 step2Neg cur) (pb.commitZero R beta96 step2Neg)) hrecEq
    exact advSucc_raw_destruct ((h1.trans (h2.trans h3)) ▸ h)

end RawDestruct

private theorem advanceBinPack_zero_eq (du96 maxGap96 R beta96 : Nat) (step2Neg : CN48) (lg96 uk96 : Nat)
    (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle40) :
    advanceBinPack40 du96 maxGap96 R beta96 step2Neg lg96 0 uk96 nonempty cur pb =
    (if (lg96.ble (uk96.add maxGap96) && uk96.ble (lg96.add maxGap96)) = true then
      some (0, uk96, nonempty, cur, pb)
    else none) := rfl

private theorem advanceBinPack_zero_destruct {du96 maxGap96 R beta96 : Nat} {step2Neg : CN48}
    {lg96 uk96 : Nat} {nonempty : Bool} {cur : BinAcc8} {pb : PackBundle40}
    {res : Nat × Nat × Bool × BinAcc8 × PackBundle40}
    (h : advanceBinPack40 du96 maxGap96 R beta96 step2Neg lg96 0 uk96 nonempty cur pb = some res) :
    lg96 ≤ uk96 + maxGap96 ∧ uk96 ≤ lg96 + maxGap96 ∧ res = (0, uk96, nonempty, cur, pb) := by
  rw [advanceBinPack_zero_eq] at h
  by_cases hc : (lg96.ble (uk96.add maxGap96) && uk96.ble (lg96.add maxGap96)) = true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at h
    simp only [Bool.and_eq_true] at hc
    exact ⟨Nat.le_of_ble_eq_true hc.1, Nat.le_of_ble_eq_true hc.2, h.symm⟩
  · simp only [hc] at h; cases h

theorem advanceBinPack_spec40 {tcR halfDuR : ℝ} {du96 maxGap96 R beta96 K : Nat}
    {step2Neg : CN48}
    (hR : R ≤ 8) (hK : K ≤ 65536) (hbeta : beta96 ≤ 2 ^ 99)
    (htc0 : 0 ≤ tcR) (htcLe : tcR ≤ 40000000001)
    (hstep : ‖cn48Val step2Neg - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R)
    (hduEq : du96 = 2 * (du96 / 2))
    (hduR : (du96 : ℝ) / Q96R = 2 * halfDuR) :
    ∀ (lg96 kRem uk96 : Nat) (nonempty : Bool) (cur : BinAcc8) (pb : PackBundle40)
      (bins : Nat → Finset Nat) (curNs : Finset Nat)
      (kRem' uk96' : Nat) (nonempty' : Bool) (cur' : BinAcc8) (pb' : PackBundle40),
      pb.kIdx + kRem + 1 = K →
      uk96 = du96 / 2 + pb.kIdx * du96 →
      (nonempty = false → curNs = ∅) →
      (∀ m ∈ curNs, m ≤ 80000) → curNs.card ≤ 80000 →
      cur.Good tcR halfDuR (halfDuR + (pb.kIdx : ℝ) * (2 * halfDuR)) R curNs →
      pb.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins →
      advanceBinPack40 du96 maxGap96 R beta96 step2Neg lg96 kRem uk96 nonempty cur pb =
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
      have ⟨hk1, hpb1⟩ := packBundle_commitBin_good40 (bins' := bins1) hR hbeta (by omega) htc0 htcLe hstep hpb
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
      have ⟨hk1, hpb1⟩ := packBundle_commitZero_good40 (bins' := bins1) hR hbeta (by omega) hstep hpb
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


#print axioms advanceBinPack_spec40

end Psi094.Q40
