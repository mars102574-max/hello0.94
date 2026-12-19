import Opt.MidRange1e8.SieveSound
import Psi094.Billion.Fast

/-! Equivalence to the original sieve, including bits above the segment. -/
namespace Psi094.Billion

open Buthe ArithmeticFunction
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.Stage3MidRangeKernel
open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.MidRange1e8.SieveSoundBase

open Buthe.Opt.MidRange1e8.SieveSound
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

-- Private arithmetic lemma from Opt.MidRange1e8.SieveSoundBase.
private theorem geoMask_spec {d : ℕ} (hd : 0 < d) :
    ∀ cnt : ℕ,
      let g := ((2 ^ (cnt * d) - 1) / (2 ^ d - 1))
      g * (2 ^ d - 1) = 2 ^ (cnt * d) - 1 ∧
      ∀ j : ℕ, g.testBit j = decide (j < cnt * d ∧ j % d = 0)
  | 0 => by
    simp only [Nat.zero_mul, pow_zero, Nat.sub_self, Nat.zero_div, Nat.zero_mul, Nat.zero_testBit,
      Nat.not_lt_zero, false_and, decide_false, and_self, implies_true]
  | cnt + 1 => by
    obtain ⟨hmul, hbit⟩ := geoMask_spec hd cnt
    set g := (2 ^ (cnt * d) - 1) / (2 ^ d - 1)
    have h2dPos : 0 < 2 ^ d - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hd.ne')
    have h1le : 1 ≤ 2 ^ (cnt * d) := Nat.one_le_two_pow
    have h1leD : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have halg : 2 ^ ((cnt + 1) * d) - 1 = (g * 2 ^ d + 1) * (2 ^ d - 1) := by
      have hpow : 2 ^ ((cnt + 1) * d) = 2 ^ (cnt * d) * 2 ^ d := by
        rw [Nat.add_mul, Nat.one_mul, pow_add]
      have hmul' : g * (2 ^ d - 1) + 1 = 2 ^ (cnt * d) := by omega
      have hsub : (g * 2 ^ d + 1) * (2 ^ d - 1) = g * (2 ^ d - 1) * 2 ^ d + (2 ^ d - 1) := by ring
      rw [hsub, hpow]
      have hmul2 : g * (2 ^ d - 1) * 2 ^ d + 2 ^ d = 2 ^ (cnt * d) * 2 ^ d := by
        calc g * (2 ^ d - 1) * 2 ^ d + 2 ^ d = (g * (2 ^ d - 1) + 1) * 2 ^ d := by ring
          _ = 2 ^ (cnt * d) * 2 ^ d := by rw [hmul']
      omega
    have hdiv : (2 ^ ((cnt + 1) * d) - 1) / (2 ^ d - 1) = g * 2 ^ d + 1 := by
      rw [halg, Nat.mul_div_cancel _ h2dPos]
    refine ⟨by rw [hdiv, ← halg], fun j => ?_⟩
    rw [hdiv, Nat.add_comm, Nat.mul_comm, testBit_add_mul_pow2 (Nat.one_lt_two_pow hd.ne')]
    by_cases hjd : j < d
    · simp only [hjd, ite_true]
      by_cases hj0 : j = 0
      · subst hj0; simp [Nat.mul_pos (Nat.succ_pos _) hd]
      · have htb : (1 : ℕ).testBit j = false :=
          Bool.eq_false_iff.mpr (Nat.testBit_one_eq_true_iff_self_eq_zero.not.mpr hj0)
        have hmod : j % d ≠ 0 := by rw [Nat.mod_eq_of_lt hjd]; exact hj0
        simp [htb, hmod]
    · simp only [hjd, ite_false, hbit]; congr 1
      have hge : d ≤ j := by omega
      have hmodEq : (j - d) % d = j % d := by
        conv_rhs => rw [← Nat.sub_add_cancel hge]
        rw [Nat.add_mod_right]
      have hltEq : j - d < cnt * d ↔ j < (cnt + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
      simp only [hmodEq, hltEq]

private theorem progression_bit (u d i : ℕ) (hd : 0 < d) :
    (progression (Nat.add (Nat.div u d) 1) d).testBit i =
      decide (i ≤ u ∧ i % d = 0) := by
  unfold progression
  rw [nat_div_eq, nat_sub_eq, nat_sub_eq, nat_shiftLeft_mul, nat_shiftLeft_mul,
      one_mul, one_mul, nat_mul_eq, nat_add_eq, nat_div_eq, (geoMask_spec hd _).2]
  congr 1
  refine propext (and_congr_left fun him => ?_)
  rw [← Nat.div_lt_iff_lt_mul hd, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd]
  have h := Nat.div_add_mod i d
  rw [him, Nat.add_zero, Nat.mul_comm] at h
  rw [h]

private theorem shifted_bit (m d j i : ℕ) (hd : 0 < d) (hj : j < m) :
    (Nat.shiftLeft (progression (Nat.add (Nat.div (Nat.sub (Nat.sub m 1) j) d) 1) d) j).testBit i =
    (decide (i < m) && (Nat.shiftLeft (pattern m d) j).testBit i) := by
  unfold pattern
  rw [nat_shiftLeft_eq, nat_shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    progression_bit _ _ _ hd, progression_bit _ _ _ hd, nat_sub_eq, nat_sub_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem shifted_ite (m d j i : ℕ) (hd : 0 < d) :
    (if Nat.ble m j then 0 else
      Nat.shiftLeft (progression (Nat.add (Nat.div (Nat.sub (Nat.sub m 1) j) d) 1) d) j).testBit i =
    (decide (i < m) && (if Nat.ble m j then 0 else Nat.shiftLeft (pattern m d) j).testBit i) := by
  split
  · simp only [Nat.zero_testBit, Bool.and_false]
  · rename_i hn
    exact shifted_bit _ _ _ _ hd (Nat.lt_of_not_le fun he => hn (Nat.ble_eq.mpr he))

private theorem positioned_bit (s m d i : ℕ) :
    (oddMultMaskSeg s m d).testBit i =
      (decide (i < m) && (positioned s m d).testBit i) := by
  unfold oddMultMaskSeg positioned
  by_cases h : (Nat.blt d 3 || Nat.beq (Nat.land d 1) 0 || Nat.beq m 0) = true
  · simp only [h, ite_true, Nat.zero_testBit, Bool.and_false]
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact h rfl)
  simp only [h]
  exact shifted_ite m d _ i hd

private theorem merge_bit (s m i : ℕ) :
    ∀ (ds : List ℕ) (a b : ℕ), a.testBit i = (decide (i < m) && b.testBit i) →
      (buildSegCompMask s m ds a).testBit i = (mergeMasks s m ds b).testBit i
  | [], a, b, h => by
    rw [buildSegCompMask, mergeMasks, nat_land_eq_and, nat_sub_eq, nat_shiftLeft_mul,
        one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, h]
  | d :: ds, a, b, h => by
    rw [buildSegCompMask, mergeMasks]
    apply merge_bit s m i ds
    rw [nat_lor_eq_or, nat_lor_eq_or, Nat.testBit_or, Nat.testBit_or, h, positioned_bit]
    cases decide (i < m) <;> simp

theorem mergeMasks_eq (s m : ℕ) (ds : List ℕ) :
    mergeMasks s m ds 0 = buildSegCompMask s m ds 0 :=
  (Nat.eq_of_testBit_eq fun i => merge_bit s m i ds 0 0 (by simp)).symm

theorem runOneFast_eq (ds : List ℕ) (i : ℕ) (st : WalkState) :
    runOneFast ds i st = runOneSegment1e8 ds i st := by
  rcases st with ⟨a,b,c,d,e,f⟩
  cases f <;> simp only [runOneFast, runOneSegment1e8, mergeMasks_eq]

theorem runFast_eq (ds : List ℕ) (n i : ℕ) (st : WalkState) :
    runFast ds n i st = runSegments1e8 ds n i st := by
  induction n generalizing i st with
  | zero => rfl
  | succ n ih => rw [runFast, runSegments1e8, ih, runOneFast_eq]

theorem checkFast_eq (ds : List ℕ) (s n : ℕ) (a b c d : ℕ) (ps : List PPEntry) (e f g h : ℕ) :
    checkFast ds s n a b c d ps e f g h = checkSieveChunk1e8 ds s n a b c d ps e f g h := by
  unfold checkFast checkSieveChunk1e8
  rw [runFast_eq]

theorem checkFast_sound
    {oddPrimes : List ℕ} {startSeg numSegs : ℕ}
    {psiLoIn psiHiIn lgLoIn lgHiIn psiLoOut psiHiOut lgLoOut lgHiOut : ℕ}
    {ppIn : List PPEntry}
    (hNumPos : 1 ≤ numSegs)
    (hStIn : ChunkStateGood (max INIT_LIM_1E8 (startSeg * SEG_W_1E8)) psiLoIn psiHiIn lgLoIn lgHiIn)
    (hOps : OddPrimesGood ((startSeg + numSegs) * SEG_W_1E8) oddPrimes)
    (hPP : PPValidRange (max INIT_LIM_1E8 (startSeg * SEG_W_1E8)) ((startSeg + numSegs) * SEG_W_1E8) ppIn)
    (hok : checkFast oddPrimes startSeg numSegs psiLoIn psiHiIn lgLoIn lgHiIn ppIn
             psiLoOut psiHiOut lgLoOut lgHiOut = true) :
    ChunkStateGood ((startSeg + numSegs) * SEG_W_1E8) psiLoOut psiHiOut lgLoOut lgHiOut ∧
    Buthe.PsiBoundOn (max CHECK_FROM_1E8 (startSeg * SEG_W_1E8))
                     (max CHECK_FROM_1E8 ((startSeg + numSegs) * SEG_W_1E8)) := by
  rw [checkFast_eq] at hok
  exact checkSieveChunk1e8_sound hNumPos hStIn hOps hPP hok

#print axioms checkFast_sound
end Psi094.Billion
