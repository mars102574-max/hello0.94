import Opt.Stage3BandlimitedKernel

namespace Buthe.Opt.Stage3GVPointwiseKernel

open Buthe.StageTwo.Opt.OSKernel
open Buthe.StageTwo Buthe.StageTwo.WindowCertificate
open Buthe.Opt.Stage3EndToEndKernel
open Buthe.Opt.Stage3EndToEndKernel.VerifiedBatch
open Buthe.Opt.Stage3BandlimitedKernel

set_option maxRecDepth 262144
set_option maxHeartbeats 0

def EXP_BASE_HALF_663_32 : Nat := 995536026

@[inline] def expHalfSqQ30 (uQ30 : Nat) : Nat :=
  let u2 := Nat.add (Nat.shiftRight (Nat.mul uQ30 uQ30) 30) 1
  let u3 := Nat.add (Nat.shiftRight (Nat.mul u2 uQ30) 30) 1
  let u4 := Nat.add (Nat.shiftRight (Nat.mul u3 uQ30) 30) 1
  let u5 := Nat.add (Nat.shiftRight (Nat.mul u4 uQ30) 30) 1
  let t2 := Nat.add (Nat.shiftRight u2 1) 1
  let t3 := Nat.add (Nat.div u3 6) 1
  let t4 := Nat.add (Nat.div u4 24) 1
  let t5 := Nat.add (Nat.div u5 100) 1
  let eu := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add Q30N uQ30) t2) t3) t4) t5
  Nat.add (Nat.shiftRight (Nat.mul eu eu) 30) 1

@[inline] def localStaticFloorQ (H uQ30 : Nat) : Nat :=
  let exp2uQ30 := expHalfSqQ30 uQ30
  let num := Nat.mul (Nat.mul EXP_BASE_HALF_663_32 exp2uQ30) (Nat.add (Nat.mul 31416 H) 50000)
  let den := Nat.mul 10000 (Nat.mul H H)
  Nat.add (Nat.div num den) 1

@[inline] def cellRightUQ30 (d j : Nat) : Nat :=
  Nat.shiftLeft (Nat.mul (Nat.add (Nat.mul 2 j) 3) 149) (Nat.sub 21 d)

@[inline] def fitsDotVal (v : Z) : Bool :=
  Nat.blt (Nat.shiftRight (natDiff v.1 v.2) 29) B_ROT

@[inline] def dotToBiasedQ30 (v : Z) : Nat :=
  if Nat.ble v.2 v.1 then
    Nat.add B_ROT (Nat.shiftRight (Nat.sub v.1 v.2) 29)
  else
    Nat.sub B_ROT (Nat.shiftRight (Nat.sub v.2 v.1) 29)

def pairsToBiasedGrid : List Pair → Option (List Z)
  | [] => some []
  | (vM, vm) :: rest =>
    if fitsDotVal vM && fitsDotVal vm then
      match pairsToBiasedGrid rest with
      | some gs => some ((dotToBiasedQ30 vM, dotToBiasedQ30 vm) :: gs)
      | none => none
    else none

def BERN7_DEN : Nat := 529200

@[inline] def checkBern7Row (stPadScaled rhsCapScaled posSum negSum : Nat) : Bool :=
  Nat.ble (Nat.add posSum stPadScaled) (Nat.add negSum rhsCapScaled)

@[inline] def checkBernstein7Channel (stQ padQ capQ : Nat)
    (v0 v1 v2 v3 v4 v5 v6 v7 : Nat) : Bool :=
  let stPad := Nat.add stQ padQ
  let rhsCap := Nat.add B_ROT capQ
  let stPadS := Nat.mul BERN7_DEN stPad
  let rhsCapS := Nat.mul BERN7_DEN rhsCap
  let r0 := Nat.ble (Nat.add v3 stPad) rhsCap
  let r7 := Nat.ble (Nat.add v4 stPad) rhsCap
  if !(r0 && r7) then false
  else
    let p1 := Nat.add (Nat.add (Nat.mul 7560 v1) (Nat.mul 510300 v3))
                      (Nat.add (Nat.mul 75600 v4) (Nat.mul 5040 v6))
    let n1 := Nat.add (Nat.add (Nat.mul 720 v0) (Nat.mul 45360 v2))
                      (Nat.add (Nat.mul 22680 v5) (Nat.mul 540 v7))
    let p2 := Nat.add (Nat.add (Nat.mul 13230 v1) (Nat.mul 457100 v3))
                      (Nat.add (Nat.mul 170100 v4) (Nat.mul 10220 v6))
    let n2 := Nat.add (Nat.add (Nat.mul 1300 v0) (Nat.mul 71820 v2))
                      (Nat.add (Nat.mul 47250 v5) (Nat.mul 1080 v7))
    let p3 := Nat.add (Nat.add (Nat.mul 15519 v1) (Nat.mul 374745 v3))
                      (Nat.add (Nat.mul 274260 v4) (Nat.mul 14196 v6))
    let n3 := Nat.add (Nat.add (Nat.mul 1572 v0) (Nat.mul 78372 v2))
                      (Nat.add (Nat.mul 68103 v5) (Nat.mul 1473 v7))
    let p4 := Nat.add (Nat.add (Nat.mul 14196 v1) (Nat.mul 274260 v3))
                      (Nat.add (Nat.mul 374745 v4) (Nat.mul 15519 v6))
    let n4 := Nat.add (Nat.add (Nat.mul 1473 v0) (Nat.mul 68103 v2))
                      (Nat.add (Nat.mul 78372 v5) (Nat.mul 1572 v7))
    let p5 := Nat.add (Nat.add (Nat.mul 10220 v1) (Nat.mul 170100 v3))
                      (Nat.add (Nat.mul 457100 v4) (Nat.mul 13230 v6))
    let n5 := Nat.add (Nat.add (Nat.mul 1080 v0) (Nat.mul 47250 v2))
                      (Nat.add (Nat.mul 71820 v5) (Nat.mul 1300 v7))
    let p6 := Nat.add (Nat.add (Nat.mul 5040 v1) (Nat.mul 75600 v3))
                      (Nat.add (Nat.mul 510300 v4) (Nat.mul 7560 v6))
    let n6 := Nat.add (Nat.add (Nat.mul 540 v0) (Nat.mul 22680 v2))
                      (Nat.add (Nat.mul 45360 v5) (Nat.mul 720 v7))
    checkBern7Row stPadS rhsCapS p1 n1 &&
    checkBern7Row stPadS rhsCapS p2 n2 &&
    checkBern7Row stPadS rhsCapS p3 n3 &&
    checkBern7Row stPadS rhsCapS p4 n4 &&
    checkBern7Row stPadS rhsCapS p5 n5 &&
    checkBern7Row stPadS rhsCapS p6 n6

@[inline] def checkBernstein7Leaf (stQ padQ capQ : Nat)
    (s0 s1 s2 s3 s4 s5 s6 s7 : Z) : Bool :=
  checkBernstein7Channel stQ padQ capQ s0.1 s1.1 s2.1 s3.1 s4.1 s5.1 s6.1 s7.1 &&
  checkBernstein7Channel stQ padQ capQ s0.2 s1.2 s2.2 s3.2 s4.2 s5.2 s6.2 s7.2

@[inline] def checkLinearCell (stQ linPadQ capQ : Nat) (s3 s4 : Z) : Bool :=
  let maxM := if Nat.ble s3.1 s4.1 then s4.1 else s3.1
  let maxm := if Nat.ble s3.2 s4.2 then s4.2 else s3.2
  let stPad := Nat.add stQ linPadQ
  let rhs := Nat.add B_ROT capQ
  Nat.ble (Nat.add maxM stPad) rhs && Nat.ble (Nat.add maxm stPad) rhs

@[inline] def checkPointwiseScreenedCell (H d j linPadQ bern7PadQ capQ : Nat)
    (s0 s1 s2 s3 s4 s5 s6 s7 : Z) : Bool :=
  let stQ := localStaticFloorQ H (cellRightUQ30 d j)
  if checkLinearCell stQ linPadQ capQ s3 s4 then true
  else checkBernstein7Leaf stQ bern7PadQ capQ s0 s1 s2 s3 s4 s5 s6 s7

def checkPointwiseScreenedLeavesAux (H d linPadQ bern7PadQ capQ : Nat) : Nat → List Z → Bool
  | j, s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: rest =>
    checkPointwiseScreenedCell H d j linPadQ bern7PadQ capQ s0 s1 s2 s3 s4 s5 s6 s7 &&
    checkPointwiseScreenedLeavesAux H d linPadQ bern7PadQ capQ (Nat.add j 1)
      (s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: rest)
  | _, _ => true

def checkPointwiseScreenedLeaves (H d linPadQ bern7PadQ capQ : Nat) (grid : List Z) : Bool :=
  if Nat.beq grid.length (Nat.shiftLeft 1 d) then
    checkPointwiseScreenedLeavesAux H d linPadQ bern7PadQ capQ 3 grid
  else false

def scalarGridAux (cM cm : List Z) : Nat → List (List Z) → List Z → List Pair → List Pair
  | 0, _, rots, acc => (dotReAux rots cM 0 0, dotReAux rots cm 0 0) :: acc
  | _ + 1, [], rots, acc => (dotReAux rots cM 0 0, dotReAux rots cm 0 0) :: acc
  | n + 1, st :: rest, rots, acc =>
    let accR := scalarGridAux cM cm n rest (mulRotorsR rots st) acc
    scalarGridAux cM cm n rest (mulRotorsL rots st) accR

def extractPackedGridAux (v : Pair) : Nat → Nat → Nat → List Pair → List Pair
  | 0, j, _, acc => atLane v j :: acc
  | n + 1, j, b, acc =>
    let accR := extractPackedGridAux v n (Nat.add j b) (Nat.add b b) acc
    extractPackedGridAux v n j (Nat.add b b) accR

theorem extractPackedGrid_eq_scalarGrid {cM cm zs : List Z} {ss : List (List Z)} {v : Pair}
    {i n l : Nat} (acc : List Pair)
    (hp : validCoeffs cM = true) (hm : validCoeffs cm = true)
    (hz : AllGood n zs) (hi : i < n) (hv : collect cM cm l n ss zs = some v) :
    extractPackedGridAux v l i n acc = scalarGridAux cM cm l ss (row i zs) acc := by
  induction l generalizing n i zs ss acc with
  | zero =>
    simp only [collect, Option.some.injEq] at hv
    subst v
    simp only [extractPackedGridAux, scalarGridAux, atLane, dot_ok hz hp hi, dot_ok hz hm hi]
  | succ l ih =>
    cases ss with
    | nil => simp [collect] at hv
    | cons s ss =>
      unfold collect at hv
      split at hv
      · contradiction
      · rename_i ys he
        have hs := expand_ok hz he
        simp only [extractPackedGridAux, scalarGridAux, Nat.add_eq]
        have hr := ih acc hs.1 (show i + n < n + n by omega) hv
        rw [(hs.2 i hi).2] at hr
        rw [hr]
        have hl := ih (scalarGridAux cM cm l ss (mulRotorsR (row i zs) s) acc)
          hs.1 (show i < n + n by omega) hv
        rw [(hs.2 i hi).1] at hl
        exact hl

def checkPointwiseGVScalar (H : Nat) (cM cm : List Z) (ss : List (List Z))
    (l linPadQ bern7PadQ capQ : Nat) (zs : List Z) : Bool :=
  match pairsToBiasedGrid (scalarGridAux cM cm l ss zs []) with
  | some grid => checkPointwiseScreenedLeaves H l linPadQ bern7PadQ capQ grid
  | none => false

def verifyPointwiseGVBatch (H : Nat) (cM cm : List Z) (ss : List (List Z))
    (l linPadQ bern7PadQ capQ : Nat) (zs : List Z) : Bool :=
  if validCoeffs cM && validCoeffs cm && zs.all fits then
    match collect cM cm l 1 ss zs with
    | some v =>
      match pairsToBiasedGrid (extractPackedGridAux v l 0 1 []) with
      | some grid => checkPointwiseScreenedLeaves H l linPadQ bern7PadQ capQ grid
      | none => false
    | none => false
  else false

theorem verifyPointwiseGVBatch_sound {H l linPadQ bern7PadQ capQ : Nat}
    {cM cm zs : List Z} {ss : List (List Z)}
    (h : verifyPointwiseGVBatch H cM cm ss l linPadQ bern7PadQ capQ zs = true) :
    checkPointwiseGVScalar H cM cm ss l linPadQ bern7PadQ capQ zs = true := by
  unfold verifyPointwiseGVBatch at h
  split at h
  case isFalse => contradiction
  rename_i hg
  simp only [Bool.and_eq_true] at hg
  have hs := init_ok hg.2
  split at h
  · rename_i v hv
    have heq := extractPackedGrid_eq_scalarGrid [] hg.1.1 hg.1.2 hs.1 (by decide : 0 < 1) hv
    rw [hs.2] at heq
    unfold checkPointwiseGVScalar
    rw [← heq]
    exact h
  · contradiction

def initRotorsPT1e19 (bs : List Bracket) : List Z :=
  let mid96 := Nat.shiftLeft 5453 89
  bs.map fun b => cn48ToB30 (cosSinPos48 (Nat.shiftRight (Nat.mul (gamma96 b) mid96) 96))

def buildStepLevelPT1e19 (bs : List Bracket) (j : Nat) : List Z :=
  let dw96 := Nat.shiftLeft 149 (Nat.sub 88 j)
  bs.map fun b => cn48ToB30 (cosSinPos48 (Nat.shiftRight (Nat.mul (gamma96 b) dw96) 96))

def buildStepsPT1e19 (bs : List Bracket) : List (List Z) :=
  (List.range 10).map (buildStepLevelPT1e19 bs)

def PT_H_315E8       : Nat := 31500000000
def PT_CAP_Q30       : Nat := 991922697
def PT_LIN_PAD_Q30   : Nat := 250800000
def PT_BERN7_PAD_Q30 : Nat := 14776000

def checkPointwiseGV1e19Scalar : Bool :=
  checkPointwiseGVScalar PT_H_315E8 cGVM300 cGVm300 (buildStepsPT1e19 active300)
    10 PT_LIN_PAD_Q30 PT_BERN7_PAD_Q30 PT_CAP_Q30 (initRotorsPT1e19 active300)

def checkPointwiseGV1e19Batch : Bool :=
  verifyPointwiseGVBatch PT_H_315E8 cGVM300 cGVm300 (buildStepsPT1e19 active300)
    10 PT_LIN_PAD_Q30 PT_BERN7_PAD_Q30 PT_CAP_Q30 (initRotorsPT1e19 active300)

private theorem gvPointwise300_batch_ok : checkPointwiseGV1e19Batch = true := by decide +kernel

theorem gvPointwise300_1e19_ok : checkPointwiseGV1e19Scalar = true :=
  verifyPointwiseGVBatch_sound gvPointwise300_batch_ok

#print axioms verifyPointwiseGVBatch_sound
#print axioms gvPointwise300_1e19_ok

end Buthe.Opt.Stage3GVPointwiseKernel
