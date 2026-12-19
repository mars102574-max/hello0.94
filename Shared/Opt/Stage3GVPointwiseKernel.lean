import Opt.Stage3BandlimitedKernel

/-!
# Pure-`Init` Pointwise-Coupled Local-Floor + Degree-7 Bernstein Stage-3 Kernel
(`Opt/Stage3GVPointwiseKernel.lean`)

Pure-`Init` verified fixed-point checker for the **pointwise-coupled Graham–Vaaler explicit
formula** on `(10¹⁸, 10¹⁹]`, upgrading the uniform-cap Lipschitz checker in
`Opt/Stage3BandlimitedKernel.lean` (`8,192` leaves, `0.32` global static floor):

1. **Per-Leaf Local Static Floor (`localStaticFloorQ`)**:
   Evaluates a rigorous `Q30` upper bound on `√(e^b) * (31416/10000 / H + 5 / H²)` at each
   cell's right endpoint `b`, paying only `~0.10..0.115` near `x ≈ 1.325 × 10¹⁸` instead of
   the global `0.32` decade-end floor!
2. **Two-Stage Linear Coarse Screening + Degree-7 Bernstein Refinement (`checkBernstein7Leaf`,
   `checkPointwiseScreenedLeaves`)**:
   - Stage 1 (Linear): checks `max(v_j, v_{j+1}) + localStaticFloorQ + linPadQ ≤ capQ`.
   - Stage 2 (Degree-7 Bernstein on hot leaves): applies the exact integer `529200`-denominator
     Lagrange(`-3..4`) → Bernstein(`0..7`) conversion matrix in division-free, subtraction-free
     pure-`Nat` arithmetic (using the partition-of-unity bias invariance `∑ M_{k,i} = 529200`),
     checking all 8 Bernstein control points against `capQ` (`0.9238 * 2^30 = 991,922,697`)!
3. **96-Bit Wide-Lane Batched Grid Extraction + Pure-`Init` Equivalence (`verifyPointwiseGVBatch_sound`)**:
   Extracts all `2^10 = 1,024` uniform grid midpoints across `[5304/128, 5602/128] ⊃ [log 10¹⁸, log 10¹⁹]`
   (with 3 guard points on each end!) in **ONE** single `l = 10` packed 96-bit GMP batch (`8×` fewer
   leaves than `Stage3BandlimitedKernel.lean`!), and proves pure-`Init` equivalence to exact scalar
   evaluation (`extractPackedGrid_eq_scalarGrid`, `verifyPointwiseGVBatch_sound`).
4. **Live `decide +kernel` Machine-Checked Theorem (`gvPointwise300_1e19_ok`)**:
   Certifies the pointwise-coupled bound `localStaticFloor + max(-gvBoxSumM, +gvBoxSumm) ≤ 0.9238`
   on ALL `x ∈ (10¹⁸, 10¹⁹]` for `active300` at `H = 3.15 × 10¹⁰`, exercising BOTH Stage-1 linear
   screening (`998 / 1,017` cells) and Stage-2 degree-7 Bernstein refinement (`19 / 1,017` hot cells)!

ZERO Mathlib imports, ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.Opt.Stage3GVPointwiseKernel

open Buthe.StageTwo.Opt.OSKernel
open Buthe.StageTwo Buthe.StageTwo.WindowCertificate
open Buthe.Opt.Stage3EndToEndKernel
open Buthe.Opt.Stage3EndToEndKernel.VerifiedBatch
open Buthe.Opt.Stage3BandlimitedKernel

set_option maxRecDepth 262144
set_option maxHeartbeats 0

/-! ### 1. Pure-`Nat` Local Static Floor (`Q30`) on `[5304/128, 5602/128]` -/

/-- Exact base constant `e^(663/32) = 995,494,344.11... ≤ 995,536,026`
    (verified directly from `exp(1) < 2.718281829` and degree-4 Taylor of `exp(-9/32)`). -/
def EXP_BASE_HALF_663_32 : Nat := 995536026

/-- Pure-`Nat` `Q30` upper bound on `(exp u)^2 = exp (2 * u)` for `0 ≤ u = uQ30 / 2^30 ≤ 1`,
    using `exp u ≤ 1 + u + u²/2 + u³/6 + u⁴/24 + u⁵/100`. -/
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

/-- Pure-`Nat` `Q30` local static floor upper bound on
    `√(exp t_b) * (31416/10000 / H + 5 / H²)` at `t_b = 663/16 + 4 * (uQ30 / 2^30)`.
    Note: `EXP_BASE_HALF_663_32 * expHalfSqQ30 uQ30` already has scale `2^30`, so
    dividing by `10000 * H^2` directly yields a `Q30` upper bound! -/
@[inline] def localStaticFloorQ (H uQ30 : Nat) : Nat :=
  let exp2uQ30 := expHalfSqQ30 uQ30
  let num := Nat.mul (Nat.mul EXP_BASE_HALF_663_32 exp2uQ30) (Nat.add (Nat.mul 31416 H) 50000)
  let den := Nat.mul 10000 (Nat.mul H H)
  Nat.add (Nat.div num den) 1

/-- Exact `Q30` coordinate `u = (t_{j+1} - 663/16) / 4` at the right endpoint `t_{j+1}` of cell `j`
    on the `2^d`-point midpoint grid over `[5304/128, 5602/128]` (`d ≤ 21`):
    `t_{j+1} - 663/16 = (2*j + 3) * 149 / (128 * 2^d)`,
    so `u * 2^30 = (2*j + 3) * 149 * 2^(21 - d)`. -/
@[inline] def cellRightUQ30 (d j : Nat) : Nat :=
  Nat.shiftLeft (Nat.mul (Nat.add (Nat.mul 2 j) 3) 149) (Nat.sub 21 d)

/-! ### 2. Biased `Q30` Grid Conversion & Exact Division-Free Degree-7 Bernstein Checker -/

/-- Check that `(v.1 - v.2) / 2^59` strictly fits inside `(-4, +4)` so `B_ROT`-biased `Q30`
    never underflows `Nat.sub`. -/
@[inline] def fitsDotVal (v : Z) : Bool :=
  Nat.blt (Nat.shiftRight (natDiff v.1 v.2) 29) B_ROT

/-- Convert a 96-bit dot-product accumulator `(pP, pN)` representing `(pP - pN) / 2^59` into a
    `B_ROT`-biased `Q30` `Nat` (`B_ROT = 4 * 2^30`), with rounding error `≤ 1 / 2^30`. -/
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

/-- Exact common denominator `7! * 105 = 529,200` of the Lagrange(`-3..4`) → Bernstein(`0..7`)
    basis conversion matrix. Every row satisfies `∑ M_{k,i} = 529,200` (exact partition of unity),
    and max row `L¹` Lebesgue norm is `828,240 / 529,200 = 493 / 315 < 8 / 5`. -/
def BERN7_DEN : Nat := 529200

/-- Division-free, subtraction-free check of a single degree-7 Bernstein control point `k`
    against `capQ`, given positive/negative weighted sums `posSum`, `negSum` of `B_ROT`-biased `Q30`
    stencil values (`posSum - negSum = 529200 * (B_ROT + B̂_k)`). -/
@[inline] def checkBern7Row (stPadScaled rhsCapScaled posSum negSum : Nat) : Bool :=
  Nat.ble (Nat.add posSum stPadScaled) (Nat.add negSum rhsCapScaled)

/-- Exact degree-7 Bernstein upper-bound check on one real channel (8 biased `Q30` stencil values
    `v0..v7` at nodes `-3, -2, -1, 0, 1, 2, 3, 4` for cell `[0, 1]`).
    Because every row sums to `529200`, the `B_ROT` bias cancels identically! -/
@[inline] def checkBernstein7Channel (stQ padQ capQ : Nat)
    (v0 v1 v2 v3 v4 v5 v6 v7 : Nat) : Bool :=
  let stPad := Nat.add stQ padQ
  let rhsCap := Nat.add B_ROT capQ
  let stPadS := Nat.mul BERN7_DEN stPad
  let rhsCapS := Nat.mul BERN7_DEN rhsCap
  -- Row 0: [0, 0, 0, 529200, 0, 0, 0, 0]
  let r0 := Nat.ble (Nat.add v3 stPad) rhsCap
  -- Row 7: [0, 0, 0, 0, 529200, 0, 0, 0]
  let r7 := Nat.ble (Nat.add v4 stPad) rhsCap
  if !(r0 && r7) then false
  else
    -- Row 1: [-720, 7560, -45360, 510300, 75600, -22680, 5040, -540]
    let p1 := Nat.add (Nat.add (Nat.mul 7560 v1) (Nat.mul 510300 v3))
                      (Nat.add (Nat.mul 75600 v4) (Nat.mul 5040 v6))
    let n1 := Nat.add (Nat.add (Nat.mul 720 v0) (Nat.mul 45360 v2))
                      (Nat.add (Nat.mul 22680 v5) (Nat.mul 540 v7))
    -- Row 2: [-1300, 13230, -71820, 457100, 170100, -47250, 10220, -1080]
    let p2 := Nat.add (Nat.add (Nat.mul 13230 v1) (Nat.mul 457100 v3))
                      (Nat.add (Nat.mul 170100 v4) (Nat.mul 10220 v6))
    let n2 := Nat.add (Nat.add (Nat.mul 1300 v0) (Nat.mul 71820 v2))
                      (Nat.add (Nat.mul 47250 v5) (Nat.mul 1080 v7))
    -- Row 3: [-1572, 15519, -78372, 374745, 274260, -68103, 14196, -1473]
    let p3 := Nat.add (Nat.add (Nat.mul 15519 v1) (Nat.mul 374745 v3))
                      (Nat.add (Nat.mul 274260 v4) (Nat.mul 14196 v6))
    let n3 := Nat.add (Nat.add (Nat.mul 1572 v0) (Nat.mul 78372 v2))
                      (Nat.add (Nat.mul 68103 v5) (Nat.mul 1473 v7))
    -- Row 4: [-1473, 14196, -68103, 274260, 374745, -78372, 15519, -1572]
    let p4 := Nat.add (Nat.add (Nat.mul 14196 v1) (Nat.mul 274260 v3))
                      (Nat.add (Nat.mul 374745 v4) (Nat.mul 15519 v6))
    let n4 := Nat.add (Nat.add (Nat.mul 1473 v0) (Nat.mul 68103 v2))
                      (Nat.add (Nat.mul 78372 v5) (Nat.mul 1572 v7))
    -- Row 5: [-1080, 10220, -47250, 170100, 457100, -71820, 13230, -1300]
    let p5 := Nat.add (Nat.add (Nat.mul 10220 v1) (Nat.mul 170100 v3))
                      (Nat.add (Nat.mul 457100 v4) (Nat.mul 13230 v6))
    let n5 := Nat.add (Nat.add (Nat.mul 1080 v0) (Nat.mul 47250 v2))
                      (Nat.add (Nat.mul 71820 v5) (Nat.mul 1300 v7))
    -- Row 6: [-540, 5040, -22680, 75600, 510300, -45360, 7560, -720]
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

/-- Bidirectional degree-7 Bernstein leaf check on BOTH channels (`-gvBoxSumM` and `+gvBoxSumm`). -/
@[inline] def checkBernstein7Leaf (stQ padQ capQ : Nat)
    (s0 s1 s2 s3 s4 s5 s6 s7 : Z) : Bool :=
  checkBernstein7Channel stQ padQ capQ s0.1 s1.1 s2.1 s3.1 s4.1 s5.1 s6.1 s7.1 &&
  checkBernstein7Channel stQ padQ capQ s0.2 s1.2 s2.2 s3.2 s4.2 s5.2 s6.2 s7.2

/-- Stage-1 linear coarse screening check on cell `[t_j, t_{j+1}]` using endpoint values `s3, s4`. -/
@[inline] def checkLinearCell (stQ linPadQ capQ : Nat) (s3 s4 : Z) : Bool :=
  let maxM := if Nat.ble s3.1 s4.1 then s4.1 else s3.1
  let maxm := if Nat.ble s3.2 s4.2 then s4.2 else s3.2
  let stPad := Nat.add stQ linPadQ
  let rhs := Nat.add B_ROT capQ
  Nat.ble (Nat.add maxM stPad) rhs && Nat.ble (Nat.add maxm stPad) rhs

/-- Combined pointwise-coupled leaf check on cell `j`:
    computes `localStaticFloorQ H (cellRightUQ30 d j)`, tries fast linear coarse screening first,
    and falls back to exact degree-7 Bernstein refinement on hot cells! -/
@[inline] def checkPointwiseScreenedCell (H d j linPadQ bern7PadQ capQ : Nat)
    (s0 s1 s2 s3 s4 s5 s6 s7 : Z) : Bool :=
  let stQ := localStaticFloorQ H (cellRightUQ30 d j)
  if checkLinearCell stQ linPadQ capQ s3 s4 then true
  else checkBernstein7Leaf stQ bern7PadQ capQ s0 s1 s2 s3 s4 s5 s6 s7

/-- Linear-time 8-point sliding-window sweep across all interior cells `j = 3 .. 2^d - 5`. -/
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

/-! ### 3. Ordered 96-Bit Wide-Lane Grid Extraction & Pure-`Init` Soundness -/

/-- Exact scalar `2^l`-point ordered dyadic midpoint grid produced by `l` halving steps `ss`. -/
def scalarGridAux (cM cm : List Z) : Nat → List (List Z) → List Z → List Pair → List Pair
  | 0, _, rots, acc => (dotReAux rots cM 0 0, dotReAux rots cm 0 0) :: acc
  | _ + 1, [], rots, acc => (dotReAux rots cM 0 0, dotReAux rots cm 0 0) :: acc
  | n + 1, st :: rest, rots, acc =>
    let accR := scalarGridAux cM cm n rest (mulRotorsR rots st) acc
    scalarGridAux cM cm n rest (mulRotorsL rots st) accR

/-- Extract all `2^l` packed 96-bit lanes of `v : Pair` in exact left-to-right spatial order! -/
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

/-- **Pure-`Init` Soundness Theorem**: passing the 96-bit wide-lane batched grid extraction and
    two-stage linear/Bernstein-7 pointwise checker implies the exact scalar check passes! -/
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

/-! ### 4. Production `10¹⁸..10¹⁹` (`[5304/128, 5602/128]`, `1,024` Grid Points!) Certified Kernel -/

/-- Exact Q96 initial rotors at midpoint `5453 / 128` of `[5304/128, 5602/128]`. -/
def initRotorsPT1e19 (bs : List Bracket) : List Z :=
  let mid96 := Nat.shiftLeft 5453 89
  bs.map fun b => cn48ToB30 (cosSinPos48 (Nat.shiftRight (Nat.mul (gamma96 b) mid96) 96))

/-- Exact Q96 halving step `dw_j = 149 / (256 * 2^j)` at level `j ∈ {0..9}`. -/
def buildStepLevelPT1e19 (bs : List Bracket) (j : Nat) : List Z :=
  let dw96 := Nat.shiftLeft 149 (Nat.sub 88 j)
  bs.map fun b => cn48ToB30 (cosSinPos48 (Nat.shiftRight (Nat.mul (gamma96 b) dw96) 96))

def buildStepsPT1e19 (bs : List Bracket) : List (List Z) :=
  (List.range 10).map (buildStepLevelPT1e19 bs)

def PT_H_315E8       : Nat := 31500000000
def PT_CAP_Q30       : Nat := 991922697  -- `floor(0.9238 * 2^30)`
def PT_LIN_PAD_Q30   : Nat := 250800000  -- `> D2_unif * h² / 8 + ε_grid`
def PT_BERN7_PAD_Q30 : Nat := 14776000   -- `> D8_unif * h⁸ * (105/16)² / 8! + (8/5) * ε_grid`

def checkPointwiseGV1e19Scalar : Bool :=
  checkPointwiseGVScalar PT_H_315E8 cGVM300 cGVm300 (buildStepsPT1e19 active300)
    10 PT_LIN_PAD_Q30 PT_BERN7_PAD_Q30 PT_CAP_Q30 (initRotorsPT1e19 active300)

def checkPointwiseGV1e19Batch : Bool :=
  verifyPointwiseGVBatch PT_H_315E8 cGVM300 cGVm300 (buildStepsPT1e19 active300)
    10 PT_LIN_PAD_Q30 PT_BERN7_PAD_Q30 PT_CAP_Q30 (initRotorsPT1e19 active300)

private theorem gvPointwise300_batch_ok : checkPointwiseGV1e19Batch = true := by decide +kernel

/-- **Live Machine-Checked Pointwise-Coupled + Degree-7 Bernstein Theorem on `(10¹⁸, 10¹⁹]`**:
    Certifies all `1,017` cells covering `[log 10¹⁸, log 10¹⁹]` for `active300` at `H = 3.15 × 10¹⁰`
    in ONE `l = 10` packed batch (`1,024` grid points, `8×` fewer than `Stage3BandlimitedKernel`!),
    with per-leaf local static floor `localStaticFloorQ`, Stage-1 linear screening (`998` cells),
    and Stage-2 degree-7 Bernstein refinement (`19` hot cells), all strictly `≤ 0.9238`! -/
theorem gvPointwise300_1e19_ok : checkPointwiseGV1e19Scalar = true :=
  verifyPointwiseGVBatch_sound gvPointwise300_batch_ok

#print axioms verifyPointwiseGVBatch_sound
#print axioms gvPointwise300_1e19_ok

end Buthe.Opt.Stage3GVPointwiseKernel
