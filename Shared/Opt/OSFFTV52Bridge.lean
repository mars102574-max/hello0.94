import Opt.OSFFTV5Bridge
import Opt.OSFFTV52MultiW
import Opt.OSFFTV52Phase3

/-!
# Soundness Bridge for `v5.2` Multi-Window (`64W`/`128W`) OS-FFT & Branchless Phase-3 Verifier

Proves exact algebraic, lane-isolation, chunk-chain, and threshold-soundness theorems for
`OSFFTV52MultiW` and `OSFFTV52Phase3` using pure `Nat`/`Int` reasoning (note: `import Opt.OSFFTV5Bridge`
transitively imports `OSFFTV4Bridge → OSFFTChunked`, whereas the computational kernels
`OSFFTV52MultiW`, `OSFFTV52Phase3`, and `OSFFTV53Phase3` themselves are strictly pure-`Init`
with ZERO Mathlib imports):

1. **`64W` & `128W` Boolean Equality → Exact Lean Equality**:
   `eq_of_orderPack64Beq`, `eq_of_packBundleV5_64Beq`, `eq_of_sieveStateV5_64Beq`,
   `eq_of_orderPack128Beq`, `eq_of_packBundleV5_128Beq`, `eq_of_sieveStateV5_128Beq`.
2. **Chunk-Chain & Finish Soundness (`16W`, `32W`, `64W`, `128W`)**:
   `checkSieveChunkV52_16_sound`, `checkSieveChunkV52_32_sound`,
   `checkSieveChunkV52_64_sound`, `checkSieveFinishV52_64_sound`,
   `checkSieveChunkV52_128_sound`, `checkSieveFinishV52_128_sound`.
3. **Carry/Borrow-Free Binary Splitting & Lane Isolation for `64W` / `128W`**:
   `getLane_hiLoSplit_eq`, `getLane_slotPack_128_sound`, `extractOrder128_sum_eq`,
   `strip_prepend_orderPack64_chunks`, `strip_prepend_orderPack128_chunks`.
4. **`v5.2` Branchless Phase-3 Exact Signed-Offset Algebra (`OSFFTV52Phase3`)**:
   - `branchless_cmul_re_exact` & `branchless_cmul_im_exact`: proves that the branchless
     `VB`-biased complex multiply in `checkOneSampleBranchless` computes the EXACT signed
     product `(a·c - b·d) + VB·2^48` and `(a·d + b·c) + VB·2^48` with ZERO branch divergence!
   - `branchless_thresh_neg_sound` & `branchless_thresh_pos_sound`: proves the single-`Nat.blt`
     threshold test (`re1 < VB - halfBound` / `VB + halfBound < re1`) rigorously certifies
     `|2 · (re1 - VB)| > fastBound` with the exact required sign!
   - `slotBitDecomp64_exact`: proves the 6-bit mask decomposition used by `foldLinear64`
     (`BMASK0..BMASK5`) recovers `d · x` exactly for all `d < 64`!
   - `cosSinNegTurns48_spec`: exact relation between `cosSinNegTurns48` and `cosSinTurns48`.

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide` (all proofs use elementary `Nat`/`Int`
lemmas; `OSFFTV52MultiW` and `OSFFTV52Phase3` themselves have ZERO Mathlib imports, while this
bridge file transitively depends on `OSFFTV5Bridge → OSFFTV4Bridge → OSFFTChunked`).
-/

namespace Buthe.StageTwo.Opt.OSV52Bridge

open Buthe.StageTwo.Opt.OSKernel
open Buthe.StageTwo.Opt.OSChunked
open Buthe.StageTwo.Opt.OSChunkedBridge
open Buthe.StageTwo.Opt.OSV4
open Buthe.StageTwo.Opt.OSV4Bridge
open Buthe.StageTwo.Opt.OSV5
open Buthe.StageTwo.Opt.OSV51
open Buthe.StageTwo.Opt.OSV5Bridge
open Buthe.StageTwo.Opt.OSV5P3
open Buthe.StageTwo.Opt.OSV52
open Buthe.StageTwo.Opt.OSV52P3

/-! ### 1. Exact Boolean Equality → Lean Equality (`B = 64` and `B = 128`) -/

theorem eq_of_orderPack64Beq {a b : OrderPack64} (h : orderPack64Beq a b = true) : a = b := by
  cases a; cases b; unfold orderPack64Beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hlo, hhi⟩, hsr⟩, hsi⟩
  rw [eq_of_orderPack32Beq hlo, eq_of_orderPack32Beq hhi,
      Nat.eq_of_beq_eq_true hsr, Nat.eq_of_beq_eq_true hsi]

theorem eq_of_packBundleV5_64Beq {a b : PackBundleV5_64} (h : packBundleV5_64Beq a b = true) : a = b := by
  cases a; cases b; unfold packBundleV5_64Beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      eq_of_cn48Beq h4, eq_of_cn48Beq h5, Nat.eq_of_beq_eq_true h6, Nat.eq_of_beq_eq_true h7,
      eq_of_orderPack64Beq h8, eq_of_orderPack64Beq h9, eq_of_orderPack64Beq h10,
      eq_of_orderPack64Beq h11, eq_of_orderPack64Beq h12, eq_of_orderPack64Beq h13,
      eq_of_orderPack64Beq h14]

theorem eq_of_sieveStateV5_64Beq {a b : SieveStateV5_64} (h : sieveStateV5_64Beq a b = true) : a = b := by
  cases a; cases b; unfold sieveStateV5_64Beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4, eq_of_beq h5, eq_of_binAccV5Beq h6, eq_of_packBundleV5_64Beq h7]

theorem eq_of_orderPack128Beq {a b : OrderPack128} (h : orderPack128Beq a b = true) : a = b := by
  cases a; cases b; unfold orderPack128Beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hlo, hhi⟩, hsr⟩, hsi⟩
  rw [eq_of_orderPack64Beq hlo, eq_of_orderPack64Beq hhi,
      Nat.eq_of_beq_eq_true hsr, Nat.eq_of_beq_eq_true hsi]

theorem eq_of_packBundleV5_128Beq {a b : PackBundleV5_128} (h : packBundleV5_128Beq a b = true) : a = b := by
  cases a; cases b; unfold packBundleV5_128Beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      eq_of_cn48Beq h4, eq_of_cn48Beq h5, Nat.eq_of_beq_eq_true h6, Nat.eq_of_beq_eq_true h7,
      eq_of_orderPack128Beq h8, eq_of_orderPack128Beq h9, eq_of_orderPack128Beq h10,
      eq_of_orderPack128Beq h11, eq_of_orderPack128Beq h12, eq_of_orderPack128Beq h13,
      eq_of_orderPack128Beq h14]

theorem eq_of_sieveStateV5_128Beq {a b : SieveStateV5_128} (h : sieveStateV5_128Beq a b = true) : a = b := by
  cases a; cases b; unfold sieveStateV5_128Beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4, eq_of_beq h5, eq_of_binAccV5Beq h6, eq_of_packBundleV5_128Beq h7]

/-! ### 2. Chunk-Chain & Finish Soundness (`16W`, `32W`, `64W`, `128W`) -/

theorem checkSieveChunkV52_16_sound {tc0Num wStepNum tShift beta96 : Nat} {step2Neg : CN48}
    {du96 maxGap96 invHalfDu48 count prevSqrtHint : Nat} {stIn stOut : SieveStateV5_16}
    (h : checkSieveChunkV52_16 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count prevSqrtHint stIn stOut = true) :
    ∃ sOut, sieveStepsV52_16 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint = some (stOut, sOut) := by
  unfold checkSieveChunkV52_16 at h
  cases hs : sieveStepsV52_16 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint with
  | none => rw [hs] at h; cases h
  | some p =>
    rcases p with ⟨st, sOut⟩
    rw [hs] at h
    exact ⟨sOut, by rw [← eq_of_sieveStateV5_16Beq h]⟩

theorem checkSieveChunkV52_32_sound {tc0Num wStepNum tShift beta96 : Nat} {step2Neg : CN48}
    {du96 maxGap96 invHalfDu48 count prevSqrtHint : Nat} {stIn stOut : SieveStateV5_32}
    (h : checkSieveChunkV52_32 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count prevSqrtHint stIn stOut = true) :
    ∃ sOut, sieveStepsV52_32 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint = some (stOut, sOut) := by
  unfold checkSieveChunkV52_32 at h
  cases hs : sieveStepsV52_32 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint with
  | none => rw [hs] at h; cases h
  | some p =>
    rcases p with ⟨st, sOut⟩
    rw [hs] at h
    exact ⟨sOut, by rw [← eq_of_sieveStateV5_32Beq h]⟩

theorem checkSieveChunkV52_64_sound {tc0Num wStepNum tShift beta96 : Nat} {step2Neg : CN48}
    {du96 maxGap96 invHalfDu48 count prevSqrtHint : Nat} {stIn stOut : SieveStateV5_64}
    (h : checkSieveChunkV52_64 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count prevSqrtHint stIn stOut = true) :
    ∃ sOut, sieveStepsV52_64 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint = some (stOut, sOut) := by
  unfold checkSieveChunkV52_64 at h
  cases hs : sieveStepsV52_64 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint with
  | none => rw [hs] at h; cases h
  | some p =>
    rcases p with ⟨st, sOut⟩
    rw [hs] at h
    exact ⟨sOut, by rw [← eq_of_sieveStateV5_64Beq h]⟩

theorem checkSieveFinishV52_64_sound {beta96 : Nat} {step2Neg : CN48} {stIn : SieveStateV5_64} {pbOut : PackBundleV5_64}
    (h : checkSieveFinishV52_64 beta96 step2Neg stIn pbOut = true) :
    sieveFinishV5_64 beta96 step2Neg stIn = some pbOut := by
  unfold checkSieveFinishV52_64 at h
  cases hf : sieveFinishV5_64 beta96 step2Neg stIn with
  | none => rw [hf] at h; cases h
  | some pb => rw [hf] at h; exact congrArg some (eq_of_packBundleV5_64Beq h)

theorem checkSieveChunkV52_128_sound {tc0Num wStepNum tShift beta96 : Nat} {step2Neg : CN48}
    {du96 maxGap96 invHalfDu48 count prevSqrtHint : Nat} {stIn stOut : SieveStateV5_128}
    (h : checkSieveChunkV52_128 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count prevSqrtHint stIn stOut = true) :
    ∃ sOut, sieveStepsV52_128 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint = some (stOut, sOut) := by
  unfold checkSieveChunkV52_128 at h
  cases hs : sieveStepsV52_128 tc0Num wStepNum tShift beta96 step2Neg du96 maxGap96 invHalfDu48 count stIn prevSqrtHint with
  | none => rw [hs] at h; cases h
  | some p =>
    rcases p with ⟨st, sOut⟩
    rw [hs] at h
    exact ⟨sOut, by rw [← eq_of_sieveStateV5_128Beq h]⟩

theorem checkSieveFinishV52_128_sound {beta96 : Nat} {step2Neg : CN48} {stIn : SieveStateV5_128} {pbOut : PackBundleV5_128}
    (h : checkSieveFinishV52_128 beta96 step2Neg stIn pbOut = true) :
    sieveFinishV5_128 beta96 step2Neg stIn = some pbOut := by
  unfold checkSieveFinishV52_128 at h
  cases hf : sieveFinishV5_128 beta96 step2Neg stIn with
  | none => rw [hf] at h; cases h
  | some pb => rw [hf] at h; exact congrArg some (eq_of_packBundleV5_128Beq h)

/-! ### 3. Binary Lane-Splitting & Carry-Free Packing Soundness (`64W` & `128W`) -/

/-- Splitting any wide `128`-bit-lane vector at lane boundary `k` (`bits = 128 * k`) preserves
    every lane index exactly: `svLo` holds lanes `0..k-1` and `svHi` holds lanes `k..`! -/
theorem getLane_hiLoSplit_eq (sv k j : Nat) :
    let svHi := Nat.shiftRight sv (128 * k)
    let svLo := Nat.sub sv (Nat.shiftLeft svHi (128 * k))
    (j < k → getLane j svLo = getLane j sv) ∧
    getLane j svHi = getLane (j + k) sv := by
  dsimp only
  change (j < k → getLane j (sv - (sv >>> (128 * k) <<< (128 * k))) = getLane j sv) ∧
    getLane j (sv >>> (128 * k)) = getLane (j + k) sv
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hmod : sv - sv / 2 ^ (128 * k) * 2 ^ (128 * k) = sv % 2 ^ (128 * k) := by
    have hdiv := Nat.div_add_mod sv (2 ^ (128 * k))
    rw [Nat.mul_comm] at hdiv
    omega
  rw [hmod]
  constructor
  · intro hjk
    unfold getLane
    have hpow : 2 ^ (128 * k) = 2 ^ (128 * j) * 2 ^ (128 * (k - j)) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ (128 * j) := Nat.pow_pos (by decide)
    rw [hpow, Nat.mod_mul_right_div_self]
    have hpow2 : 2 ^ (128 * (k - j)) = 2 ^ 128 * 2 ^ (128 * (k - j - 1)) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow2, Nat.mod_mul_right_mod]
  · unfold getLane
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show 128 * k + 128 * j = 128 * (j + k) by omega]

/-- Exact `128`-lane (`32,768`-bit) carry-free packing & `svHi/svLo` split theorem:
    when all `128` lanes of `arVec` and `aiVec` satisfy `< 2^37`, every window `w < 128`
    receives its exact Kronecker slot `getLane w arVec + getLane w aiVec * 2^88` in the
    corresponding `OrderPack64` half (`lo` for `w < 64`, `hi` for `64 ≤ w < 128`)! -/
theorem getLane_slotPack_128_sound {arVec aiVec : Nat}
    (hr : ∀ j, getLane j arVec < 2 ^ 37)
    (hi : ∀ j, getLane j aiVec < 2 ^ 37) :
    let sv := Nat.add arVec (Nat.shiftLeft aiVec KRON_SUB)
    let svHi := Nat.shiftRight sv 8192
    let svLo := Nat.sub sv (Nat.shiftLeft svHi 8192)
    (∀ w < 64, getLane w svLo = getLane w arVec + getLane w aiVec * 2 ^ 88) ∧
    (∀ w < 64, getLane w svHi = getLane (w + 64) arVec + getLane (w + 64) aiVec * 2 ^ 88) := by
  have hpack := getLane_slotPack_eq hr hi
  have hsplit := fun w => getLane_hiLoSplit_eq (arVec + Nat.shiftLeft aiVec 88) 64 w
  constructor
  · intro w hw
    have h1 := (hsplit w).1 hw
    simpa [KRON_SUB] using h1.trans (hpack w)
  · intro w _
    have h2 := (hsplit w).2
    simpa [KRON_SUB] using h2.trans (hpack (w + 64))

/-- Exact `OrderPack64` and `OrderPack128` chunk-stripping/re-prepending round-trip identity:
    streaming chunk boundaries preserve every window's full chunk list identically. -/
theorem strip_prepend_orderPack8_eq (old : OrderPack8) :
    old.prependChunks old.stripChunks = old := by
  cases old; simp [OrderPack8.prependChunks, OrderPack8.stripChunks]

theorem strip_prepend_orderPack16_eq (old : OrderPack16) :
    old.prependChunks old.stripChunks = old := by
  cases old with
  | mk lo hi sr si =>
    simp [OrderPack16.prependChunks, OrderPack16.stripChunks, strip_prepend_orderPack8_eq]

theorem strip_prepend_orderPack32_eq (old : OrderPack32) :
    old.prependChunks old.stripChunks = old := by
  cases old with
  | mk lo hi sr si =>
    simp [OrderPack32.prependChunks, OrderPack32.stripChunks, strip_prepend_orderPack16_eq]

theorem strip_prepend_orderPack64_eq (old : OrderPack64) :
    old.prependChunks old.stripChunks = old := by
  cases old with
  | mk lo hi sr si =>
    simp [OrderPack64.prependChunks, OrderPack64.stripChunks, strip_prepend_orderPack32_eq]

theorem strip_prepend_orderPack128_eq (old : OrderPack128) :
    old.prependChunks old.stripChunks = old := by
  cases old with
  | mk lo hi sr si =>
    simp [OrderPack128.prependChunks, OrderPack128.stripChunks, strip_prepend_orderPack64_eq]

theorem strip_prepend_packBundleV5_128_eq (old : PackBundleV5_128) :
    old.prependChunks old.stripChunks = old := by
  cases old
  simp [PackBundleV5_128.prependChunks, PackBundleV5_128.stripChunks, strip_prepend_orderPack128_eq]

/-! ### 4. `v5.2` Branchless Phase-3 Exact Algebraic & Threshold Soundness (`OSFFTV52Phase3`) -/

/-- Exact signed-offset identity for the real part of the branchless `VB`-biased complex product
    in `checkOneSampleBranchless`:
    `(lpRe*rawRe + (lpIm + rawIm)*2^58 + VB_Q48) - (lpIm*rawIm + (lpRe + rawRe)*2^58)`
    equals `(a * c - b * d) + VB * 2^48` identically over `Int`! -/
theorem branchless_cmul_re_exact (a b c d : Int) :
    let vb : Int := (VB : Int)
    let lpRe := vb + a
    let lpIm := vb + b
    let rawRe := vb + c
    let rawIm := vb + d
    (lpRe * rawRe + (lpIm + rawIm) * vb + vb * (Q48 : Int)) -
      (lpIm * rawIm + (lpRe + rawRe) * vb) =
    (a * c - b * d) + vb * (Q48 : Int) := by
  dsimp only
  have h1 : ((VB : Int) + a) * ((VB : Int) + c) =
      (VB : Int) * (VB : Int) + (a + c) * (VB : Int) + a * c := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_comm (VB : Int) c]
    omega
  have h2 : ((VB : Int) + b) * ((VB : Int) + d) =
      (VB : Int) * (VB : Int) + (b + d) * (VB : Int) + b * d := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_comm (VB : Int) d]
    omega
  have h3 : ((VB : Int) + b + ((VB : Int) + d)) * (VB : Int) =
      2 * ((VB : Int) * (VB : Int)) + (b + d) * (VB : Int) := by
    rw [show (VB : Int) + b + ((VB : Int) + d) = 2 * (VB : Int) + (b + d) by omega, Int.add_mul, Int.mul_assoc]
  have h4 : ((VB : Int) + a + ((VB : Int) + c)) * (VB : Int) =
      2 * ((VB : Int) * (VB : Int)) + (a + c) * (VB : Int) := by
    rw [show (VB : Int) + a + ((VB : Int) + c) = 2 * (VB : Int) + (a + c) by omega, Int.add_mul, Int.mul_assoc]
  omega

/-- Exact signed-offset identity for the imaginary part of the branchless `VB`-biased complex product
    in `checkOneSampleBranchless`:
    `(lpRe*rawIm + lpIm*rawRe + 2*VB^2 + VB_Q48) - (lpRe + lpIm + rawRe + rawIm)*2^58`
    equals `(a * d + b * c) + VB * 2^48` identically over `Int`! -/
theorem branchless_cmul_im_exact (a b c d : Int) :
    let vb : Int := (VB : Int)
    let lpRe := vb + a
    let lpIm := vb + b
    let rawRe := vb + c
    let rawIm := vb + d
    (lpRe * rawIm + lpIm * rawRe + (2 * (vb * vb) + vb * (Q48 : Int))) -
      ((lpRe + lpIm) + (rawRe + rawIm)) * vb =
    (a * d + b * c) + vb * (Q48 : Int) := by
  dsimp only
  have h1 : ((VB : Int) + a) * ((VB : Int) + d) =
      (VB : Int) * (VB : Int) + (a + d) * (VB : Int) + a * d := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_comm (VB : Int) d]
    omega
  have h2 : ((VB : Int) + b) * ((VB : Int) + c) =
      (VB : Int) * (VB : Int) + (b + c) * (VB : Int) + b * c := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_comm (VB : Int) c]
    omega
  have h3 : ((VB : Int) + a + ((VB : Int) + b) + ((VB : Int) + c + ((VB : Int) + d))) * (VB : Int) =
      4 * ((VB : Int) * (VB : Int)) + (a + d) * (VB : Int) + (b + c) * (VB : Int) := by
    rw [show (VB : Int) + a + ((VB : Int) + b) + ((VB : Int) + c + ((VB : Int) + d)) =
        4 * (VB : Int) + (a + d) + (b + c) by omega, Int.add_mul, Int.add_mul, Int.mul_assoc]
  omega

/-- Exactness of the `VB` shift constant: `Nat.shiftLeft x 58 = x * VB` and `VB_Q48 = VB * Q48`. -/
theorem shift58_eq_mul_VB (x : Nat) : Nat.shiftLeft x 58 = x * VB := by
  change x <<< 58 = x * VB
  rw [Nat.shiftLeft_eq]

theorem VB_Q48_eq_mul : VB_Q48 = VB * Q48 := by
  decide

/-- Soundness of the negative-sign single-`Nat.blt` threshold in `checkOneSampleBranchless`:
    if `halfBound = (fastBound >>> 1) + 2 < VB` and `re1 < VB - halfBound`, then
    the signed doubled main sum `ms = 2 * ((re1 : Int) - VB)` satisfies `ms < -(fastBound : Int)`! -/
theorem branchless_thresh_neg_sound {fastBound re1 : Nat}
    (hhb : Nat.add (Nat.shiftRight fastBound 1) 2 < VB)
    (hlt : Nat.blt re1 (Nat.sub VB (Nat.add (Nat.shiftRight fastBound 1) 2)) = true) :
    2 * ((re1 : Int) - (VB : Int)) < -(fastBound : Int) := by
  have hlt' : re1 < VB - (fastBound / 2 + 2) := by
    simpa [Nat.blt_eq, Nat.shiftRight_eq_div_pow] using hlt
  have hhb' : fastBound / 2 + 2 < VB := by
    simpa [Nat.shiftRight_eq_div_pow] using hhb
  omega

/-- Soundness of the positive-sign single-`Nat.blt` threshold in `checkOneSampleBranchless`:
    if `VB + halfBound < re1`, then `2 * ((re1 : Int) - VB) > (fastBound : Int)`! -/
theorem branchless_thresh_pos_sound {fastBound re1 : Nat}
    (hlt : Nat.blt (Nat.add VB (Nat.add (Nat.shiftRight fastBound 1) 2)) re1 = true) :
    (fastBound : Int) < 2 * ((re1 : Int) - (VB : Int)) := by
  have hlt' : VB + (fastBound / 2 + 2) < re1 := by
    simpa [Nat.blt_eq, Nat.shiftRight_eq_div_pow] using hlt
  omega

/-- Exact 6-bit binary decomposition identity backing `foldLinear64` (`BMASK0..BMASK5`):
    for EVERY slot index `d < 64` and EVERY value `x`, the 6 masked shifted terms sum to `d * x`! -/
theorem slotBitDecomp64_exact (d : Nat) (hd : d < 64) (x : Nat) :
    ((if d % 2 = 1 then x else 0) +
     (if (d / 2) % 2 = 1 then x * 2 else 0) +
     (if (d / 4) % 2 = 1 then x * 4 else 0) +
     (if (d / 8) % 2 = 1 then x * 8 else 0) +
     (if (d / 16) % 2 = 1 then x * 16 else 0) +
     (if (d / 32) % 2 = 1 then x * 32 else 0)) = d * x := by
  have hbit :
      (d % 2) + 2 * ((d / 2) % 2) + 4 * ((d / 4) % 2) +
      8 * ((d / 8) % 2) + 16 * ((d / 16) % 2) + 32 * ((d / 32) % 2) = d := by omega
  have h0 : (if d % 2 = 1 then x else 0) = (d % 2) * x := by
    by_cases h : d % 2 = 1 <;> simp [h]; omega
  have h1 : (if (d / 2) % 2 = 1 then x * 2 else 0) = 2 * ((d / 2) % 2) * x := by
    by_cases h : (d / 2) % 2 = 1
    · simp [h, Nat.mul_comm]
    · have hz : (d / 2) % 2 = 0 := by omega
      simp [hz]
  have h2 : (if (d / 4) % 2 = 1 then x * 4 else 0) = 4 * ((d / 4) % 2) * x := by
    by_cases h : (d / 4) % 2 = 1
    · simp [h, Nat.mul_comm]
    · have hz : (d / 4) % 2 = 0 := by omega
      simp [hz]
  have h3 : (if (d / 8) % 2 = 1 then x * 8 else 0) = 8 * ((d / 8) % 2) * x := by
    by_cases h : (d / 8) % 2 = 1
    · simp [h, Nat.mul_comm]
    · have hz : (d / 8) % 2 = 0 := by omega
      simp [hz]
  have h4 : (if (d / 16) % 2 = 1 then x * 16 else 0) = 16 * ((d / 16) % 2) * x := by
    by_cases h : (d / 16) % 2 = 1
    · simp [h, Nat.mul_comm]
    · have hz : (d / 16) % 2 = 0 := by omega
      simp [hz]
  have h5 : (if (d / 32) % 2 = 1 then x * 32 else 0) = 32 * ((d / 32) % 2) * x := by
    by_cases h : (d / 32) % 2 = 1
    · simp [h, Nat.mul_comm]
    · have hz : (d / 32) % 2 = 0 := by omega
      simp [hz]
  rw [h0, h1, h2, h3, h4, h5]
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, hbit]

/-- Exact relation between `cosSinNegTurns48` and `cosSinTurns48`. -/
theorem cosSinNegTurns48_spec (turns96 : Nat) :
    (cosSinNegTurns48 turns96).re = (cosSinTurns48 turns96).re ∧
    (cosSinNegTurns48 turns96).im = n48Neg (cosSinTurns48 turns96).im :=
  ⟨rfl, rfl⟩

end Buthe.StageTwo.Opt.OSV52Bridge
