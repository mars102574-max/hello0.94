import Opt.OSFFTV53Phase3
import Opt.OSFFTV52Bridge

/-!
# Complete Unconditional Soundness Bridge for `v5.3` Ultra-Fast MegaLeaf OS-FFT (`OSFFTV53Phase3`)

Proves the complete algebraic + analytic soundness bridge connecting the pure-`Init` `v5.3`
`256`-slot MegaLeaf Phase-3 verifier (`Opt/OSFFTV53Phase3.lean`) to genuine strict alternating signs
of `Zeta.hardyZ`, pairwise-disjoint critical-line zeros of `riemannZeta`, and `Buthe.CriticalLineOn`:

1. **Machine-Checked `O(N log N)` Binary-Tree `F128` Verification of `cosSinTab2048Q` & `cosSinTab256`**:
   - `cosSinTab2048Q_spec`: all `2,048` entries match `(cos(j π/4096), sin(j π/4096))` to `≤ 1 / Q48R`.
   - `cosSinTab256_spec`: all `256` entries match `(cos(j π/512), sin(j π/512))` to `≤ 1 / Q48R`.
2. **Quarter-Circle Linear Interpolation, `cosSinTurns48`, & 4-Quadrant `2`-Mul `re1` Soundness**:
   - `cosSin2048Q_lin_spec`: 1-term unsigned linear interpolation (including `Nat.sub` clamping at
     `idx = 2047`) matches `(cos φ_q, sin φ_q)` to within `(2^27 - 2^25) / Q48R`.
   - `cosSinTurns48_spec`: `cosSinTurns48 turns96` matches `(cos(2π turns/2^96), sin(2π turns/2^96))`
     to within `96 / Q48R` (`<< 256 / Q48R`).
   - `quad_re1_v53_approx`: connects the 4-quadrant `2`-mul `re1` (`quad0_re_exact..quad3_re_exact`)
     and branchless `negThresh`/`posThresh` (`branchless_thresh_neg_sound`/`branchless_thresh_pos_sound`)
     directly to `2 * Re(expI(2π turns/2^96) * rawC)`.
3. **Quadratic Window Phase Plan & Exact `mod 2^96` Re-Centering**:
   - `buildWindowPhaseQuadPlan_spec`: proves `buildWindowPhaseQuadPlan = some qp` tracks
     `φEx(m) = θ(t_m) - z_m - β d^2` modulo `2π` to within `qp.phaseErr48 / Q48R` for all `m < cert.M`.
   - `v53_phase_recenter_exact`: proves the leaf-incremental quadratic phase recurrence
     `(t0Bias + d * omega0 - d^2 * c2T96) &&& MASK96` is bit-for-bit equal to `evalPhaseCosSinV5`.
4. **`256`-Slot MegaLeaf Closed-Form Bitmasks, Vectorized Decode, & Linear Fold**:
   - Universal carry/borrow-free `vecPack` engine proving exact slot values of `ONES256_264`,
     `ONES512_132`, `closedBMask256`, `closedBOnes256`, `BIAS_D128_VEC256`, and `slotBitDecomp256_exact`.
   - `decodeOrder256_132_slot_eq`: proves every slot `d < 256` equals `decodeSlotCN48 + (BIAS_80 - B48)`.
   - `combineDecoded7_132_spec`: proves scalar fallback `combineDecoded7_132` matches `∑_{r=0}^6 (-i z)^r/r! dec_r`.
   - `buildRawPack256_slot_spec`: proves `buildRawPack256` + `foldLinear256` matches
     `∑_{r=0}^6 (-i z)^r/r! dec_r` within `leafPolyErr48 / (2 * Q48R)` + rounding slack.
5. **Packed Gap Unpacker, `256`-Slot `IdxTree`, Incremental Shift Loop, & End-to-End Theorems**:
   - `unpackGapWords_strictlySorted`, `buildSampleIdxTree256_covers`, `extAndCheckTreeV53_sound`.
   - `checkOSWindowWithCoreV53_sound`, `checkOSWindowWithCoreV53_zeros`,
     `checkOSWindowWithCoreV53Packed_zeros`, `criticalLineOn_of_osWindowV53`.

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.StageTwo.Opt.OSV53Bridge

open Complex Finset Native Enclosure Zeta.RiemannSiegel
open Buthe.StageTwo Buthe.StageTwo.Opt
open Buthe.StageTwo.Opt.OSKernel
open Buthe.StageTwo.Opt.OSChunked
open Buthe.StageTwo.Opt.OSBridge
open Buthe.StageTwo.Opt.OSChunkedBridge
open Buthe.StageTwo.Opt.OSV5
open Buthe.StageTwo.Opt.OSV5P3
open Buthe.StageTwo.Opt.OSV52P3
open Buthe.StageTwo.Opt.OSV52Bridge
open Buthe.StageTwo.Opt.OSV53P3

set_option exponentiation.threshold 2048
set_option maxHeartbeats 400000

/-! ### 1. Binary-Tree `O(N log N)` `F128` Verification of `cosSinTab2048Q` & `cosSinTab256` -/

/-- Check one `128`-bit packed trig entry `tabRe + (tabIm <<< 64)` against `(cs.1, cs.2)` to `≤ 1 / Q48R`. -/
def checkCS128Entry (entry : Nat) (cs : F128 × F128) : Bool :=
  let tabRe := Nat.land entry MASK64
  let tabIm := Nat.shiftRight entry 64
  let dc : Int := ((tabRe : Int) <<< 80) - cs.1.c
  let ds : Int := ((tabIm : Int) <<< 80) - cs.2.c
  Nat.ble (dc.natAbs + cs.1.r) (1 <<< 80) && Nat.ble (ds.natAbs + cs.2.r) (1 <<< 80)

/-- Binary-tree `O(N log N)` verifier for a `2^d`-entry `128`-bit packed quarter-circle LUT.
    `steps` holds `[step_{d-1}, ..., step_0]` where `step_k` encloses `(cos(2^k δ), sin(2^k δ))`. -/
def checkCSTabTree : List (F128 × F128) → Nat → Nat → F128 × F128 → Bool
  | [], _, tab, cur => checkCS128Entry (Nat.land tab MASK128) cur
  | step :: rest, halfBits, tab, cur =>
    let hi := Nat.shiftRight tab halfBits
    let lo := Nat.sub tab (Nat.shiftLeft hi halfBits)
    let nextHalf := Nat.shiftRight halfBits 1
    checkCSTabTree rest nextHalf lo cur &&
      checkCSTabTree rest nextHalf hi (C128.rotate cur step)

/-- Build `[step_{d-1}, ..., step_0]` by repeated squaring (`d` calls to `C128.rotate`). -/
def mkStepPowers : Nat → F128 × F128 → List (F128 × F128) → List (F128 × F128)
  | 0, _, acc => acc
  | k + 1, cur, acc => mkStepPowers k (C128.rotate cur cur) (cur :: acc)

def checkCSTab2048QOf (stepF : F128) : Bool :=
  match cosSin128 stepF with
  | none => false
  | some step0 =>
    let steps := mkStepPowers 11 step0 []
    checkCSTabTree steps (1024 * 128) cosSinTab2048Q (F128.ofInt 1, F128.zero)

def checkCSTab256Of (stepF : F128) : Bool :=
  match cosSin128 stepF with
  | none => false
  | some step0 =>
    let steps := mkStepPowers 8 step0 []
    checkCSTabTree steps (128 * 128) cosSinTab256 (F128.ofInt 1, F128.zero)

def checkCSTab2048Q : Bool := checkCSTab2048QOf (halfPiF.divPow2 11)
def checkCSTab256 : Bool := checkCSTab256Of (halfPiF.divPow2 8)

private theorem checkCSTab2048Q_ok : checkCSTab2048Q = true := by decide +kernel
private theorem checkCSTab256_ok : checkCSTab256 = true := by decide +kernel

private theorem f128_q48_bound {v : Nat} {f : F128} {x : ℝ} (hf : f.Encloses x)
    (h : Nat.ble ((((v : Int) <<< 80) - f.c).natAbs + f.r) (1 <<< 80) = true) :
    |(v : ℝ) / Q48R - x| ≤ 1 / Q48R := by
  have hle : (((v : Int) <<< 80) - f.c).natAbs + f.r ≤ 2 ^ 80 := by
    simpa using Nat.le_of_ble_eq_true h
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have hQeq : (Q : ℝ) = Q48R * ((2 ^ 80 : Nat) : ℝ) := by unfold Q BITS Q48R Q48; norm_num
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
  have hsum : (((((v : Int) <<< 80) - f.c).natAbs : Nat) : ℝ) / (Q : Nat) +
      (f.r : ℝ) / (Q : Nat) ≤ 1 / Q48R := by
    rw [← add_div, ← Nat.cast_add, hQeq, div_le_iff₀ (mul_pos Q48R_pos (by positivity)),
      ← mul_assoc, one_div_mul_cancel Q48R_pos.ne', one_mul]
    exact_mod_cast hle
  linarith

private theorem checkCS128Entry_sound {entry : Nat} {cs : F128 × F128} {θ : ℝ}
    (hcs : cs.1.Encloses (Real.cos θ) ∧ cs.2.Encloses (Real.sin θ))
    (h : checkCS128Entry entry cs = true) :
    |((Nat.land entry MASK64 : Nat) : ℝ) / Q48R - Real.cos θ| ≤ 1 / Q48R ∧
    |((Nat.shiftRight entry 64 : Nat) : ℝ) / Q48R - Real.sin θ| ≤ 1 / Q48R := by
  unfold checkCS128Entry at h
  simp only [Bool.and_eq_true] at h
  exact ⟨f128_q48_bound hcs.1 h.1, f128_q48_bound hcs.2 h.2⟩

private theorem shift_slice_lo_w (big sh pos w : Nat) (h : pos + w ≤ sh) :
    let hi := Nat.shiftRight big sh
    let lo := Nat.sub big (Nat.shiftLeft hi sh)
    Nat.land (Nat.shiftRight lo pos) (2 ^ w - 1) = Nat.land (Nat.shiftRight big pos) (2 ^ w - 1) := by
  intro hi lo
  have hloEq : lo = big % 2 ^ sh := by
    dsimp only [lo, hi]
    rw [nat_sub_eq, nat_shiftLeft_mul, nat_shiftRight_div]
    have h1 := Nat.div_add_mod big (2 ^ sh)
    rw [mul_comm (big / 2 ^ sh) (2 ^ sh)]
    omega
  rw [nat_land_mask, nat_land_mask, nat_shiftRight_div, nat_shiftRight_div, hloEq]
  have hsplit : sh = pos + (w + (sh - pos - w)) := by omega
  have hdivMod : (big % 2 ^ sh) / 2 ^ pos = (big / 2 ^ pos) % 2 ^ (w + (sh - pos - w)) := by
    set p := 2 ^ pos
    set q := 2 ^ (w + (sh - pos - w))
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

private theorem shift_slice_hi_w (big sh pos w : Nat) :
    Nat.land (Nat.shiftRight (Nat.shiftRight big sh) pos) (2 ^ w - 1) =
      Nat.land (Nat.shiftRight big (sh + pos)) (2 ^ w - 1) := by
  rw [nat_shiftRight_div, nat_shiftRight_div, nat_shiftRight_div,
    Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem MASK128_eq : MASK128 = 2 ^ 128 - 1 := by unfold MASK128; decide

private theorem mkStepPowers_spec (δ : ℝ) :
    ∀ k p cur acc,
      cur.1.Encloses (Real.cos ((2 ^ p : Nat) * δ)) ∧ cur.2.Encloses (Real.sin ((2 ^ p : Nat) * δ)) →
      acc.length = p →
      (∀ i (hi : i < acc.length),
        (acc[i]).1.Encloses (Real.cos ((2 ^ (p - 1 - i) : Nat) * δ)) ∧
        (acc[i]).2.Encloses (Real.sin ((2 ^ (p - 1 - i) : Nat) * δ))) →
      let res := mkStepPowers k cur acc
      res.length = p + k ∧
      ∀ i (hi : i < res.length),
        (res[i]).1.Encloses (Real.cos ((2 ^ (p + k - 1 - i) : Nat) * δ)) ∧
        (res[i]).2.Encloses (Real.sin ((2 ^ (p + k - 1 - i) : Nat) * δ))
  | 0, p, _, acc, _, hlen, hacc => ⟨by simpa [mkStepPowers] using hlen, by simpa [mkStepPowers] using hacc⟩
  | k + 1, p, cur, acc, hcur, hlen, hacc => by
    have hrot : (C128.rotate cur cur).1.Encloses (Real.cos ((2 ^ (p + 1) : Nat) * δ)) ∧
        (C128.rotate cur cur).2.Encloses (Real.sin ((2 ^ (p + 1) : Nat) * δ)) := by
      have h := C128.rotate_encloses hcur hcur
      have heq : (2 ^ p : Nat) * δ + (2 ^ p : Nat) * δ = (2 ^ (p + 1) : Nat) * δ := by
        rw [Nat.pow_succ]; push_cast; ring
      simpa only [heq] using h
    have hcons : ∀ i (hi : i < (cur :: acc).length),
        ((cur :: acc)[i]).1.Encloses (Real.cos ((2 ^ (p + 1 - 1 - i) : Nat) * δ)) ∧
        ((cur :: acc)[i]).2.Encloses (Real.sin ((2 ^ (p + 1 - 1 - i) : Nat) * δ)) := by
      intro i hi
      cases i with
      | zero => simpa using hcur
      | succ j =>
        have hj : j < acc.length := by simp at hi; omega
        have := hacc j hj
        rwa [show p + 1 - 1 - (j + 1) = p - 1 - j by omega]
    have ih := mkStepPowers_spec δ k (p + 1) (C128.rotate cur cur) (cur :: acc) hrot
      (by simp [hlen]) hcons
    simpa [mkStepPowers, show p + 1 + k = p + (k + 1) by omega] using ih

private theorem checkCSTabTree_sound (δ : ℝ) :
    ∀ (steps : List (F128 × F128)) (tab : Nat) (cur : F128 × F128) (base : ℝ),
      cur.1.Encloses (Real.cos base) ∧ cur.2.Encloses (Real.sin base) →
      (∀ i (hi : i < steps.length),
        (steps[i]).1.Encloses (Real.cos ((2 ^ (steps.length - 1 - i) : Nat) * δ)) ∧
        (steps[i]).2.Encloses (Real.sin ((2 ^ (steps.length - 1 - i) : Nat) * δ))) →
      checkCSTabTree steps (2 ^ (steps.length - 1) * 128) tab cur = true →
      ∀ idx < 2 ^ steps.length,
        let entry := Nat.land (Nat.shiftRight tab (Nat.shiftLeft idx 7)) MASK128
        |((Nat.land entry MASK64 : Nat) : ℝ) / Q48R - Real.cos (base + (idx : ℝ) * δ)| ≤ 1 / Q48R ∧
        |((Nat.shiftRight entry 64 : Nat) : ℝ) / Q48R - Real.sin (base + (idx : ℝ) * δ)| ≤ 1 / Q48R
  | [], tab, cur, base, hcur, _, hok, idx, hidx => by
    have hz : idx = 0 := by simp at hidx; omega
    subst hz
    simp only [checkCSTabTree] at hok
    have h0 : Nat.shiftRight tab (Nat.shiftLeft 0 7) = tab := by
      rw [nat_shiftLeft_mul, zero_mul, nat_shiftRight_div, pow_zero, Nat.div_one]
    simpa [h0] using checkCS128Entry_sound hcur hok
  | step :: rest, tab, cur, base, hcur, hsteps, hok, idx, hidx => by
    simp only [List.length_cons, Nat.add_sub_cancel] at hok hidx ⊢
    simp only [checkCSTabTree, Bool.and_eq_true] at hok
    have hnextHalf : Nat.shiftRight (2 ^ rest.length * 128) 1 =
        (if rest.length = 0 then 64 else 2 ^ (rest.length - 1) * 128) := by
      rw [nat_shiftRight_div, pow_one]
      cases hlen : rest.length with
      | zero => decide
      | succ r =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.pow_succ, mul_assoc, mul_comm 2 128, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]
        simp
    have hrestSteps : ∀ i (hi : i < rest.length),
        (rest[i]).1.Encloses (Real.cos ((2 ^ (rest.length - 1 - i) : Nat) * δ)) ∧
        (rest[i]).2.Encloses (Real.sin ((2 ^ (rest.length - 1 - i) : Nat) * δ)) := by
      intro i hi
      have h := hsteps (i + 1) (by simp; omega)
      have hsub : (step :: rest).length - 1 - (i + 1) = rest.length - 1 - i := by simp; omega
      rwa [hsub] at h
    have hstep0 : step.1.Encloses (Real.cos ((2 ^ rest.length : Nat) * δ)) ∧
        step.2.Encloses (Real.sin ((2 ^ rest.length : Nat) * δ)) := by
      have h := hsteps 0 (by simp)
      have hsub : (step :: rest).length - 1 - 0 = rest.length := by simp
      simpa [hsub] using h
    have hokL : checkCSTabTree rest (2 ^ (rest.length - 1) * 128)
        (Nat.sub tab (Nat.shiftLeft (Nat.shiftRight tab (2 ^ rest.length * 128)) (2 ^ rest.length * 128))) cur = true := by
      cases rest with
      | nil => simpa [checkCSTabTree] using hok.1
      | cons r0 rs =>
        have hlenPos : (r0 :: rs).length ≠ 0 := by simp
        simp only [hnextHalf, hlenPos, ↓reduceIte] at hok
        exact hok.1
    have hokR : checkCSTabTree rest (2 ^ (rest.length - 1) * 128)
        (Nat.shiftRight tab (2 ^ rest.length * 128)) (C128.rotate cur step) = true := by
      cases rest with
      | nil => simpa [checkCSTabTree] using hok.2
      | cons r0 rs =>
        have hlenPos : (r0 :: rs).length ≠ 0 := by simp
        simp only [hnextHalf, hlenPos, ↓reduceIte] at hok
        exact hok.2
    by_cases hlt : idx < 2 ^ rest.length
    · have ih := checkCSTabTree_sound δ rest _ cur base hcur hrestSteps hokL idx hlt
      have hposLe : Nat.shiftLeft idx 7 + 128 ≤ 2 ^ rest.length * 128 := by
        rw [nat_shiftLeft_mul, show (2 ^ 7 : Nat) = 128 by decide]; omega
      have hslice := shift_slice_lo_w tab (2 ^ rest.length * 128) (Nat.shiftLeft idx 7) 128 hposLe
      rw [← MASK128_eq] at hslice
      simpa only [hslice] using ih
    · have hge : 2 ^ rest.length ≤ idx := Nat.le_of_not_lt hlt
      set idx' := idx - 2 ^ rest.length
      have hidx' : idx' < 2 ^ rest.length := by
        rw [Nat.pow_succ] at hidx; omega
      have hrot : (C128.rotate cur step).1.Encloses (Real.cos (base + (2 ^ rest.length : Nat) * δ)) ∧
          (C128.rotate cur step).2.Encloses (Real.sin (base + (2 ^ rest.length : Nat) * δ)) :=
        C128.rotate_encloses hcur hstep0
      have ih := checkCSTabTree_sound δ rest _ (C128.rotate cur step)
        (base + (2 ^ rest.length : Nat) * δ) hrot hrestSteps hokR idx' hidx'
      have hslice := shift_slice_hi_w tab (2 ^ rest.length * 128) (Nat.shiftLeft idx' 7) 128
      rw [← MASK128_eq] at hslice
      have haddPos : 2 ^ rest.length * 128 + Nat.shiftLeft idx' 7 = Nat.shiftLeft idx 7 := by
        rw [nat_shiftLeft_mul, nat_shiftLeft_mul, show (2 ^ 7 : Nat) = 128 by decide]; omega
      rw [haddPos] at hslice
      have hangle : base + (2 ^ rest.length : Nat) * δ + (idx' : ℝ) * δ = base + (idx : ℝ) * δ := by
        have hcast : ((2 ^ rest.length : Nat) : ℝ) + (idx' : ℝ) = (idx : ℝ) := by
          dsimp only [idx']; rw [← Nat.cast_add, Nat.add_sub_of_le hge]
        rw [← hcast]; ring
      simpa only [hslice, hangle] using ih

/-- Machine-checked accuracy of all `2,048` entries in `cosSinTab2048Q` (`≤ 1 / Q48R`). -/
theorem cosSinTab2048Q_spec {idx : Nat} (hidx : idx < 2048) :
    let entry := Nat.land (Nat.shiftRight cosSinTab2048Q (Nat.shiftLeft idx 7)) MASK128
    |((Nat.land entry MASK64 : Nat) : ℝ) / Q48R - Real.cos ((idx : ℝ) * (Real.pi / 4096))| ≤ 1 / Q48R ∧
    |((Nat.shiftRight entry 64 : Nat) : ℝ) / Q48R - Real.sin ((idx : ℝ) * (Real.pi / 4096))| ≤ 1 / Q48R := by
  have hok := checkCSTab2048Q_ok
  unfold checkCSTab2048Q checkCSTab2048QOf at hok
  have hstepF : (halfPiF.divPow2 11).Encloses (Real.pi / 4096) := by
    have h := F128.divPow2_encloses 11 halfPiF_encloses
    have heq : Real.pi / 2 / ((2 ^ 11 : Nat) : ℝ) = Real.pi / 4096 := by push_cast; ring
    rwa [heq] at h
  cases hcs : cosSin128 (halfPiF.divPow2 11) with
  | none => rw [hcs] at hok; cases hok
  | some step0 =>
    rw [hcs] at hok; dsimp only at hok
    have hs0 := cosSin128_encloses hstepF hcs
    have hpow := mkStepPowers_spec (Real.pi / 4096) 11 0 step0 []
      (by simpa using hs0) rfl (fun i hi => by simp at hi)
    have hcur0 : (F128.ofInt 1).Encloses (Real.cos 0) ∧ F128.zero.Encloses (Real.sin 0) := by
      rw [Real.cos_zero, Real.sin_zero]; exact ⟨by simpa using F128.ofInt_encloses 1, F128.zero_encloses⟩
    have hlen : (mkStepPowers 11 step0 []).length = 11 := by simpa using hpow.1
    have htree := checkCSTabTree_sound (Real.pi / 4096) (mkStepPowers 11 step0 []) cosSinTab2048Q
      (F128.ofInt 1, F128.zero) 0 hcur0 (by simpa [hlen] using hpow.2)
      (by simpa [hlen] using hok) idx (by rw [hlen]; exact hidx)
    simpa only [zero_add] using htree

/-- Machine-checked accuracy of all `256` entries in `cosSinTab256` (`≤ 1 / Q48R`). -/
theorem cosSinTab256_spec {idx : Nat} (hidx : idx < 256) :
    let entry := Nat.land (Nat.shiftRight cosSinTab256 (Nat.shiftLeft idx 7)) MASK128
    |((Nat.land entry MASK64 : Nat) : ℝ) / Q48R - Real.cos ((idx : ℝ) * (Real.pi / 512))| ≤ 1 / Q48R ∧
    |((Nat.shiftRight entry 64 : Nat) : ℝ) / Q48R - Real.sin ((idx : ℝ) * (Real.pi / 512))| ≤ 1 / Q48R := by
  have hok := checkCSTab256_ok
  unfold checkCSTab256 checkCSTab256Of at hok
  have hstepF : (halfPiF.divPow2 8).Encloses (Real.pi / 512) := by
    have h := F128.divPow2_encloses 8 halfPiF_encloses
    have heq : Real.pi / 2 / ((2 ^ 8 : Nat) : ℝ) = Real.pi / 512 := by push_cast; ring
    rwa [heq] at h
  cases hcs : cosSin128 (halfPiF.divPow2 8) with
  | none => rw [hcs] at hok; cases hok
  | some step0 =>
    rw [hcs] at hok; dsimp only at hok
    have hs0 := cosSin128_encloses hstepF hcs
    have hpow := mkStepPowers_spec (Real.pi / 512) 8 0 step0 []
      (by simpa using hs0) rfl (fun i hi => by simp at hi)
    have hcur0 : (F128.ofInt 1).Encloses (Real.cos 0) ∧ F128.zero.Encloses (Real.sin 0) := by
      rw [Real.cos_zero, Real.sin_zero]; exact ⟨by simpa using F128.ofInt_encloses 1, F128.zero_encloses⟩
    have hlen : (mkStepPowers 8 step0 []).length = 8 := by simpa using hpow.1
    have htree := checkCSTabTree_sound (Real.pi / 512) (mkStepPowers 8 step0 []) cosSinTab256
      (F128.ofInt 1, F128.zero) 0 hcur0 (by simpa [hlen] using hpow.2)
      (by simpa [hlen] using hok) idx (by rw [hlen]; exact hidx)
    simpa only [zero_add] using htree

/-! ### 2. `cosSin2048Q` Linear Interpolation, `cosSinTurns48`, & 4-Quadrant `2`-Mul `re1` Soundness -/

private theorem twoPi48N_spec :
    |(twoPi48N : ℝ) / Q48R - 2 * Real.pi| ≤ 2 / Q48R := by
  have hsh := abs_nat_shiftRight_sub_le twoPi96N 48
  have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by
    rw [Nat.cast_pow, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat, Q48R_eq_pow48]
  rw [h48] at hsh
  have h1 : |(twoPi48N : ℝ) / Q48R - (twoPi96N : ℝ) / Q96R| ≤ 1 / Q48R := by
    have heq : (twoPi48N : ℝ) / Q48R - (twoPi96N : ℝ) / Q96R =
        ((twoPi48N : ℝ) - (twoPi96N : ℝ) / Q48R) / Q48R := by
      rw [Q96R_eq_Q48R_sq, sub_div, div_div]
    rw [heq, abs_div, abs_of_pos Q48R_pos]
    exact div_le_div_of_nonneg_right hsh Q48R_pos.le
  have h2 := verifiedQ96Consts.twoPi
  have hq : (1 : ℝ) / Q96R ≤ 1 / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
  linarith [abs_sub_le ((twoPi48N : ℝ) / Q48R) ((twoPi96N : ℝ) / Q96R) (2 * Real.pi)]

private theorem abs_one_sub_cos_le_half_sq (r : ℝ) : |1 - Real.cos r| ≤ r ^ 2 / 2 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := r)
  have h1 : 0 ≤ 1 - Real.cos r := sub_nonneg.mpr (Real.cos_le_one r)
  rw [abs_of_nonneg h1]; linarith

private theorem abs_sin_sub_self_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 1000) :
    |Real.sin r - r| ≤ r ^ 3 / 6 + 2 / Q48R := by
  have h5 := sin_deg5_err hr0 (hr1.trans (by norm_num))
  have hr5 : r ^ 5 / 120 ≤ 1 / Q48R := by
    have hp : r ^ 5 ≤ (1 / 1000 : ℝ) ^ 5 := pow_le_pow_left₀ hr0 hr1 5
    have hq : (1 / 1000 : ℝ) ^ 5 / 120 ≤ 1 / Q48R := by unfold Q48R Q48; norm_num
    linarith
  have hsp : Real.sin r - r = (Real.sin r - (r - r ^ 3 / 6 + r ^ 5 / 120)) + (r ^ 5 / 120 - r ^ 3 / 6) := by ring
  rw [hsp]
  have h2 : |r ^ 5 / 120 - r ^ 3 / 6| ≤ r ^ 3 / 6 + r ^ 5 / 120 := by
    have : 0 ≤ r ^ 3 / 6 := by positivity
    have : 0 ≤ r ^ 5 / 120 := by positivity
    rw [abs_le]; constructor <;> linarith
  linarith [abs_add_le (Real.sin r - (r - r ^ 3 / 6 + r ^ 5 / 120)) (r ^ 5 / 120 - r ^ 3 / 6)]

private theorem abs_nat_sub_div_le_of_nonneg {a b : Nat} {x : ℝ} (hx : 0 ≤ x) :
    |((Nat.sub a b : Nat) : ℝ) / Q48R - x| ≤ |((a : ℝ) - (b : ℝ)) / Q48R - x| := by
  by_cases h : b ≤ a
  · rw [nat_sub_eq, Nat.cast_sub h]
  · have h0 : Nat.sub a b = 0 := by rw [nat_sub_eq]; omega
    have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast (show a < b by omega)
    have hneg : ((a : ℝ) - (b : ℝ)) / Q48R < 0 := div_neg_of_neg_of_pos (by linarith) Q48R_pos
    rw [h0, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg hx, abs_of_neg (by linarith)]
    linarith

private theorem cosSin2048Q_lin_combine {tabRe tabIm r48 : Nat} {φ0 rEx : ℝ}
    (htabC : |(tabRe : ℝ) / Q48R - Real.cos φ0| ≤ 1 / Q48R)
    (htabS : |(tabIm : ℝ) / Q48R - Real.sin φ0| ≤ 1 / Q48R)
    (hr48Err : |(r48 : ℝ) / Q48R - rEx| ≤ 3 / Q48R)
    (hrEx0 : 0 ≤ rEx) (hrExLt : rEx ≤ 3.15 / 4096) (hcosNn : 0 ≤ Real.cos (φ0 + rEx)) :
    let c := Nat.sub tabRe (Nat.shiftRight (Nat.mul tabIm r48) 48)
    let s := Nat.add tabIm (Nat.shiftRight (Nat.mul tabRe r48) 48)
    |(c : ℝ) / Q48R - Real.cos (φ0 + rEx)| ≤ ((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R ∧
    |(s : ℝ) / Q48R - Real.sin (φ0 + rEx)| ≤ ((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R ∧
    c ≤ 2 * Q48 ∧ s ≤ 2 * Q48 := by
  intro c s
  have hrEx1000 : rEx ≤ 1 / 1000 := hrExLt.trans (by norm_num)
  have hr48Le : (r48 : ℝ) / Q48R ≤ 1 / 1000 := by
    have hq3 : (3 : ℝ) / Q48R ≤ 0.0001 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    linarith [(abs_le.mp hr48Err).2, hrExLt]
  have hmulS : |((Nat.shiftRight (Nat.mul tabIm r48) 48 : Nat) : ℝ) / Q48R -
      ((tabIm : ℝ) / Q48R) * ((r48 : ℝ) / Q48R)| ≤ 1 / Q48R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul tabIm r48) 48
    have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by rw [Nat.cast_pow, Nat.cast_ofNat, Q48R_eq_pow48]
    rw [h48] at hsh
    have heq : ((Nat.shiftRight (Nat.mul tabIm r48) 48 : Nat) : ℝ) / Q48R - ((tabIm : ℝ) / Q48R) * ((r48 : ℝ) / Q48R) =
        (((Nat.shiftRight (Nat.mul tabIm r48) 48 : Nat) : ℝ) - ((Nat.mul tabIm r48 : Nat) : ℝ) / Q48R) / Q48R := by
      rw [nat_mul_eq, Nat.cast_mul]; ring
    rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hsh Q48R_pos.le
  have hmulC : |((Nat.shiftRight (Nat.mul tabRe r48) 48 : Nat) : ℝ) / Q48R -
      ((tabRe : ℝ) / Q48R) * ((r48 : ℝ) / Q48R)| ≤ 1 / Q48R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul tabRe r48) 48
    have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by rw [Nat.cast_pow, Nat.cast_ofNat, Q48R_eq_pow48]
    rw [h48] at hsh
    have heq : ((Nat.shiftRight (Nat.mul tabRe r48) 48 : Nat) : ℝ) / Q48R - ((tabRe : ℝ) / Q48R) * ((r48 : ℝ) / Q48R) =
        (((Nat.shiftRight (Nat.mul tabRe r48) 48 : Nat) : ℝ) - ((Nat.mul tabRe r48 : Nat) : ℝ) / Q48R) / Q48R := by
      rw [nat_mul_eq, Nat.cast_mul]; ring
    rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hsh Q48R_pos.le
  have hcosR : |1 - Real.cos rEx| ≤ (3.15 / 4096) ^ 2 / 2 :=
    (abs_one_sub_cos_le_half_sq rEx).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hrEx0 hrExLt 2) (by norm_num))
  have hsinR : |Real.sin rEx - rEx| ≤ (1 / 1000 : ℝ) ^ 3 / 6 + 2 / Q48R :=
    (abs_sin_sub_self_le hrEx0 hrEx1000).trans (add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ hrEx0 hrEx1000 3) (by norm_num)) le_rfl)
  have hnumB : (3.15 / 4096 : ℝ) ^ 2 / 2 + (1 / 1000 : ℝ) ^ 3 / 6 + 10 / Q48R ≤
      ((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R := by
    unfold Q48R Q48; norm_num
  have hcErr : |(c : ℝ) / Q48R - Real.cos (φ0 + rEx)| ≤ ((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R := by
    refine (abs_nat_sub_div_le_of_nonneg hcosNn).trans ?_
    rw [Real.cos_add]
    have hsp : ((tabRe : ℝ) - ((Nat.shiftRight (Nat.mul tabIm r48) 48 : Nat) : ℝ)) / Q48R -
        (Real.cos φ0 * Real.cos rEx - Real.sin φ0 * Real.sin rEx) =
        ((tabRe : ℝ) / Q48R - Real.cos φ0) + Real.cos φ0 * (1 - Real.cos rEx) -
        (((Nat.shiftRight (Nat.mul tabIm r48) 48 : Nat) : ℝ) / Q48R - ((tabIm : ℝ) / Q48R) * ((r48 : ℝ) / Q48R)) -
        ((tabIm : ℝ) / Q48R - Real.sin φ0) * ((r48 : ℝ) / Q48R) -
        Real.sin φ0 * ((r48 : ℝ) / Q48R - rEx) +
        Real.sin φ0 * (Real.sin rEx - rEx) := by ring
    rw [hsp]
    have hA : |Real.cos φ0 * (1 - Real.cos rEx)| ≤ (3.15 / 4096) ^ 2 / 2 := by
      rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_le_one φ0) hcosR (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hB : |((tabIm : ℝ) / Q48R - Real.sin φ0) * ((r48 : ℝ) / Q48R)| ≤ 1 / Q48R := by
      have hr0 : (0 : ℝ) ≤ (r48 : ℝ) / Q48R := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
      rw [abs_mul, abs_of_nonneg hr0]
      exact (mul_le_mul htabS (hr48Le.trans (by norm_num : (1 / 1000 : ℝ) ≤ 1)) hr0
        (div_nonneg zero_le_one Q48R_pos.le)).trans (by rw [mul_one])
    have hC : |Real.sin φ0 * ((r48 : ℝ) / Q48R - rEx)| ≤ 3 / Q48R := by
      rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one φ0) hr48Err (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hD : |Real.sin φ0 * (Real.sin rEx - rEx)| ≤ (1 / 1000 : ℝ) ^ 3 / 6 + 2 / Q48R := by
      rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one φ0) hsinR (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    refine ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) hmulS)) hB)) hC)) hD)).trans ?_
    linarith
  have hsErr : |(s : ℝ) / Q48R - Real.sin (φ0 + rEx)| ≤ ((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R := by
    rw [Real.sin_add]
    have hsp : (s : ℝ) / Q48R - (Real.sin φ0 * Real.cos rEx + Real.cos φ0 * Real.sin rEx) =
        ((tabIm : ℝ) / Q48R - Real.sin φ0) + Real.sin φ0 * (1 - Real.cos rEx) +
        (((Nat.shiftRight (Nat.mul tabRe r48) 48 : Nat) : ℝ) / Q48R - ((tabRe : ℝ) / Q48R) * ((r48 : ℝ) / Q48R)) +
        ((tabRe : ℝ) / Q48R - Real.cos φ0) * ((r48 : ℝ) / Q48R) +
        Real.cos φ0 * ((r48 : ℝ) / Q48R - rEx) -
        Real.cos φ0 * (Real.sin rEx - rEx) := by
      dsimp only [s]; rw [nat_add_eq, Nat.cast_add]; ring
    rw [hsp]
    have hA : |Real.sin φ0 * (1 - Real.cos rEx)| ≤ (3.15 / 4096) ^ 2 / 2 := by
      rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one φ0) hcosR (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hB : |((tabRe : ℝ) / Q48R - Real.cos φ0) * ((r48 : ℝ) / Q48R)| ≤ 1 / Q48R := by
      have hr0 : (0 : ℝ) ≤ (r48 : ℝ) / Q48R := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
      rw [abs_mul, abs_of_nonneg hr0]
      exact (mul_le_mul htabC (hr48Le.trans (by norm_num : (1 / 1000 : ℝ) ≤ 1)) hr0
        (div_nonneg zero_le_one Q48R_pos.le)).trans (by rw [mul_one])
    have hC : |Real.cos φ0 * ((r48 : ℝ) / Q48R - rEx)| ≤ 3 / Q48R := by
      rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_le_one φ0) hr48Err (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hD : |Real.cos φ0 * (Real.sin rEx - rEx)| ≤ (1 / 1000 : ℝ) ^ 3 / 6 + 2 / Q48R := by
      rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_le_one φ0) hsinR (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    refine ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hmulC)) hB)) hC)) hD)).trans ?_
    linarith
  have hsmall : (((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R) ≤ 1 := by unfold Q48R Q48; norm_num
  have hcLe : c ≤ 2 * Q48 := by
    have hR : (c : ℝ) ≤ ((2 * Q48 : Nat) : ℝ) := by
      have h1 : (c : ℝ) / Q48R ≤ 2 := by linarith [(abs_le.mp hcErr).2, Real.cos_le_one (φ0 + rEx)]
      have h2 := (div_le_iff₀ Q48R_pos).mp h1
      rw [Nat.cast_mul, Nat.cast_ofNat]; unfold Q48R at h2; linarith
    exact Nat.cast_le.mp hR
  have hsLe : s ≤ 2 * Q48 := by
    have hR : (s : ℝ) ≤ ((2 * Q48 : Nat) : ℝ) := by
      have h1 : (s : ℝ) / Q48R ≤ 2 := by linarith [(abs_le.mp hsErr).2, Real.sin_le_one (φ0 + rEx)]
      have h2 := (div_le_iff₀ Q48R_pos).mp h1
      rw [Nat.cast_mul, Nat.cast_ofNat]; unfold Q48R at h2; linarith
    exact Nat.cast_le.mp hR
  exact ⟨hcErr, hsErr, hcLe, hsLe⟩

/-- Soundness of the `2048`-entry quarter-circle LUT + 1-term unsigned linear interpolation
    (including `Nat.sub` clamping at `idx = 2047`) used in `checkOneSampleV53`. -/
theorem cosSin2048Q_lin_spec {turns96 : Nat} (ht : turns96 < 2 ^ 96) :
    let quad := Nat.shiftRight turns96 94
    let idx := Nat.land (Nat.shiftRight turns96 83) 2047
    let f48 := Nat.land (Nat.shiftRight turns96 35) MASK48
    let r48 := Nat.shiftRight (Nat.mul f48 twoPi48N) 61
    let entry := Nat.land (Nat.shiftRight cosSinTab2048Q (Nat.shiftLeft idx 7)) MASK128
    let tabRe := Nat.land entry MASK64
    let tabIm := Nat.shiftRight entry 64
    let c := Nat.sub tabRe (Nat.shiftRight (Nat.mul tabIm r48) 48)
    let s := Nat.add tabIm (Nat.shiftRight (Nat.mul tabRe r48) 48)
    let φq := 2 * Real.pi * ((turns96 : ℝ) / Q96R) - (quad : ℝ) * (Real.pi / 2)
    quad < 4 ∧
    |(c : ℝ) / Q48R - Real.cos φq| ≤ ((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R ∧
    |(s : ℝ) / Q48R - Real.sin φq| ≤ ((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R ∧
    c ≤ 2 * Q48 ∧ s ≤ 2 * Q48 := by
  intro quad idx f48 r48 entry tabRe tabIm c s φq
  have hquadEq : quad = turns96 / 2 ^ 94 := by dsimp only [quad]; rw [nat_shiftRight_div]
  have hquadLt : quad < 4 := by rw [hquadEq]; omega
  have hidxEq : idx = (turns96 / 2 ^ 83) % 2048 := by
    dsimp only [idx]; rw [nat_shiftRight_div, show (2047 : Nat) = 2 ^ 11 - 1 by decide, nat_land_mask]; rfl
  have hidxLt : idx < 2048 := by rw [hidxEq]; exact Nat.mod_lt _ (by decide)
  have hf48Eq : f48 = (turns96 / 2 ^ 35) % 2 ^ 48 := by
    dsimp only [f48]; rw [nat_shiftRight_div]
    have hm : MASK48 = 2 ^ 48 - 1 := by decide
    rw [hm, nat_land_mask]
  have hf48Lt : f48 < 2 ^ 48 := by rw [hf48Eq]; exact Nat.mod_lt _ (by positivity)
  set lo35 := turns96 % 2 ^ 35
  have hlo35Lt : lo35 < 2 ^ 35 := Nat.mod_lt _ (by positivity)
  have hdecomp : turns96 = quad * 2 ^ 94 + idx * 2 ^ 83 + f48 * 2 ^ 35 + lo35 := by
    have h1 := Nat.div_add_mod turns96 (2 ^ 35)
    have h2 := Nat.div_add_mod (turns96 / 2 ^ 35) (2 ^ 48)
    have h3 := Nat.div_add_mod (turns96 / 2 ^ 83) 2048
    have hd1 : (turns96 / 2 ^ 35) / 2 ^ 48 = turns96 / 2 ^ 83 := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    have hd2 : (turns96 / 2 ^ 83) / 2048 = turns96 / 2 ^ 94 := by
      rw [show (2048 : Nat) = 2 ^ 11 by decide, Nat.div_div_eq_div_mul, ← pow_add]
    rw [hquadEq, hidxEq, hf48Eq]; dsimp only [lo35]
    omega
  set φ0 : ℝ := (idx : ℝ) * (Real.pi / 4096)
  set rEx : ℝ := 2 * Real.pi * (((f48 * 2 ^ 35 + lo35 : Nat) : ℝ) / Q96R)
  have hφqEq : φq = φ0 + rEx := by
    dsimp only [φq, φ0, rEx]
    have hN : turns96 = quad * 2 ^ 94 + idx * 2 ^ 83 + (f48 * 2 ^ 35 + lo35) := by
      rw [hdecomp, Nat.add_assoc]
    have hR : (turns96 : ℝ) = (quad : ℝ) * (2 : ℝ) ^ 94 + (idx : ℝ) * (2 : ℝ) ^ 83 +
        ((f48 * 2 ^ 35 + lo35 : Nat) : ℝ) := by
      rw [hN, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [hR, Q96R_eq_pow96]; ring
  have hpiLt : Real.pi < 3.15 := Real.pi_lt_d2
  have hrEx0 : 0 ≤ rEx := by dsimp only [rEx]; exact mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le)
  have hrExLt : rEx ≤ 3.15 / 4096 := by
    dsimp only [rEx]
    have hltN : f48 * 2 ^ 35 + lo35 ≤ 2 ^ 83 := by omega
    have hlt : ((f48 * 2 ^ 35 + lo35 : Nat) : ℝ) ≤ (2 : ℝ) ^ 83 := by
      calc ((f48 * 2 ^ 35 + lo35 : Nat) : ℝ) ≤ ((2 ^ 83 : Nat) : ℝ) := Nat.cast_le.mpr hltN
        _ = (2 : ℝ) ^ 83 := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [Q96R_eq_pow96]
    have h1 : ((f48 * 2 ^ 35 + lo35 : Nat) : ℝ) / (2 : ℝ) ^ 96 ≤ (2 : ℝ) ^ 83 / (2 : ℝ) ^ 96 :=
      div_le_div_of_nonneg_right hlt (by positivity)
    have h2 : 2 * Real.pi * ((2 : ℝ) ^ 83 / (2 : ℝ) ^ 96) = Real.pi / 4096 := by norm_num; ring
    have h3 : 2 * Real.pi * (((f48 * 2 ^ 35 + lo35 : Nat) : ℝ) / (2 : ℝ) ^ 96) ≤ Real.pi / 4096 := by
      rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hφqMem : φq ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧ 0 ≤ φq ∧ φq ≤ Real.pi := by
    have hlt94 : idx * 2 ^ 83 + f48 * 2 ^ 35 + lo35 < 2 ^ 94 := by omega
    have hφq0 : 0 ≤ φq := by rw [hφqEq]; exact add_nonneg (by positivity) hrEx0
    have hφqHi : φq ≤ Real.pi / 2 := by
      dsimp only [φq]
      have hsub : (turns96 : ℝ) - (quad : ℝ) * (2 : ℝ) ^ 94 ≤ (2 : ℝ) ^ 94 := by
        have : turns96 - quad * 2 ^ 94 ≤ 2 ^ 94 := by omega
        have hle : quad * 2 ^ 94 ≤ turns96 := by omega
        have hc : ((turns96 - quad * 2 ^ 94 : Nat) : ℝ) = (turns96 : ℝ) - (quad : ℝ) * (2 : ℝ) ^ 94 := by
          rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [← hc]
        calc ((turns96 - quad * 2 ^ 94 : Nat) : ℝ) ≤ ((2 ^ 94 : Nat) : ℝ) := Nat.cast_le.mpr this
          _ = (2 : ℝ) ^ 94 := by rw [Nat.cast_pow, Nat.cast_ofNat]
      rw [Q96R_eq_pow96]
      have heq : 2 * Real.pi * ((turns96 : ℝ) / (2 : ℝ) ^ 96) - (quad : ℝ) * (Real.pi / 2) =
          2 * Real.pi * (((turns96 : ℝ) - (quad : ℝ) * (2 : ℝ) ^ 94) / (2 : ℝ) ^ 96) := by ring
      rw [heq]
      have h1 : ((turns96 : ℝ) - (quad : ℝ) * (2 : ℝ) ^ 94) / (2 : ℝ) ^ 96 ≤ (2 : ℝ) ^ 94 / (2 : ℝ) ^ 96 :=
        div_le_div_of_nonneg_right hsub (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith [show 2 * Real.pi * ((2 : ℝ) ^ 94 / (2 : ℝ) ^ 96) = Real.pi / 2 by ring]
    exact ⟨⟨by linarith [Real.pi_pos], hφqHi⟩, hφq0, by linarith [Real.pi_pos]⟩
  have hcosNn : 0 ≤ Real.cos φq := Real.cos_nonneg_of_mem_Icc hφqMem.1
  have hr48Err : |(r48 : ℝ) / Q48R - rEx| ≤ 3 / Q48R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul f48 twoPi48N) 61
    have h1 : |(r48 : ℝ) / Q48R - ((f48 : ℝ) / (2 : ℝ) ^ 61) * ((twoPi48N : ℝ) / Q48R)| ≤ 1 / Q48R := by
      have heq : (r48 : ℝ) / Q48R - ((f48 : ℝ) / (2 : ℝ) ^ 61) * ((twoPi48N : ℝ) / Q48R) =
          ((r48 : ℝ) - ((Nat.mul f48 twoPi48N : Nat) : ℝ) / ((2 ^ 61 : Nat) : ℝ)) / Q48R := by
        rw [nat_mul_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
      rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hsh Q48R_pos.le
    have h2 : |((f48 : ℝ) / (2 : ℝ) ^ 61) * ((twoPi48N : ℝ) / Q48R) - 2 * Real.pi * ((f48 : ℝ) / (2 : ℝ) ^ 61)| ≤ 1 / Q48R := by
      have heq : ((f48 : ℝ) / (2 : ℝ) ^ 61) * ((twoPi48N : ℝ) / Q48R) - 2 * Real.pi * ((f48 : ℝ) / (2 : ℝ) ^ 61) =
          ((f48 : ℝ) / (2 : ℝ) ^ 61) * ((twoPi48N : ℝ) / Q48R - 2 * Real.pi) := by ring
      rw [heq, abs_mul, abs_of_nonneg (by positivity)]
      have hfLe : (f48 : ℝ) / (2 : ℝ) ^ 61 ≤ 1 / 2 := by
        have : (f48 : ℝ) ≤ (2 : ℝ) ^ 48 := by exact_mod_cast hf48Lt.le
        rw [div_le_iff₀ (by positivity)]; linarith [show (1 / 2 : ℝ) * (2 : ℝ) ^ 61 = (2 : ℝ) ^ 60 by norm_num,
          show (2 : ℝ) ^ 48 ≤ (2 : ℝ) ^ 60 by norm_num]
      calc _ ≤ (1 / 2) * (2 / Q48R) := mul_le_mul hfLe twoPi48N_spec (abs_nonneg _) (by norm_num)
        _ = 1 / Q48R := by ring
    have h3 : |2 * Real.pi * ((f48 : ℝ) / (2 : ℝ) ^ 61) - rEx| ≤ 1 / Q48R := by
      have heq : 2 * Real.pi * ((f48 : ℝ) / (2 : ℝ) ^ 61) - rEx =
          -(2 * Real.pi * ((lo35 : ℝ) / Q96R)) := by
        dsimp only [rEx]; rw [Q96R_eq_pow96, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
      rw [heq, abs_neg, abs_of_nonneg (by positivity)]
      have hlo : (lo35 : ℝ) ≤ (2 : ℝ) ^ 35 := by exact_mod_cast hlo35Lt.le
      calc 2 * Real.pi * ((lo35 : ℝ) / Q96R)
          ≤ 2 * 3.15 * ((2 : ℝ) ^ 35 / Q96R) :=
            mul_le_mul (by linarith) (div_le_div_of_nonneg_right hlo Q96R_pos.le) (by positivity) (by norm_num)
        _ = (6.3 * (2 : ℝ) ^ 35) / Q96R := by ring
        _ ≤ 1 / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    have ht1 := abs_sub_le ((r48 : ℝ) / Q48R) (((f48 : ℝ) / (2 : ℝ) ^ 61) * ((twoPi48N : ℝ) / Q48R)) (2 * Real.pi * ((f48 : ℝ) / (2 : ℝ) ^ 61))
    have ht2 := abs_sub_le ((r48 : ℝ) / Q48R) (2 * Real.pi * ((f48 : ℝ) / (2 : ℝ) ^ 61)) rEx
    linarith
  have htab := cosSinTab2048Q_spec hidxLt
  have hcosNn' : 0 ≤ Real.cos (φ0 + rEx) := hφqEq ▸ hcosNn
  have ⟨hcErr, hsErr, hcLe, hsLe⟩ :=
    cosSin2048Q_lin_combine htab.1 htab.2 hr48Err hrEx0 hrExLt hcosNn'
  rw [← hφqEq] at hcErr hsErr
  exact ⟨hquadLt, hcErr, hsErr, hcLe, hsLe⟩

/-- Parameterized helper avoiding `Nat.add _ VB_Q48` kernel `whnf` unrolling during `match` reduction. -/
private def v53Re1Aux (vbq quad rawRe rawIm c s : Nat) : Nat :=
  match quad with
  | 0 => Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.mul rawRe c) (Nat.shiftLeft s 58)) vbq)
                                 (Nat.add (Nat.mul rawIm s) (Nat.shiftLeft c 58))) 48
  | 1 => Nat.shiftRight (Nat.sub (Nat.add (Nat.shiftLeft (Nat.add s c) 58) vbq)
                                 (Nat.add (Nat.mul rawRe s) (Nat.mul rawIm c))) 48
  | 2 => Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.mul rawIm s) (Nat.shiftLeft c 58)) vbq)
                                 (Nat.add (Nat.mul rawRe c) (Nat.shiftLeft s 58))) 48
  | _ => Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.mul rawRe s) (Nat.mul rawIm c)) vbq)
                                 (Nat.shiftLeft (Nat.add s c) 58)) 48

private theorem v53Re1Aux_0 (vbq rawRe rawIm c s : Nat) :
    v53Re1Aux vbq 0 rawRe rawIm c s =
      Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.mul rawRe c) (Nat.shiftLeft s 58)) vbq)
                              (Nat.add (Nat.mul rawIm s) (Nat.shiftLeft c 58))) 48 := rfl

private theorem v53Re1Aux_1 (vbq rawRe rawIm c s : Nat) :
    v53Re1Aux vbq 1 rawRe rawIm c s =
      Nat.shiftRight (Nat.sub (Nat.add (Nat.shiftLeft (Nat.add s c) 58) vbq)
                              (Nat.add (Nat.mul rawRe s) (Nat.mul rawIm c))) 48 := rfl

private theorem v53Re1Aux_2 (vbq rawRe rawIm c s : Nat) :
    v53Re1Aux vbq 2 rawRe rawIm c s =
      Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.mul rawIm s) (Nat.shiftLeft c 58)) vbq)
                              (Nat.add (Nat.mul rawRe c) (Nat.shiftLeft s 58))) 48 := rfl

private theorem v53Re1Aux_3 (vbq rawRe rawIm c s : Nat) :
    v53Re1Aux vbq 3 rawRe rawIm c s =
      Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.mul rawRe s) (Nat.mul rawIm c)) vbq)
                              (Nat.shiftLeft (Nat.add s c) 58)) 48 := rfl

/-- Helper matching the 4-quadrant `2`-mul `re1` expression in `checkOneSampleV53`. -/
def v53Re1 (quad rawRe rawIm c s : Nat) : Nat :=
  v53Re1Aux VB_Q48 quad rawRe rawIm c s

private theorem v53_re1_div48_step {lhs rhs : Nat} {signedProd : Int}
    (hid : (lhs : Int) - (rhs : Int) = signedProd + (VB : Int) * (Q48 : Int))
    (habs : |(signedProd : ℝ) / (Q48R * Q48R)| ≤ 1020) :
    |((((Nat.shiftRight (Nat.sub lhs rhs) 48 : Nat) : Int) - (VB : Int) : Int) : ℝ) / Q48R -
      (signedProd : ℝ) / (Q48R * Q48R)| ≤ 1 / Q48R := by
  have hVB : (VB : ℝ) = 1024 * Q48R := by unfold VB Q48R Q48; norm_num
  have hnonneg : (0 : ℝ) ≤ (signedProd : ℝ) + (VB : ℝ) * Q48R := by
    have h1 := (abs_le.mp habs).1
    have h2 : -(1020 * (Q48R * Q48R)) ≤ (signedProd : ℝ) := by
      have := (le_div_iff₀ (mul_pos Q48R_pos Q48R_pos)).mp h1; linarith
    have h3 : (VB : ℝ) * Q48R = 1024 * (Q48R * Q48R) := by rw [hVB]; ring
    nlinarith [mul_pos Q48R_pos Q48R_pos]
  have hle : rhs ≤ lhs := by
    have hI : (0 : Int) ≤ (lhs : Int) - (rhs : Int) := by
      have hR : (0 : ℝ) ≤ ((lhs : Int) - (rhs : Int) : ℝ) := by
        have hc : (((lhs : Int) - (rhs : Int) : Int) : ℝ) = (signedProd : ℝ) + (VB : ℝ) * Q48R := by
          rw [hid, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
        rw [Int.cast_sub] at hc; linarith
      exact_mod_cast hR
    omega
  have hsubR : ((Nat.sub lhs rhs : Nat) : ℝ) = (signedProd : ℝ) + (VB : ℝ) * Q48R := by
    rw [nat_sub_eq, Nat.cast_sub hle]
    have hc : (((lhs : Int) - (rhs : Int) : Int) : ℝ) = (signedProd : ℝ) + (VB : ℝ) * Q48R := by
      rw [hid, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hc; exact hc
  have hsh := abs_nat_shiftRight_sub_le (Nat.sub lhs rhs) 48
  have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by rw [Nat.cast_pow, Nat.cast_ofNat, Q48R_eq_pow48]
  rw [h48, hsubR] at hsh
  have heq : ((((Nat.shiftRight (Nat.sub lhs rhs) 48 : Nat) : Int) - (VB : Int) : Int) : ℝ) / Q48R -
      (signedProd : ℝ) / (Q48R * Q48R) =
      (((Nat.shiftRight (Nat.sub lhs rhs) 48 : Nat) : ℝ) - ((signedProd : ℝ) + (VB : ℝ) * Q48R) / Q48R) / Q48R := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    have hqne : Q48R ≠ 0 := Q48R_pos.ne'
    field_simp [hqne]; ring
  rw [heq, abs_div, abs_of_pos Q48R_pos]
  exact div_le_div_of_nonneg_right hsh Q48R_pos.le

/-- End-to-end soundness of the 4-quadrant `2`-mul `re1` evaluation in `checkOneSampleV53`,
    parameterized cleanly over `(quad, c, s)` so the kernel never unfolds `cosSinTab2048Q`. -/
theorem quad_re1_v53_approx {quad rawRe rawIm c s : Nat} {φq : ℝ}
    (hquadLt : quad < 4)
    (hcErr : |(c : ℝ) / Q48R - Real.cos φq| ≤ ((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R)
    (hsErr : |(s : ℝ) / Q48R - Real.sin φq| ≤ ((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R)
    (hnorm : ‖(⟨(((rawRe : Int) - (VB : Int)) : ℝ) / Q48R,
               (((rawIm : Int) - (VB : Int)) : ℝ) / Q48R⟩ : ℂ)‖ ≤ 900) :
    let re1 := v53Re1 quad rawRe rawIm c s
    let rawC : ℂ := ⟨(((rawRe : Int) - (VB : Int)) : ℝ) / Q48R,
                     (((rawIm : Int) - (VB : Int)) : ℝ) / Q48R⟩
    let θ := φq + (quad : ℝ) * (Real.pi / 2)
    |(((re1 : Int) - (VB : Int) : Int) : ℝ) / Q48R - (expI θ * rawC).re| ≤
      (|rawC.re| + |rawC.im|) * (((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R) + 1 / Q48R := by
  intro re1 rawC θ
  set a : Int := (rawRe : Int) - (VB : Int)
  set b : Int := (rawIm : Int) - (VB : Int)
  have haRaw : (rawRe : Int) = (VB : Int) + a := by omega
  have hbRaw : (rawIm : Int) = (VB : Int) + b := by omega
  have haRe : rawC.re = (a : ℝ) / Q48R := by simp [rawC, a]
  have hbIm : rawC.im = (b : ℝ) / Q48R := by simp [rawC, b]
  have hreLe : |rawC.re| ≤ 900 := (Complex.abs_re_le_norm rawC).trans hnorm
  have himLe : |rawC.im| ≤ 900 := (Complex.abs_im_le_norm rawC).trans hnorm
  have hepsSmall : ((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R ≤ 1 / 1000 := by unfold Q48R Q48; norm_num
  have hθRe : (expI θ * rawC).re = Real.cos θ * rawC.re - Real.sin θ * rawC.im := by
    rw [Complex.mul_re, expI_re, expI_im]
  have hθEq : θ = φq + (quad : ℝ) * (Real.pi / 2) := rfl
  have hRotLe : ∀ α : ℝ, |(expI α * rawC).re| ≤ 900 := fun α => by
    calc |(expI α * rawC).re| ≤ ‖expI α * rawC‖ := Complex.abs_re_le_norm _
      _ = ‖rawC‖ := by rw [norm_mul, norm_expI, one_mul]
      _ ≤ 900 := hnorm
  have hdiffLe : ∀ (s1 s2 : ℝ), |s1| = 1 → |s2| = 1 →
      |(s1 * (a : ℝ) * (c : ℝ) + s2 * (b : ℝ) * (s : ℝ)) / (Q48R * Q48R) -
        (s1 * rawC.re * Real.cos φq + s2 * rawC.im * Real.sin φq)| ≤
        (|rawC.re| + |rawC.im|) * (((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R) := by
    intro s1 s2 hs1 hs2
    have hsp : (s1 * (a : ℝ) * (c : ℝ) + s2 * (b : ℝ) * (s : ℝ)) / (Q48R * Q48R) -
        (s1 * rawC.re * Real.cos φq + s2 * rawC.im * Real.sin φq) =
        s1 * rawC.re * ((c : ℝ) / Q48R - Real.cos φq) + s2 * rawC.im * ((s : ℝ) / Q48R - Real.sin φq) := by
      rw [haRe, hbIm]; ring
    rw [hsp]
    calc _ ≤ |s1 * rawC.re * ((c : ℝ) / Q48R - Real.cos φq)| + |s2 * rawC.im * ((s : ℝ) / Q48R - Real.sin φq)| :=
          abs_add_le _ _
      _ = |rawC.re| * |(c : ℝ) / Q48R - Real.cos φq| + |rawC.im| * |(s : ℝ) / Q48R - Real.sin φq| := by
          rw [abs_mul, abs_mul, hs1, one_mul, abs_mul, abs_mul, hs2, one_mul]
      _ ≤ |rawC.re| * (((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R) + |rawC.im| * (((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R) :=
          add_le_add (mul_le_mul_of_nonneg_left hcErr (abs_nonneg _)) (mul_le_mul_of_nonneg_left hsErr (abs_nonneg _))
      _ = _ := by ring
  have hdiffLe' : ∀ (s1 s2 : ℝ), |s1| = 1 → |s2| = 1 →
      |(s1 * (a : ℝ) * (s : ℝ) + s2 * (b : ℝ) * (c : ℝ)) / (Q48R * Q48R) -
        (s1 * rawC.re * Real.sin φq + s2 * rawC.im * Real.cos φq)| ≤
        (|rawC.re| + |rawC.im|) * (((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R) := by
    intro s1 s2 hs1 hs2
    have hsp : (s1 * (a : ℝ) * (s : ℝ) + s2 * (b : ℝ) * (c : ℝ)) / (Q48R * Q48R) -
        (s1 * rawC.re * Real.sin φq + s2 * rawC.im * Real.cos φq) =
        s1 * rawC.re * ((s : ℝ) / Q48R - Real.sin φq) + s2 * rawC.im * ((c : ℝ) / Q48R - Real.cos φq) := by
      rw [haRe, hbIm]; ring
    rw [hsp]
    calc _ ≤ |s1 * rawC.re * ((s : ℝ) / Q48R - Real.sin φq)| + |s2 * rawC.im * ((c : ℝ) / Q48R - Real.cos φq)| :=
          abs_add_le _ _
      _ = |rawC.re| * |(s : ℝ) / Q48R - Real.sin φq| + |rawC.im| * |(c : ℝ) / Q48R - Real.cos φq| := by
          rw [abs_mul, abs_mul, hs1, one_mul, abs_mul, abs_mul, hs2, one_mul]
      _ ≤ |rawC.re| * (((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R) + |rawC.im| * (((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R) :=
          add_le_add (mul_le_mul_of_nonneg_left hsErr (abs_nonneg _)) (mul_le_mul_of_nonneg_left hcErr (abs_nonneg _))
      _ = _ := by ring
  have hVB58 : ∀ x : Nat, ((Nat.shiftLeft x 58 : Nat) : Int) = (x : Int) * (VB : Int) := fun x => by
    rw [shift58_eq_mul_VB, Int.natCast_mul]
  have hVBQ : (VB_Q48 : Int) = (VB : Int) * (Q48 : Int) := by rw [VB_Q48_eq_mul, Int.natCast_mul]
  have hqLt : quad < 4 := hquadLt
  interval_cases hq : quad
  · -- quad = 0
    have hcos : Real.cos θ = Real.cos φq := by rw [hθEq]; simp
    have hsin : Real.sin θ = Real.sin φq := by rw [hθEq]; simp
    have hid : ((Nat.add (Nat.add (Nat.mul rawRe c) (Nat.shiftLeft s 58)) VB_Q48 : Nat) : Int) -
        ((Nat.add (Nat.mul rawIm s) (Nat.shiftLeft c 58) : Nat) : Int) =
        (a * (c : Int) - b * (s : Int)) + (VB : Int) * (Q48 : Int) := by
      simp only [nat_add_eq, nat_mul_eq, Int.natCast_add, Int.natCast_mul, hVB58, hVBQ, haRaw, hbRaw]
      exact quad0_re_exact a b c s
    have hd := hdiffLe 1 (-1) (by norm_num) (by norm_num)
    have hprodEq : (((a * (c : Int) - b * (s : Int) : Int) : ℝ)) / (Q48R * Q48R) =
        (1 * (a : ℝ) * (c : ℝ) + (-1) * (b : ℝ) * (s : ℝ)) / (Q48R * Q48R) := by push_cast; ring
    have hexEq : (expI θ * rawC).re = 1 * rawC.re * Real.cos φq + (-1) * rawC.im * Real.sin φq := by
      rw [hθRe, hcos, hsin]; ring
    rw [← hprodEq, ← hexEq] at hd
    have habs : |((a * (c : Int) - b * (s : Int) : Int) : ℝ) / (Q48R * Q48R)| ≤ 1020 := by
      have h1 := abs_sub_abs_le_abs_sub (((a * (c : Int) - b * (s : Int) : Int) : ℝ) / (Q48R * Q48R)) (expI θ * rawC).re
      have h2 := hRotLe θ
      have h3 : (|rawC.re| + |rawC.im|) * (((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R) ≤ 1800 * (1 / 1000) :=
        mul_le_mul (by linarith only [hreLe, himLe]) hepsSmall (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) (by norm_num)
      linarith only [h1, h2, h3, hd]
    have hstep := v53_re1_div48_step hid habs
    have hre1Def : re1 = Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.mul rawRe c) (Nat.shiftLeft s 58)) VB_Q48)
        (Nat.add (Nat.mul rawIm s) (Nat.shiftLeft c 58))) 48 := by
      dsimp only [re1]; rw [hq]; exact v53Re1Aux_0 VB_Q48 rawRe rawIm c s
    rw [← hre1Def] at hstep
    have htri := abs_sub_le ((((re1 : Int) - (VB : Int) : Int) : ℝ) / Q48R)
      (((a * (c : Int) - b * (s : Int) : Int) : ℝ) / (Q48R * Q48R)) (expI θ * rawC).re
    linarith only [hstep, hd, htri]
  · -- quad = 1
    have hcos : Real.cos θ = -Real.sin φq := by rw [hθEq]; simp [Real.cos_add_pi_div_two]
    have hsin : Real.sin θ = Real.cos φq := by rw [hθEq]; simp [Real.sin_add_pi_div_two]
    have hid : ((Nat.add (Nat.shiftLeft (Nat.add s c) 58) VB_Q48 : Nat) : Int) -
        ((Nat.add (Nat.mul rawRe s) (Nat.mul rawIm c) : Nat) : Int) =
        (-(a * (s : Int) + b * (c : Int))) + (VB : Int) * (Q48 : Int) := by
      simp only [nat_add_eq, nat_mul_eq, Int.natCast_add, Int.natCast_mul, hVB58, hVBQ, haRaw, hbRaw]
      exact quad1_re_exact a b c s
    have hd := hdiffLe' (-1) (-1) (by norm_num) (by norm_num)
    have hprodEq : (((-(a * (s : Int) + b * (c : Int)) : Int) : ℝ)) / (Q48R * Q48R) =
        ((-1) * (a : ℝ) * (s : ℝ) + (-1) * (b : ℝ) * (c : ℝ)) / (Q48R * Q48R) := by push_cast; ring
    have hexEq : (expI θ * rawC).re = (-1) * rawC.re * Real.sin φq + (-1) * rawC.im * Real.cos φq := by
      rw [hθRe, hcos, hsin]; ring
    rw [← hprodEq, ← hexEq] at hd
    have habs : |((-(a * (s : Int) + b * (c : Int)) : Int) : ℝ) / (Q48R * Q48R)| ≤ 1020 := by
      have h1 := abs_sub_abs_le_abs_sub (((-(a * (s : Int) + b * (c : Int)) : Int) : ℝ) / (Q48R * Q48R)) (expI θ * rawC).re
      have h2 := hRotLe θ
      have h3 : (|rawC.re| + |rawC.im|) * (((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R) ≤ 1800 * (1 / 1000) :=
        mul_le_mul (by linarith only [hreLe, himLe]) hepsSmall (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) (by norm_num)
      linarith only [h1, h2, h3, hd]
    have hstep := v53_re1_div48_step hid habs
    have hre1Def : re1 = Nat.shiftRight (Nat.sub (Nat.add (Nat.shiftLeft (Nat.add s c) 58) VB_Q48)
        (Nat.add (Nat.mul rawRe s) (Nat.mul rawIm c))) 48 := by
      dsimp only [re1]; rw [hq]; exact v53Re1Aux_1 VB_Q48 rawRe rawIm c s
    rw [← hre1Def] at hstep
    have htri := abs_sub_le ((((re1 : Int) - (VB : Int) : Int) : ℝ) / Q48R)
      (((-(a * (s : Int) + b * (c : Int)) : Int) : ℝ) / (Q48R * Q48R)) (expI θ * rawC).re
    linarith only [hstep, hd, htri]
  · -- quad = 2
    have hcos : Real.cos θ = -Real.cos φq := by
      rw [hθEq, show ((2 : Nat) : ℝ) * (Real.pi / 2) = Real.pi by norm_num; ring, Real.cos_add_pi]
    have hsin : Real.sin θ = -Real.sin φq := by
      rw [hθEq, show ((2 : Nat) : ℝ) * (Real.pi / 2) = Real.pi by norm_num; ring, Real.sin_add_pi]
    have hid : ((Nat.add (Nat.add (Nat.mul rawIm s) (Nat.shiftLeft c 58)) VB_Q48 : Nat) : Int) -
        ((Nat.add (Nat.mul rawRe c) (Nat.shiftLeft s 58) : Nat) : Int) =
        (b * (s : Int) - a * (c : Int)) + (VB : Int) * (Q48 : Int) := by
      simp only [nat_add_eq, nat_mul_eq, Int.natCast_add, Int.natCast_mul, hVB58, hVBQ, haRaw, hbRaw]
      exact quad2_re_exact a b c s
    have hd := hdiffLe (-1) 1 (by norm_num) (by norm_num)
    have hprodEq : (((b * (s : Int) - a * (c : Int) : Int) : ℝ)) / (Q48R * Q48R) =
        ((-1) * (a : ℝ) * (c : ℝ) + 1 * (b : ℝ) * (s : ℝ)) / (Q48R * Q48R) := by push_cast; ring
    have hexEq : (expI θ * rawC).re = (-1) * rawC.re * Real.cos φq + 1 * rawC.im * Real.sin φq := by
      rw [hθRe, hcos, hsin]; ring
    rw [← hprodEq, ← hexEq] at hd
    have habs : |((b * (s : Int) - a * (c : Int) : Int) : ℝ) / (Q48R * Q48R)| ≤ 1020 := by
      have h1 := abs_sub_abs_le_abs_sub (((b * (s : Int) - a * (c : Int) : Int) : ℝ) / (Q48R * Q48R)) (expI θ * rawC).re
      have h2 := hRotLe θ
      have h3 : (|rawC.re| + |rawC.im|) * (((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R) ≤ 1800 * (1 / 1000) :=
        mul_le_mul (by linarith only [hreLe, himLe]) hepsSmall (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) (by norm_num)
      linarith only [h1, h2, h3, hd]
    have hstep := v53_re1_div48_step hid habs
    have hre1Def : re1 = Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.mul rawIm s) (Nat.shiftLeft c 58)) VB_Q48)
        (Nat.add (Nat.mul rawRe c) (Nat.shiftLeft s 58))) 48 := by
      dsimp only [re1]; rw [hq]; exact v53Re1Aux_2 VB_Q48 rawRe rawIm c s
    rw [← hre1Def] at hstep
    have htri := abs_sub_le ((((re1 : Int) - (VB : Int) : Int) : ℝ) / Q48R)
      (((b * (s : Int) - a * (c : Int) : Int) : ℝ) / (Q48R * Q48R)) (expI θ * rawC).re
    linarith only [hstep, hd, htri]
  · -- quad = 3
    have hcos : Real.cos θ = Real.sin φq := by
      rw [hθEq, show φq + ((3 : Nat) : ℝ) * (Real.pi / 2) = (φq + Real.pi) + Real.pi / 2 by norm_num; ring,
        Real.cos_add_pi_div_two, Real.sin_add_pi, neg_neg]
    have hsin : Real.sin θ = -Real.cos φq := by
      rw [hθEq, show φq + ((3 : Nat) : ℝ) * (Real.pi / 2) = (φq + Real.pi) + Real.pi / 2 by norm_num; ring,
        Real.sin_add_pi_div_two, Real.cos_add_pi]
    have hid : ((Nat.add (Nat.add (Nat.mul rawRe s) (Nat.mul rawIm c)) VB_Q48 : Nat) : Int) -
        ((Nat.shiftLeft (Nat.add s c) 58 : Nat) : Int) =
        (a * (s : Int) + b * (c : Int)) + (VB : Int) * (Q48 : Int) := by
      simp only [nat_add_eq, nat_mul_eq, Int.natCast_add, Int.natCast_mul, hVB58, hVBQ, haRaw, hbRaw]
      exact quad3_re_exact a b c s
    have hd := hdiffLe' 1 1 (by norm_num) (by norm_num)
    have hprodEq : (((a * (s : Int) + b * (c : Int) : Int) : ℝ)) / (Q48R * Q48R) =
        (1 * (a : ℝ) * (s : ℝ) + 1 * (b : ℝ) * (c : ℝ)) / (Q48R * Q48R) := by push_cast; ring
    have hexEq : (expI θ * rawC).re = 1 * rawC.re * Real.sin φq + 1 * rawC.im * Real.cos φq := by
      rw [hθRe, hcos, hsin]; ring
    rw [← hprodEq, ← hexEq] at hd
    have habs : |((a * (s : Int) + b * (c : Int) : Int) : ℝ) / (Q48R * Q48R)| ≤ 1020 := by
      have h1 := abs_sub_abs_le_abs_sub (((a * (s : Int) + b * (c : Int) : Int) : ℝ) / (Q48R * Q48R)) (expI θ * rawC).re
      have h2 := hRotLe θ
      have h3 : (|rawC.re| + |rawC.im|) * (((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R) ≤ 1800 * (1 / 1000) :=
        mul_le_mul (by linarith only [hreLe, himLe]) hepsSmall (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) (by norm_num)
      linarith only [h1, h2, h3, hd]
    have hstep := v53_re1_div48_step hid habs
    have hre1Def : re1 = Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.mul rawRe s) (Nat.mul rawIm c)) VB_Q48)
        (Nat.shiftLeft (Nat.add s c) 58)) 48 := by
      dsimp only [re1]; rw [hq]; exact v53Re1Aux_3 VB_Q48 rawRe rawIm c s
    rw [← hre1Def] at hstep
    have htri := abs_sub_le ((((re1 : Int) - (VB : Int) : Int) : ℝ) / Q48R)
      (((a * (s : Int) + b * (c : Int) : Int) : ℝ) / (Q48R * Q48R)) (expI θ * rawC).re
    linarith only [hstep, hd, htri]

/-- Specialization of `quad_re1_v53_approx` to `turns96 < 2^96` and `cosSinTab2048Q`. -/
theorem quad_re1_v53_of_turns {turns96 rawRe rawIm : Nat} (ht : turns96 < 2 ^ 96)
    (hnorm : ‖(⟨(((rawRe : Int) - (VB : Int)) : ℝ) / Q48R,
               (((rawIm : Int) - (VB : Int)) : ℝ) / Q48R⟩ : ℂ)‖ ≤ 900) :
    let quad := Nat.shiftRight turns96 94
    let idx := Nat.land (Nat.shiftRight turns96 83) 2047
    let f48 := Nat.land (Nat.shiftRight turns96 35) MASK48
    let r48 := Nat.shiftRight (Nat.mul f48 twoPi48N) 61
    let entry := Nat.land (Nat.shiftRight cosSinTab2048Q (Nat.shiftLeft idx 7)) MASK128
    let tabRe := Nat.land entry MASK64
    let tabIm := Nat.shiftRight entry 64
    let c := Nat.sub tabRe (Nat.shiftRight (Nat.mul tabIm r48) 48)
    let s := Nat.add tabIm (Nat.shiftRight (Nat.mul tabRe r48) 48)
    let re1 := v53Re1 quad rawRe rawIm c s
    let rawC : ℂ := ⟨(((rawRe : Int) - (VB : Int)) : ℝ) / Q48R,
                     (((rawIm : Int) - (VB : Int)) : ℝ) / Q48R⟩
    let θ := 2 * Real.pi * ((turns96 : ℝ) / Q96R)
    |(((re1 : Int) - (VB : Int) : Int) : ℝ) / Q48R - (expI θ * rawC).re| ≤
      (|rawC.re| + |rawC.im|) * (((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R) + 1 / Q48R := by
  intro quad idx f48 r48 entry tabRe tabIm c s re1 rawC θ
  have ⟨hquadLt, hcErr, hsErr, _, _⟩ :
      quad < 4 ∧
      |(c : ℝ) / Q48R - Real.cos (2 * Real.pi * ((turns96 : ℝ) / Q96R) - (quad : ℝ) * (Real.pi / 2))| ≤
        ((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R ∧
      |(s : ℝ) / Q48R - Real.sin (2 * Real.pi * ((turns96 : ℝ) / Q96R) - (quad : ℝ) * (Real.pi / 2))| ≤
        ((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R ∧
      c ≤ 2 * Q48 ∧ s ≤ 2 * Q48 :=
    cosSin2048Q_lin_spec ht
  have hθ : θ = (2 * Real.pi * ((turns96 : ℝ) / Q96R) - (quad : ℝ) * (Real.pi / 2)) +
      (quad : ℝ) * (Real.pi / 2) := by dsimp only [θ]; ring
  rw [hθ]
  exact quad_re1_v53_approx (quad := quad) (c := c) (s := s) hquadLt hcErr hsErr hnorm

/-! ### 2b. Soundness of `cosSinTurns48` (`256`-Entry Table + Degree-4/3 Taylor) -/

private def csQuad (quad rePos imPos : Nat) : CN48 :=
  match quad with
  | 0 => ⟨rePos, imPos⟩
  | 1 => ⟨n48Neg imPos, rePos⟩
  | 2 => ⟨n48Neg rePos, n48Neg imPos⟩
  | _ => ⟨imPos, n48Neg rePos⟩

private theorem csQuad_spec {quad rePos imPos : Nat} {φq : ℝ} (hqLt : quad < 4)
    (hrePosErr : |n48Val rePos - Real.cos φq| ≤ 96 / Q48R)
    (himPosErr : |n48Val imPos - Real.sin φq| ≤ 96 / Q48R)
    (hreLe : rePos ≤ B48_2) (himLe : imPos ≤ B48_2) :
    |n48Val (csQuad quad rePos imPos).re - Real.cos (φq + (quad : ℝ) * (Real.pi / 2))| ≤ 96 / Q48R ∧
    |n48Val (csQuad quad rePos imPos).im - Real.sin (φq + (quad : ℝ) * (Real.pi / 2))| ≤ 96 / Q48R := by
  interval_cases quad
  · simp only [csQuad, Nat.cast_zero, zero_mul, add_zero]; exact ⟨hrePosErr, himPosErr⟩
  · simp only [csQuad, Nat.cast_one, one_mul, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    rw [n48Neg_val himLe, show -n48Val imPos - -Real.sin φq = -(n48Val imPos - Real.sin φq) by ring, abs_neg]
    exact ⟨himPosErr, hrePosErr⟩
  · simp only [csQuad]
    rw [show ((2 : Nat) : ℝ) * (Real.pi / 2) = Real.pi by norm_num; ring, Real.cos_add_pi, Real.sin_add_pi,
      n48Neg_val hreLe, n48Neg_val himLe,
      show -n48Val rePos - -Real.cos φq = -(n48Val rePos - Real.cos φq) by ring,
      show -n48Val imPos - -Real.sin φq = -(n48Val imPos - Real.sin φq) by ring, abs_neg, abs_neg]
    exact ⟨hrePosErr, himPosErr⟩
  · simp only [csQuad]
    rw [show φq + ((3 : Nat) : ℝ) * (Real.pi / 2) = (φq + Real.pi) + Real.pi / 2 by norm_num; ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi, neg_neg, Real.sin_add_pi_div_two, Real.cos_add_pi,
      n48Neg_val hreLe, show -n48Val rePos - -Real.cos φq = -(n48Val rePos - Real.cos φq) by ring, abs_neg]
    exact ⟨himPosErr, hrePosErr⟩

private theorem cosSinTurns48_poly {r48 : Nat} {rEx : ℝ}
    (_hrEx0 : 0 ≤ rEx) (hrExLt : rEx ≤ 3.15 / 512)
    (hr48Err : |(r48 : ℝ) / Q48R - rEx| ≤ 3 / Q48R) :
    let r2 := Nat.shiftRight (Nat.mul r48 r48) 48
    let r4 := Nat.shiftRight (Nat.mul r2 r2) 48
    let c0 := Nat.add (Nat.sub Q48 (Nat.shiftRight r2 1)) (Nat.shiftRight (Nat.mul r4 inv24_48N) 48)
    let r3 := Nat.shiftRight (Nat.mul r48 r2) 48
    let s0 := Nat.sub r48 (Nat.shiftRight (Nat.mul r3 inv6_48N) 48)
    |(c0 : ℝ) / Q48R - Real.cos rEx| ≤ 10 / Q48R ∧
    |(s0 : ℝ) / Q48R - Real.sin rEx| ≤ 72 / Q48R := by
  intro r2 r4 c0 r3 s0
  set rR : ℝ := (r48 : ℝ) / Q48R
  have hrR0 : 0 ≤ rR := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
  have hrRLe : rR ≤ 1 / 150 := by
    have hq : (3 : ℝ) / Q48R ≤ 1 / 100000 := by unfold Q48R Q48; norm_num
    linarith [(abs_le.mp hr48Err).2]
  have hr2Err : |(r2 : ℝ) / Q48R - rR ^ 2| ≤ 1 / Q48R := by
    have hb := abs_nat_shiftRight_sub_le (Nat.mul r48 r48) 48
    have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by rw [Nat.cast_pow, Nat.cast_ofNat, Q48R_eq_pow48]
    rw [h48] at hb
    have heq : (r2 : ℝ) / Q48R - rR ^ 2 = ((r2 : ℝ) - ((Nat.mul r48 r48 : Nat) : ℝ) / Q48R) / Q48R := by
      dsimp only [rR]; rw [nat_mul_eq, Nat.cast_mul]; field_simp [Q48R_pos.ne']
    rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hb Q48R_pos.le
  have hr2Le : (r2 : ℝ) / Q48R ≤ 1 / 22500 := by
    have h1 := (nat_shiftRight_bounds (Nat.mul r48 r48) 48).1
    have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by rw [Nat.cast_pow, Nat.cast_ofNat, Q48R_eq_pow48]
    rw [h48, nat_mul_eq, Nat.cast_mul] at h1
    have h3 : (r2 : ℝ) / Q48R ≤ rR ^ 2 := by
      calc (r2 : ℝ) / Q48R ≤ ((r48 : ℝ) * (r48 : ℝ) / Q48R) / Q48R := div_le_div_of_nonneg_right h1 Q48R_pos.le
        _ = rR ^ 2 := by dsimp only [rR]; ring
    exact h3.trans ((pow_le_pow_left₀ hrR0 hrRLe 2).trans (by norm_num))
  have hr4Err : |(r4 : ℝ) / Q48R - rR ^ 4| ≤ 2 / Q48R := by
    have hb := abs_nat_shiftRight_sub_le (Nat.mul r2 r2) 48
    have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by rw [Nat.cast_pow, Nat.cast_ofNat, Q48R_eq_pow48]
    rw [h48] at hb
    have h1 : |(r4 : ℝ) / Q48R - ((r2 : ℝ) / Q48R) ^ 2| ≤ 1 / Q48R := by
      have heq : (r4 : ℝ) / Q48R - ((r2 : ℝ) / Q48R) ^ 2 = ((r4 : ℝ) - ((Nat.mul r2 r2 : Nat) : ℝ) / Q48R) / Q48R := by
        rw [nat_mul_eq, Nat.cast_mul]; field_simp [Q48R_pos.ne']
      rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hb Q48R_pos.le
    have h2 : |((r2 : ℝ) / Q48R) ^ 2 - rR ^ 4| ≤ 1 / Q48R := by
      rw [show ((r2 : ℝ) / Q48R) ^ 2 - rR ^ 4 = ((r2 : ℝ) / Q48R - rR ^ 2) * ((r2 : ℝ) / Q48R + rR ^ 2) by ring, abs_mul]
      have hsum : |(r2 : ℝ) / Q48R + rR ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (add_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) (sq_nonneg _))]
        have : rR ^ 2 ≤ 1 / 22500 := (pow_le_pow_left₀ hrR0 hrRLe 2).trans (by norm_num)
        linarith
      exact (mul_le_mul hr2Err hsum (abs_nonneg _) (div_nonneg zero_le_one Q48R_pos.le)).trans (by rw [mul_one])
    linarith [abs_sub_le ((r4 : ℝ) / Q48R) (((r2 : ℝ) / Q48R) ^ 2) (rR ^ 4)]
  have hr3Err : |(r3 : ℝ) / Q48R - rR ^ 3| ≤ 2 / Q48R := by
    have hb := abs_nat_shiftRight_sub_le (Nat.mul r48 r2) 48
    have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by rw [Nat.cast_pow, Nat.cast_ofNat, Q48R_eq_pow48]
    rw [h48] at hb
    have h1 : |(r3 : ℝ) / Q48R - rR * ((r2 : ℝ) / Q48R)| ≤ 1 / Q48R := by
      have heq : (r3 : ℝ) / Q48R - rR * ((r2 : ℝ) / Q48R) = ((r3 : ℝ) - ((Nat.mul r48 r2 : Nat) : ℝ) / Q48R) / Q48R := by
        dsimp only [rR]; rw [nat_mul_eq, Nat.cast_mul]; field_simp [Q48R_pos.ne']
      rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hb Q48R_pos.le
    have h2 : |rR * ((r2 : ℝ) / Q48R) - rR ^ 3| ≤ 1 / Q48R := by
      rw [show rR * ((r2 : ℝ) / Q48R) - rR ^ 3 = rR * ((r2 : ℝ) / Q48R - rR ^ 2) by ring, abs_mul, abs_of_nonneg hrR0]
      exact (mul_le_mul (hrRLe.trans (by norm_num : (1 / 150 : ℝ) ≤ 1)) hr2Err (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    linarith [abs_sub_le ((r3 : ℝ) / Q48R) (rR * ((r2 : ℝ) / Q48R)) (rR ^ 3)]
  have hc0Err : |(c0 : ℝ) / Q48R - Real.cos rEx| ≤ 10 / Q48R := by
    have hsubLe : Nat.shiftRight r2 1 ≤ Q48 := by
      have h1 : (r2 : ℝ) ≤ Q48R := (div_le_one Q48R_pos).mp (hr2Le.trans (by norm_num))
      have h2 : r2 ≤ Q48 := Nat.cast_le.mp h1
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
      have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by rw [Nat.cast_pow, Nat.cast_ofNat, Q48R_eq_pow48]
      rw [h48] at hb
      have h1 : |((Nat.shiftRight (Nat.mul r4 inv24_48N) 48 : Nat) : ℝ) / Q48R -
          ((r4 : ℝ) / Q48R) * ((inv24_48N : ℝ) / Q48R)| ≤ 1 / Q48R := by
        have heq : ((Nat.shiftRight (Nat.mul r4 inv24_48N) 48 : Nat) : ℝ) / Q48R -
            ((r4 : ℝ) / Q48R) * ((inv24_48N : ℝ) / Q48R) =
            (((Nat.shiftRight (Nat.mul r4 inv24_48N) 48 : Nat) : ℝ) - ((Nat.mul r4 inv24_48N : Nat) : ℝ) / Q48R) / Q48R := by
          rw [nat_mul_eq, Nat.cast_mul]; field_simp [Q48R_pos.ne']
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
              rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le),
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 24)]
          _ ≤ 1 * (1 / Q48R) + (2 / Q48R) * (1 / 24) := add_le_add
              (mul_le_mul hr4Le hinv24 (abs_nonneg _) zero_le_one) (mul_le_mul_of_nonneg_right hr4Err (by norm_num))
          _ ≤ 3 / Q48R := by linarith [Q48R_pos]
      linarith [abs_sub_le (((Nat.shiftRight (Nat.mul r4 inv24_48N) 48 : Nat) : ℝ) / Q48R)
        (((r4 : ℝ) / Q48R) * ((inv24_48N : ℝ) / Q48R)) (rR ^ 4 / 24)]
    have hc0Cast : (c0 : ℝ) / Q48R = 1 - ((Nat.shiftRight r2 1 : Nat) : ℝ) / Q48R +
        ((Nat.shiftRight (Nat.mul r4 inv24_48N) 48 : Nat) : ℝ) / Q48R := by
      dsimp only [c0]; rw [nat_add_eq, nat_sub_eq, Nat.cast_add, Nat.cast_sub hsubLe]
      have hq : (Q48 : ℝ) = Q48R := rfl; rw [hq]; field_simp [Q48R_pos.ne']
    have hpoly : |(c0 : ℝ) / Q48R - (1 - rR ^ 2 / 2 + rR ^ 4 / 24)| ≤ 6 / Q48R := by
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
    have htay : |Real.cos rR - (1 - rR ^ 2 / 2 + rR ^ 4 / 24)| ≤ 1 / Q48R := by
      have habs : |rR| ≤ 1 / (150 : ℝ) := by rw [abs_of_nonneg hrR0]; exact hrRLe
      have h := Fx.cos_taylor_bound 3 habs (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h
      have hnum : (1 : ℝ) / 8201250000000000 ≤ 1 / Q48R := by unfold Q48R Q48; norm_num
      have heq : (1 : ℝ) - rR ^ 2 / 2 + rR ^ 4 / 24 = 1 + -rR ^ 2 / 2 + rR ^ 4 / 24 := by ring
      rw [heq]; linarith
    have hcosLip : |Real.cos rR - Real.cos rEx| ≤ 3 / Q48R := (Real.abs_cos_sub_cos_le rR rEx).trans hr48Err
    rw [abs_sub_comm] at htay
    have h1 := abs_sub_le ((c0 : ℝ) / Q48R) (1 - rR ^ 2 / 2 + rR ^ 4 / 24) (Real.cos rR)
    have h2 := abs_sub_le ((c0 : ℝ) / Q48R) (Real.cos rR) (Real.cos rEx)
    linarith
  have hs0Err : |(s0 : ℝ) / Q48R - Real.sin rEx| ≤ 72 / Q48R := by
    have hinv6 : |(inv6_48N : ℝ) / Q48R - 1 / 6| ≤ 1 / Q48R := by unfold inv6_48N Q48R Q48; norm_num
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
          exact Nat.cast_le.mp (by rwa [Q48R_eq_pow48, ← Nat.cast_ofNat, ← Nat.cast_pow] at this)
        calc r48 * r2 / 2 ^ 48 ≤ r48 * 2 ^ 48 / 2 ^ 48 := Nat.div_le_div_right (Nat.mul_le_mul_left _ hr2Q)
          _ = r48 := Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))
      exact h1.trans h2
    have h3Err : |((Nat.shiftRight (Nat.mul r3 inv6_48N) 48 : Nat) : ℝ) / Q48R - rR ^ 3 / 6| ≤ 4 / Q48R := by
      have hb := abs_nat_shiftRight_sub_le (Nat.mul r3 inv6_48N) 48
      have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by rw [Nat.cast_pow, Nat.cast_ofNat, Q48R_eq_pow48]
      rw [h48] at hb
      have h1 : |((Nat.shiftRight (Nat.mul r3 inv6_48N) 48 : Nat) : ℝ) / Q48R -
          ((r3 : ℝ) / Q48R) * ((inv6_48N : ℝ) / Q48R)| ≤ 1 / Q48R := by
        have heq : ((Nat.shiftRight (Nat.mul r3 inv6_48N) 48 : Nat) : ℝ) / Q48R -
            ((r3 : ℝ) / Q48R) * ((inv6_48N : ℝ) / Q48R) =
            (((Nat.shiftRight (Nat.mul r3 inv6_48N) 48 : Nat) : ℝ) - ((Nat.mul r3 inv6_48N : Nat) : ℝ) / Q48R) / Q48R := by
          rw [nat_mul_eq, Nat.cast_mul]; field_simp [Q48R_pos.ne']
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
              rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le),
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
          _ ≤ 1 * (1 / Q48R) + (2 / Q48R) * (1 / 6) := add_le_add
              (mul_le_mul hr3Le hinv6 (abs_nonneg _) zero_le_one) (mul_le_mul_of_nonneg_right hr3Err (by norm_num))
          _ ≤ 3 / Q48R := by linarith [Q48R_pos]
      linarith [abs_sub_le (((Nat.shiftRight (Nat.mul r3 inv6_48N) 48 : Nat) : ℝ) / Q48R)
        (((r3 : ℝ) / Q48R) * ((inv6_48N : ℝ) / Q48R)) (rR ^ 3 / 6)]
    have hs0Cast : (s0 : ℝ) / Q48R - (rR - rR ^ 3 / 6) =
        -(((Nat.shiftRight (Nat.mul r3 inv6_48N) 48 : Nat) : ℝ) / Q48R - rR ^ 3 / 6) := by
      dsimp only [s0, rR]; rw [nat_sub_eq, Nat.cast_sub hsubLe]; ring
    have hpoly : |(s0 : ℝ) / Q48R - (rR - rR ^ 3 / 6)| ≤ 4 / Q48R := by rw [hs0Cast, abs_neg]; exact h3Err
    have htay : |Real.sin rR - (rR - rR ^ 3 / 6)| ≤ 64 / Q48R := by
      have habs : |rR| ≤ 1 / (150 : ℝ) := by rw [abs_of_nonneg hrR0]; exact hrRLe
      have h := Fx.sin_taylor_bound 2 habs (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h
      have hnum : (1 : ℝ) / 4556250000000 ≤ 64 / Q48R := by unfold Q48R Q48; norm_num
      have heq : rR - rR ^ 3 / 6 = rR + -rR ^ 3 / 6 := by ring
      rw [heq]; linarith
    have hsinLip : |Real.sin rR - Real.sin rEx| ≤ 3 / Q48R := (Real.abs_sin_sub_sin_le rR rEx).trans hr48Err
    rw [abs_sub_comm] at htay
    have h1 := abs_sub_le ((s0 : ℝ) / Q48R) (rR - rR ^ 3 / 6) (Real.sin rR)
    have h2 := abs_sub_le ((s0 : ℝ) / Q48R) (Real.sin rR) (Real.sin rEx)
    linarith
  exact ⟨hc0Err, hs0Err⟩

private theorem cosSinTurns48_combine {quad tabRe tabIm c0 s0 : Nat} {φ0 rEx : ℝ}
    (hquadLt : quad < 4)
    (htabC : |(tabRe : ℝ) / Q48R - Real.cos φ0| ≤ 1 / Q48R)
    (htabS : |(tabIm : ℝ) / Q48R - Real.sin φ0| ≤ 1 / Q48R)
    (hc0Err : |(c0 : ℝ) / Q48R - Real.cos rEx| ≤ 10 / Q48R)
    (hs0Err : |(s0 : ℝ) / Q48R - Real.sin rEx| ≤ 72 / Q48R)
    (hrEx0 : 0 ≤ rEx) (hrExLt : rEx ≤ 3.15 / 512) :
    let rePos := Nat.shiftRight (Nat.sub (Nat.add (Nat.mul tabRe c0) B48_Q48) (Nat.mul tabIm s0)) 48
    let imPos := Nat.add B48 (Nat.shiftRight (Nat.add (Nat.mul tabIm c0) (Nat.mul tabRe s0)) 48)
    let cs := csQuad quad rePos imPos
    |n48Val cs.re - Real.cos (φ0 + rEx + (quad : ℝ) * (Real.pi / 2))| ≤ 96 / Q48R ∧
    |n48Val cs.im - Real.sin (φ0 + rEx + (quad : ℝ) * (Real.pi / 2))| ≤ 96 / Q48R := by
  intro rePos imPos cs
  set φq : ℝ := φ0 + rEx
  have hqSmall : (80 : ℝ) / Q48R ≤ 1 / 100 := by unfold Q48R Q48; norm_num
  have htabILe : (tabIm : ℝ) / Q48R ≤ 1.01 := by linarith [(abs_le.mp htabS).2, Real.sin_le_one φ0]
  have hc0Le : (c0 : ℝ) / Q48R ≤ 1.01 := by linarith [(abs_le.mp hc0Err).2, Real.cos_le_one rEx]
  have hs0Le : (s0 : ℝ) / Q48R ≤ 0.02 := by
    have hsinLe : Real.sin rEx ≤ rEx := Real.sin_le hrEx0
    linarith [(abs_le.mp hs0Err).2, hrExLt]
  have hnoUnder : Nat.mul tabIm s0 ≤ Nat.add (Nat.mul tabRe c0) B48_Q48 := by
    have h1 : tabIm ≤ 2 * Q48 := by
      have hR : (tabIm : ℝ) ≤ ((2 * Q48 : Nat) : ℝ) := by
        have := (div_le_iff₀ Q48R_pos).mp (htabILe.trans (by norm_num : (1.01 : ℝ) ≤ 2))
        rw [Nat.cast_mul, Nat.cast_ofNat]; unfold Q48R at this; linarith
      exact Nat.cast_le.mp hR
    have h2 : s0 ≤ Q48 := by
      have hR : (s0 : ℝ) ≤ Q48R := (div_le_one Q48R_pos).mp (hs0Le.trans (by norm_num))
      exact Nat.cast_le.mp hR
    have h3 : tabIm * s0 ≤ 2 * Q48 * Q48 := Nat.mul_le_mul h1 h2
    have h4 : 2 * Q48 * Q48 ≤ B48_Q48 := by unfold B48_Q48 Q48; decide
    rw [nat_mul_eq, nat_add_eq]; exact h3.trans (h4.trans (Nat.le_add_left _ _))
  have hrePosErr : |n48Val rePos - Real.cos φq| ≤ 96 / Q48R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.sub (Nat.add (Nat.mul tabRe c0) B48_Q48) (Nat.mul tabIm s0)) 48
    have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by rw [Nat.cast_pow, Nat.cast_ofNat, Q48R_eq_pow48]
    rw [h48] at hsh
    have hBQ : (B48_Q48 : ℝ) = B48R * Q48R := by unfold B48_Q48 B48R B48 Q48R Q48; norm_num
    have hstep1 : |n48Val rePos - (((tabRe : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) - ((tabIm : ℝ) / Q48R) * ((s0 : ℝ) / Q48R))| ≤ 1 / Q48R := by
      have hcast : ((Nat.sub (Nat.add (Nat.mul tabRe c0) B48_Q48) (Nat.mul tabIm s0) : Nat) : ℝ) =
          (tabRe : ℝ) * (c0 : ℝ) + B48R * Q48R - (tabIm : ℝ) * (s0 : ℝ) := by
        rw [nat_sub_eq, Nat.cast_sub hnoUnder, nat_add_eq, nat_mul_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hBQ]
      have heq : n48Val rePos - (((tabRe : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) - ((tabIm : ℝ) / Q48R) * ((s0 : ℝ) / Q48R)) =
          ((rePos : ℝ) - ((Nat.sub (Nat.add (Nat.mul tabRe c0) B48_Q48) (Nat.mul tabIm s0) : Nat) : ℝ) / Q48R) / Q48R := by
        unfold n48Val; rw [hcast]; field_simp [Q48R_pos.ne']; ring
      rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hsh Q48R_pos.le
    have hstep2 : |(((tabRe : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) - ((tabIm : ℝ) / Q48R) * ((s0 : ℝ) / Q48R)) - Real.cos φq| ≤ 90 / Q48R := by
      rw [show φq = φ0 + rEx from rfl, Real.cos_add]
      have hsp : (((tabRe : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) - ((tabIm : ℝ) / Q48R) * ((s0 : ℝ) / Q48R)) -
          (Real.cos φ0 * Real.cos rEx - Real.sin φ0 * Real.sin rEx) =
          ((tabRe : ℝ) / Q48R - Real.cos φ0) * ((c0 : ℝ) / Q48R) + Real.cos φ0 * ((c0 : ℝ) / Q48R - Real.cos rEx) -
          (((tabIm : ℝ) / Q48R - Real.sin φ0) * ((s0 : ℝ) / Q48R) + Real.sin φ0 * ((s0 : ℝ) / Q48R - Real.sin rEx)) := by ring
      rw [hsp]
      have hA : |((tabRe : ℝ) / Q48R - Real.cos φ0) * ((c0 : ℝ) / Q48R)| ≤ 2 / Q48R := by
        rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)]
        calc _ ≤ (1 / Q48R) * 2 := mul_le_mul htabC (hc0Le.trans (by norm_num)) (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) (div_nonneg zero_le_one Q48R_pos.le)
          _ = 2 / Q48R := by ring
      have hB : |Real.cos φ0 * ((c0 : ℝ) / Q48R - Real.cos rEx)| ≤ 10 / Q48R := by
        rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_le_one φ0) hc0Err (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      have hC : |((tabIm : ℝ) / Q48R - Real.sin φ0) * ((s0 : ℝ) / Q48R)| ≤ 1 / Q48R := by
        rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)]
        exact (mul_le_mul htabS (hs0Le.trans (by norm_num : (0.02 : ℝ) ≤ 1)) (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) (div_nonneg zero_le_one Q48R_pos.le)).trans (by rw [mul_one])
      have hD : |Real.sin φ0 * ((s0 : ℝ) / Q48R - Real.sin rEx)| ≤ 72 / Q48R := by
        rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one φ0) hs0Err (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans ?_
      linarith
    linarith [abs_sub_le (n48Val rePos) (((tabRe : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) - ((tabIm : ℝ) / Q48R) * ((s0 : ℝ) / Q48R)) (Real.cos φq)]
  have himPosErr : |n48Val imPos - Real.sin φq| ≤ 96 / Q48R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.add (Nat.mul tabIm c0) (Nat.mul tabRe s0)) 48
    have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by rw [Nat.cast_pow, Nat.cast_ofNat, Q48R_eq_pow48]
    rw [h48] at hsh
    have hstep1 : |n48Val imPos - (((tabIm : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) + ((tabRe : ℝ) / Q48R) * ((s0 : ℝ) / Q48R))| ≤ 1 / Q48R := by
      have himVal : n48Val imPos = ((Nat.shiftRight (Nat.add (Nat.mul tabIm c0) (Nat.mul tabRe s0)) 48 : Nat) : ℝ) / Q48R := by
        unfold n48Val; dsimp only [imPos]; rw [nat_add_eq, Nat.cast_add]; unfold B48R; ring
      have heq : n48Val imPos - (((tabIm : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) + ((tabRe : ℝ) / Q48R) * ((s0 : ℝ) / Q48R)) =
          (((Nat.shiftRight (Nat.add (Nat.mul tabIm c0) (Nat.mul tabRe s0)) 48 : Nat) : ℝ) -
            ((Nat.add (Nat.mul tabIm c0) (Nat.mul tabRe s0) : Nat) : ℝ) / Q48R) / Q48R := by
        rw [himVal, nat_add_eq, nat_mul_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; field_simp [Q48R_pos.ne']
      rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hsh Q48R_pos.le
    have hstep2 : |(((tabIm : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) + ((tabRe : ℝ) / Q48R) * ((s0 : ℝ) / Q48R)) - Real.sin φq| ≤ 90 / Q48R := by
      rw [show φq = φ0 + rEx from rfl, Real.sin_add]
      have hsp : (((tabIm : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) + ((tabRe : ℝ) / Q48R) * ((s0 : ℝ) / Q48R)) -
          (Real.sin φ0 * Real.cos rEx + Real.cos φ0 * Real.sin rEx) =
          ((tabIm : ℝ) / Q48R - Real.sin φ0) * ((c0 : ℝ) / Q48R) + Real.sin φ0 * ((c0 : ℝ) / Q48R - Real.cos rEx) +
          (((tabRe : ℝ) / Q48R - Real.cos φ0) * ((s0 : ℝ) / Q48R) + Real.cos φ0 * ((s0 : ℝ) / Q48R - Real.sin rEx)) := by ring
      rw [hsp]
      have hA : |((tabIm : ℝ) / Q48R - Real.sin φ0) * ((c0 : ℝ) / Q48R)| ≤ 2 / Q48R := by
        rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)]
        calc _ ≤ (1 / Q48R) * 2 := mul_le_mul htabS (hc0Le.trans (by norm_num)) (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) (div_nonneg zero_le_one Q48R_pos.le)
          _ = 2 / Q48R := by ring
      have hB : |Real.sin φ0 * ((c0 : ℝ) / Q48R - Real.cos rEx)| ≤ 10 / Q48R := by
        rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one φ0) hc0Err (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      have hC : |((tabRe : ℝ) / Q48R - Real.cos φ0) * ((s0 : ℝ) / Q48R)| ≤ 1 / Q48R := by
        rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)]
        exact (mul_le_mul htabC (hs0Le.trans (by norm_num : (0.02 : ℝ) ≤ 1)) (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) (div_nonneg zero_le_one Q48R_pos.le)).trans (by rw [mul_one])
      have hD : |Real.cos φ0 * ((s0 : ℝ) / Q48R - Real.sin rEx)| ≤ 72 / Q48R := by
        rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_le_one φ0) hs0Err (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans ?_
      linarith
    linarith [abs_sub_le (n48Val imPos) (((tabIm : ℝ) / Q48R) * ((c0 : ℝ) / Q48R) + ((tabRe : ℝ) / Q48R) * ((s0 : ℝ) / Q48R)) (Real.sin φq)]
  have hB2 : B48 + 2 ^ 59 ≤ B48_2 := by unfold B48 B48_2; norm_num
  have hreLe : rePos ≤ B48_2 := by
    have h1 : |n48Val rePos| ≤ 2 := by
      have hq : (96 : ℝ) / Q48R ≤ 1 := by unfold Q48R Q48; norm_num
      have h2 := abs_sub_abs_le_abs_sub (n48Val rePos) (Real.cos φq)
      have h3 := Real.abs_cos_le_one φq; linarith
    exact (n48Val_in_B48_of_abs (h1.trans (by norm_num))).2.trans hB2
  have himLe : imPos ≤ B48_2 := by
    have h1 : |n48Val imPos| ≤ 2 := by
      have hq : (96 : ℝ) / Q48R ≤ 1 := by unfold Q48R Q48; norm_num
      have h2 := abs_sub_abs_le_abs_sub (n48Val imPos) (Real.sin φq)
      have h3 := Real.abs_sin_le_one φq; linarith
    exact (n48Val_in_B48_of_abs (h1.trans (by norm_num))).2.trans hB2
  exact csQuad_spec hquadLt hrePosErr himPosErr hreLe himLe

/-- Exact Q48 accuracy of `cosSinTurns48` for all `turns96 < 2^96`:
    each coordinate matches `cos(2π turns96 / 2^96)` and `sin(2π turns96 / 2^96)` within `96 / Q48R`. -/
theorem cosSinTurns48_spec {turns96 : Nat} (ht : turns96 < 2 ^ 96) :
    let θ := 2 * Real.pi * ((turns96 : ℝ) / Q96R)
    let cs := cosSinTurns48 turns96
    |n48Val cs.re - Real.cos θ| ≤ 96 / Q48R ∧
    |n48Val cs.im - Real.sin θ| ≤ 96 / Q48R := by
  intro θ cs
  set quad := Nat.shiftRight turns96 94
  set idx := Nat.land (Nat.shiftRight turns96 86) 255
  set f48 := Nat.land (Nat.shiftRight turns96 38) MASK48
  set r48 := Nat.shiftRight (Nat.mul f48 twoPi48N) 58
  have hquadEq : quad = turns96 / 2 ^ 94 := by dsimp only [quad]; exact nat_shiftRight_div turns96 94
  have hquadLt : quad < 4 := by rw [hquadEq]; exact Nat.div_lt_of_lt_mul (ht.trans_eq (by decide))
  have hidxEq : idx = (turns96 / 2 ^ 86) % 256 := by
    dsimp only [idx]; rw [nat_shiftRight_div, show (255 : Nat) = 2 ^ 8 - 1 by decide, nat_land_mask]; rfl
  have hidxLt : idx < 256 := by rw [hidxEq]; exact Nat.mod_lt _ (by decide)
  have hf48Eq : f48 = (turns96 / 2 ^ 38) % 2 ^ 48 := by
    dsimp only [f48]; rw [nat_shiftRight_div, show MASK48 = 2 ^ 48 - 1 by decide, nat_land_mask]
  have hf48Lt : f48 < 2 ^ 48 := by rw [hf48Eq]; exact Nat.mod_lt _ (by positivity)
  set lo38 := turns96 % 2 ^ 38
  have hlo38Lt : lo38 < 2 ^ 38 := Nat.mod_lt _ (by positivity)
  have hdecomp : turns96 = quad * 2 ^ 94 + idx * 2 ^ 86 + (f48 * 2 ^ 38 + lo38) := by
    have h1 := Nat.div_add_mod turns96 (2 ^ 38)
    have h2 := Nat.div_add_mod (turns96 / 2 ^ 38) (2 ^ 48)
    have h3 := Nat.div_add_mod (turns96 / 2 ^ 86) 256
    have hd1 : (turns96 / 2 ^ 38) / 2 ^ 48 = turns96 / 2 ^ 86 := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    have hd2 : (turns96 / 2 ^ 86) / 256 = turns96 / 2 ^ 94 := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.div_div_eq_div_mul, ← pow_add]
    rw [hquadEq, hidxEq, hf48Eq]; dsimp only [lo38]; omega
  set φ0 : ℝ := (idx : ℝ) * (Real.pi / 512)
  set rEx : ℝ := 2 * Real.pi * (((f48 * 2 ^ 38 + lo38 : Nat) : ℝ) / Q96R)
  have hθEq : θ = φ0 + rEx + (quad : ℝ) * (Real.pi / 2) := by
    dsimp only [θ, φ0, rEx]
    have hR : (turns96 : ℝ) = (quad : ℝ) * (2 : ℝ) ^ 94 + (idx : ℝ) * (2 : ℝ) ^ 86 +
        ((f48 * 2 ^ 38 + lo38 : Nat) : ℝ) := by
      rw [hdecomp, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [hR, Q96R_eq_pow96]; ring
  have hpiLt : Real.pi < 3.15 := Real.pi_lt_d2
  have hrEx0 : 0 ≤ rEx := mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le)
  have hrExLt : rEx ≤ 3.15 / 512 := by
    dsimp only [rEx]
    have hltN : f48 * 2 ^ 38 + lo38 ≤ 2 ^ 86 := by omega
    have hlt : ((f48 * 2 ^ 38 + lo38 : Nat) : ℝ) ≤ (2 : ℝ) ^ 86 := by
      calc ((f48 * 2 ^ 38 + lo38 : Nat) : ℝ) ≤ ((2 ^ 86 : Nat) : ℝ) := Nat.cast_le.mpr hltN
        _ = (2 : ℝ) ^ 86 := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [Q96R_eq_pow96]
    have h1 : ((f48 * 2 ^ 38 + lo38 : Nat) : ℝ) / (2 : ℝ) ^ 96 ≤ (2 : ℝ) ^ 86 / (2 : ℝ) ^ 96 :=
      div_le_div_of_nonneg_right hlt (by positivity)
    have h2 : 2 * Real.pi * ((2 : ℝ) ^ 86 / (2 : ℝ) ^ 96) = Real.pi / 512 := by norm_num; ring
    have h3 : 2 * Real.pi * (((f48 * 2 ^ 38 + lo38 : Nat) : ℝ) / (2 : ℝ) ^ 96) ≤ Real.pi / 512 := by
      rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hr48Err : |(r48 : ℝ) / Q48R - rEx| ≤ 3 / Q48R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul f48 twoPi48N) 58
    have hstep1 : |(r48 : ℝ) / Q48R - ((f48 : ℝ) / (2 : ℝ) ^ 58) * ((twoPi48N : ℝ) / Q48R)| ≤ 1 / Q48R := by
      have heq : (r48 : ℝ) / Q48R - ((f48 : ℝ) / (2 : ℝ) ^ 58) * ((twoPi48N : ℝ) / Q48R) =
          ((r48 : ℝ) - ((Nat.mul f48 twoPi48N : Nat) : ℝ) / ((2 ^ 58 : Nat) : ℝ)) / Q48R := by
        rw [nat_mul_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
      rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hsh Q48R_pos.le
    have hstep2 : |((f48 : ℝ) / (2 : ℝ) ^ 58) * ((twoPi48N : ℝ) / Q48R) - 2 * Real.pi * ((f48 : ℝ) / (2 : ℝ) ^ 58)| ≤ 1 / Q48R := by
      rw [show ((f48 : ℝ) / (2 : ℝ) ^ 58) * ((twoPi48N : ℝ) / Q48R) - 2 * Real.pi * ((f48 : ℝ) / (2 : ℝ) ^ 58) =
          ((f48 : ℝ) / (2 : ℝ) ^ 58) * ((twoPi48N : ℝ) / Q48R - 2 * Real.pi) by ring,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (f48 : ℝ) / (2 : ℝ) ^ 58)]
      have hfLe : (f48 : ℝ) / (2 : ℝ) ^ 58 ≤ 1 / 1024 := by
        have h1 : (f48 : ℝ) ≤ (2 : ℝ) ^ 48 := by
          calc (f48 : ℝ) ≤ ((2 ^ 48 : Nat) : ℝ) := Nat.cast_le.mpr hf48Lt.le
            _ = (2 : ℝ) ^ 48 := by rw [Nat.cast_pow, Nat.cast_ofNat]
        calc (f48 : ℝ) / (2 : ℝ) ^ 58 ≤ (2 : ℝ) ^ 48 / (2 : ℝ) ^ 58 := div_le_div_of_nonneg_right h1 (by positivity)
          _ = 1 / 1024 := by norm_num
      calc ((f48 : ℝ) / (2 : ℝ) ^ 58) * |(twoPi48N : ℝ) / Q48R - 2 * Real.pi|
          ≤ (1 / 1024) * (2 / Q48R) := mul_le_mul hfLe twoPi48N_spec (abs_nonneg _) (by norm_num)
        _ ≤ 1 / Q48R := by linarith [Q48R_pos]
    have hstep3 : |2 * Real.pi * ((f48 : ℝ) / (2 : ℝ) ^ 58) - rEx| ≤ 1 / Q48R := by
      have hcast : ((f48 * 2 ^ 38 + lo38 : Nat) : ℝ) = (f48 : ℝ) * (2 : ℝ) ^ 38 + (lo38 : ℝ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hsp : 2 * Real.pi * ((f48 : ℝ) / (2 : ℝ) ^ 58) - rEx = -(2 * Real.pi * ((lo38 : ℝ) / Q96R)) := by
        dsimp only [rEx]; rw [hcast, Q96R_eq_pow96]; ring
      rw [hsp, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le))]
      have hlo : (lo38 : ℝ) ≤ (2 : ℝ) ^ 38 := by
        calc (lo38 : ℝ) ≤ ((2 ^ 38 : Nat) : ℝ) := Nat.cast_le.mpr hlo38Lt.le
          _ = (2 : ℝ) ^ 38 := by rw [Nat.cast_pow, Nat.cast_ofNat]
      rw [Q96R_eq_pow96]
      have h1 : 2 * Real.pi * ((lo38 : ℝ) / (2 : ℝ) ^ 96) ≤ 2 * 3.15 * ((2 : ℝ) ^ 38 / (2 : ℝ) ^ 96) :=
        mul_le_mul (by linarith) (div_le_div_of_nonneg_right hlo (by positivity)) (by positivity) (by norm_num)
      have h2 : 2 * 3.15 * ((2 : ℝ) ^ 38 / (2 : ℝ) ^ 96) ≤ 1 / Q48R := by rw [Q48R_eq_pow48]; norm_num
      linarith
    have h12 := abs_sub_le ((r48 : ℝ) / Q48R) (((f48 : ℝ) / (2 : ℝ) ^ 58) * ((twoPi48N : ℝ) / Q48R))
      (2 * Real.pi * ((f48 : ℝ) / (2 : ℝ) ^ 58))
    have h23 := abs_sub_le ((r48 : ℝ) / Q48R) (2 * Real.pi * ((f48 : ℝ) / (2 : ℝ) ^ 58)) rEx
    linarith
  have ⟨hc0Err, hs0Err⟩ := cosSinTurns48_poly hrEx0 hrExLt hr48Err
  have htab := cosSinTab256_spec hidxLt
  rw [hθEq]
  exact cosSinTurns48_combine hquadLt htab.1 htab.2 hc0Err hs0Err hrEx0 hrExLt

/-! ### 3. Exact Mod-`2^96` Leaf Phase Re-Centering & `buildWindowPhaseQuadPlan` Soundness -/

/-- Exact bit-for-bit equality between the re-centered per-leaf phase recurrence in
    `extAndCheckTreeV53` / `checkOneSampleV53` and `evalPhaseCosSinV5`'s `turns96` for
    every sample `m` inside a non-crossing `256`-slot leaf (`m0 ≤ m < m0 + 256`). -/
theorem v53_phase_recenter_exact (qp : WindowPhaseQuadPlan) (cIdx m0 m : Nat)
    (hm0 : m0 ≤ m) (hdLt : m - m0 < 256)
    (hNoCross : (Nat.blt m0 cIdx && Nat.ble cIdx (Nat.add m0 255)) = false)
    (hc0Ge : BIAS_T ≤ qp.c0TBias)
    (hShift0 : let d0Abs := if Nat.blt m0 cIdx then Nat.sub cIdx m0 else Nat.sub m0 cIdx
               Nat.add (Nat.mul qp.c1T96 d0Abs) (Nat.mul qp.c2T96 (Nat.mul d0Abs d0Abs)) < BIAS_T)
    (hShiftM : let dAbs := if Nat.blt m cIdx then Nat.sub cIdx m else Nat.sub m cIdx
               Nat.add (Nat.mul qp.c1T96 dAbs) (Nat.mul qp.c2T96 (Nat.mul dAbs dAbs)) < BIAS_T)
    (h2c2d : let d0Abs := if Nat.blt m0 cIdx then Nat.sub cIdx m0 else Nat.sub m0 cIdx
             Nat.shiftLeft (Nat.mul qp.c2T96 d0Abs) 1 ≤ BIAS_T)
    (hd2c2 : Nat.mul (Nat.mul (m - m0) (m - m0)) qp.c2T96 ≤ BIAS_T) :
    let dNeg := Nat.blt m0 cIdx
    let d0Abs := if dNeg then Nat.sub cIdx m0 else Nat.sub m0 cIdx
    let lin0 := Nat.mul qp.c1T96 d0Abs
    let quad0 := Nat.mul qp.c2T96 (Nat.mul d0Abs d0Abs)
    let t0 :=
      if dNeg then Nat.land (Nat.sub qp.c0TBias (Nat.add lin0 quad0)) MASK96
      else Nat.land (Nat.sub (Nat.add qp.c0TBias lin0) quad0) MASK96
    let t0Bias := Nat.add t0 BIAS_T
    let twoc2d := Nat.shiftLeft (Nat.mul qp.c2T96 d0Abs) 1
    let omega0 :=
      if dNeg then Nat.land (Nat.add qp.c1T96 twoc2d) MASK96
      else Nat.land (Nat.sub (Nat.add BIAS_T qp.c1T96) twoc2d) MASK96
    let d := Nat.sub m m0
    let turnsLeaf := Nat.land (Nat.sub (Nat.add t0Bias (Nat.mul d omega0)) (Nat.mul (Nat.mul d d) qp.c2T96)) MASK96
    let dNegM := Nat.blt m cIdx
    let dAbsM := if dNegM then Nat.sub cIdx m else Nat.sub m cIdx
    let linM := Nat.mul qp.c1T96 dAbsM
    let quadM := Nat.mul qp.c2T96 (Nat.mul dAbsM dAbsM)
    let turnsDirect :=
      if dNegM then Nat.land (Nat.sub qp.c0TBias (Nat.add linM quadM)) MASK96
      else Nat.land (Nat.sub (Nat.add qp.c0TBias linM) quadM) MASK96
    turnsLeaf = turnsDirect ∧ dNegM = dNeg := by
  intro dNeg d0Abs lin0 quad0 t0 t0Bias twoc2d omega0 d turnsLeaf dNegM dAbsM linM quadM turnsDirect
  have hmask : MASK96 = 2 ^ 96 - 1 := by unfold MASK96; decide
  have hM : (2 ^ 96 : Int) ∣ (BIAS_T : Int) := by
    refine ⟨(2 ^ 32 : Int), ?_⟩; unfold BIAS_T; decide
  have hlandMod : ∀ x : Nat, Nat.land x MASK96 = x % 2 ^ 96 := fun x => by rw [hmask, nat_land_mask]
  have hModEq : ∀ a b : Nat, ((a : Int) - (b : Int)) % (2 ^ 96 : Int) = 0 → a % 2 ^ 96 = b % 2 ^ 96 := by
    intro a b h
    have h1 : (a : Int) % (2 ^ 96 : Int) = (b : Int) % (2 ^ 96 : Int) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h
    exact_mod_cast h1
  have hd2Le : d * d * qp.c2T96 ≤ t0Bias + d * omega0 := by
    dsimp only [t0Bias, d]; rw [nat_add_eq]; exact hd2c2.trans (by omega)
  have htwoc2 : (twoc2d : Int) = 2 * (qp.c2T96 : Int) * (d0Abs : Int) := by
    dsimp only [twoc2d]; rw [nat_shiftLeft_mul, nat_mul_eq, pow_one, Int.natCast_mul, Int.natCast_mul]; ring
  have hdNegEq : dNegM = dNeg := by
    dsimp only [dNegM, dNeg]
    by_cases hlt : m0 < cIdx
    · have hb1 : Nat.blt m0 cIdx = true := Nat.blt_eq.mpr hlt
      rw [hb1, Bool.true_and] at hNoCross
      have hgt : m0 + 255 < cIdx := by
        by_contra hle; have := Nat.ble_eq.mpr (Nat.le_of_not_lt hle); rw [nat_add_eq] at hNoCross; rw [this] at hNoCross; cases hNoCross
      have hmlt : m < cIdx := by omega
      rw [Nat.blt_eq.mpr hmlt, hb1]
    · have hb1 : Nat.blt m0 cIdx = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
      have hb2 : Nat.blt m cIdx = false := Bool.eq_false_iff.mpr fun hc => hlt (lt_of_le_of_lt hm0 (Nat.blt_eq.mp hc))
      rw [hb1, hb2]
  refine ⟨?_, hdNegEq⟩
  have ht0Mod : ∀ x : Nat, ((Nat.land x MASK96 : Nat) : Int) ≡ (x : Int) [ZMOD (2 ^ 96 : Int)] := fun x => by
    rw [hlandMod, Int.natCast_emod]; exact Int.mod_modEq _ _
  have hBias0 : (BIAS_T : Int) ≡ 0 [ZMOD (2 ^ 96 : Int)] := Int.modEq_zero_iff_dvd.mpr hM
  dsimp only [turnsLeaf, turnsDirect]
  rw [hdNegEq, hlandMod]
  by_cases hlt : m0 < cIdx
  · have hb0 : Nat.blt m0 cIdx = true := Nat.blt_eq.mpr hlt
    have hb : dNeg = true := hb0
    have hbm : Nat.blt m cIdx = true := hb ▸ hdNegEq
    have hgt : m0 + 255 < cIdx := by
      rw [hb0, Bool.true_and] at hNoCross
      by_contra hle; have := Nat.ble_eq.mpr (Nat.le_of_not_lt hle); rw [nat_add_eq] at hNoCross; rw [this] at hNoCross; cases hNoCross
    simp only [hb, hb0, ite_true] at hShift0 ⊢
    simp only [hbm, ite_true] at hShiftM
    rw [hlandMod]
    apply hModEq
    have hsub0 : lin0 + quad0 ≤ qp.c0TBias := by
      have h1 : lin0 + quad0 < BIAS_T := by
        dsimp only [lin0, quad0, d0Abs]; rw [hb]; simp only [ite_true]; exact hShift0
      omega
    have hsubM : linM + quadM ≤ qp.c0TBias := by
      have h1 : linM + quadM < BIAS_T := by
        dsimp only [linM, quadM, dAbsM]; rw [hdNegEq, hb]; simp only [ite_true]; exact hShiftM
      omega
    have hdAbsEq : (dAbsM : Int) = (d0Abs : Int) - (d : Int) := by
      dsimp only [dAbsM, d0Abs, d]; rw [hdNegEq, hb]; simp only [ite_true, nat_sub_eq]; omega
    have ht0Z : (t0 : Int) ≡ (qp.c0TBias : Int) - ((lin0 : Int) + (quad0 : Int)) [ZMOD (2 ^ 96 : Int)] := by
      have h1 : t0 = Nat.land (Nat.sub qp.c0TBias (Nat.add lin0 quad0)) MASK96 := by dsimp only [t0]; rw [hb]; simp
      rw [h1]
      have h2 := ht0Mod (Nat.sub qp.c0TBias (Nat.add lin0 quad0))
      rw [nat_sub_eq, nat_add_eq, Int.natCast_sub hsub0, Int.natCast_add] at h2; exact h2
    have homZ : (omega0 : Int) ≡ (qp.c1T96 : Int) + 2 * (qp.c2T96 : Int) * (d0Abs : Int) [ZMOD (2 ^ 96 : Int)] := by
      have h1 : omega0 = Nat.land (Nat.add qp.c1T96 twoc2d) MASK96 := by dsimp only [omega0]; rw [hb]; simp
      rw [h1]
      have h2 := ht0Mod (Nat.add qp.c1T96 twoc2d)
      rw [nat_add_eq, Int.natCast_add, htwoc2] at h2; exact h2
    have hL : ((Nat.sub (Nat.add t0Bias (Nat.mul d omega0)) (Nat.mul (Nat.mul d d) qp.c2T96) : Nat) : Int) ≡
        ((qp.c0TBias : Int) - ((lin0 : Int) + (quad0 : Int))) +
          (d : Int) * ((qp.c1T96 : Int) + 2 * (qp.c2T96 : Int) * (d0Abs : Int)) -
          (d : Int) * (d : Int) * (qp.c2T96 : Int) [ZMOD (2 ^ 96 : Int)] := by
      rw [nat_sub_eq, nat_add_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq, Int.natCast_sub hd2Le, Int.natCast_add,
        Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
      dsimp only [t0Bias]; rw [nat_add_eq, Int.natCast_add]
      have htb : (t0 : Int) + (BIAS_T : Int) ≡ (qp.c0TBias : Int) - ((lin0 : Int) + (quad0 : Int)) [ZMOD (2 ^ 96 : Int)] := by
        simpa [add_zero] using ht0Z.add hBias0
      exact (htb.add (Int.ModEq.mul_left (d : Int) homZ)).sub_right _
    have hR : ((Nat.sub qp.c0TBias (Nat.add linM quadM) : Nat) : Int) =
        ((qp.c0TBias : Int) - ((lin0 : Int) + (quad0 : Int))) +
          (d : Int) * ((qp.c1T96 : Int) + 2 * (qp.c2T96 : Int) * (d0Abs : Int)) -
          (d : Int) * (d : Int) * (qp.c2T96 : Int) := by
      rw [nat_sub_eq, nat_add_eq, Int.natCast_sub hsubM, Int.natCast_add]
      dsimp only [linM, quadM, lin0, quad0]
      simp only [nat_mul_eq, Int.natCast_mul, hdAbsEq]; ring
    rw [hR]; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hL
  · have hb0 : Nat.blt m0 cIdx = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
    have hb : dNeg = false := hb0
    have hbm : Nat.blt m cIdx = false := hb ▸ hdNegEq
    simp only [hb, hb0, Bool.false_eq_true, ite_false] at hShift0 h2c2d ⊢
    simp only [hbm, Bool.false_eq_true, ite_false] at hShiftM
    rw [hlandMod]
    apply hModEq
    have hsub0 : quad0 ≤ qp.c0TBias + lin0 := by
      have h1 : lin0 + quad0 < BIAS_T := by
        dsimp only [lin0, quad0, d0Abs]; rw [hb]; simp only [Bool.false_eq_true, ite_false]; exact hShift0
      omega
    have hsubM : quadM ≤ qp.c0TBias + linM := by
      have h1 : linM + quadM < BIAS_T := by
        dsimp only [linM, quadM, dAbsM]; rw [hdNegEq, hb]; simp only [Bool.false_eq_true, ite_false]; exact hShiftM
      omega
    have hsubOm : twoc2d ≤ BIAS_T + qp.c1T96 := by
      have h1 : twoc2d ≤ BIAS_T := by
        dsimp only [twoc2d, d0Abs]; rw [hb]; simp only [Bool.false_eq_true, ite_false]; exact h2c2d
      omega
    have hdAbsEq : (dAbsM : Int) = (d0Abs : Int) + (d : Int) := by
      dsimp only [dAbsM, d0Abs, d]; rw [hdNegEq, hb]; simp only [Bool.false_eq_true, ite_false, nat_sub_eq]; omega
    have ht0Z : (t0 : Int) ≡ (qp.c0TBias : Int) + (lin0 : Int) - (quad0 : Int) [ZMOD (2 ^ 96 : Int)] := by
      have h1 : t0 = Nat.land (Nat.sub (Nat.add qp.c0TBias lin0) quad0) MASK96 := by dsimp only [t0]; rw [hb]; simp
      rw [h1]
      have h2 := ht0Mod (Nat.sub (Nat.add qp.c0TBias lin0) quad0)
      rw [nat_sub_eq, nat_add_eq, Int.natCast_sub hsub0, Int.natCast_add] at h2; exact h2
    have homZ : (omega0 : Int) ≡ (qp.c1T96 : Int) - 2 * (qp.c2T96 : Int) * (d0Abs : Int) [ZMOD (2 ^ 96 : Int)] := by
      have h1 : omega0 = Nat.land (Nat.sub (Nat.add BIAS_T qp.c1T96) twoc2d) MASK96 := by dsimp only [omega0]; rw [hb]; simp
      rw [h1]
      have h2 := ht0Mod (Nat.sub (Nat.add BIAS_T qp.c1T96) twoc2d)
      rw [nat_sub_eq, nat_add_eq, Int.natCast_sub hsubOm, Int.natCast_add, htwoc2] at h2
      have h3 : (BIAS_T : Int) + (qp.c1T96 : Int) - 2 * (qp.c2T96 : Int) * (d0Abs : Int) ≡
          (qp.c1T96 : Int) - 2 * (qp.c2T96 : Int) * (d0Abs : Int) [ZMOD (2 ^ 96 : Int)] := by
        simpa [zero_add] using (hBias0.add_right (qp.c1T96 : Int)).sub_right (2 * (qp.c2T96 : Int) * (d0Abs : Int))
      exact h2.trans h3
    have hL : ((Nat.sub (Nat.add t0Bias (Nat.mul d omega0)) (Nat.mul (Nat.mul d d) qp.c2T96) : Nat) : Int) ≡
        ((qp.c0TBias : Int) + (lin0 : Int) - (quad0 : Int)) +
          (d : Int) * ((qp.c1T96 : Int) - 2 * (qp.c2T96 : Int) * (d0Abs : Int)) -
          (d : Int) * (d : Int) * (qp.c2T96 : Int) [ZMOD (2 ^ 96 : Int)] := by
      rw [nat_sub_eq, nat_add_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq, Int.natCast_sub hd2Le, Int.natCast_add,
        Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
      dsimp only [t0Bias]; rw [nat_add_eq, Int.natCast_add]
      have htb : (t0 : Int) + (BIAS_T : Int) ≡ (qp.c0TBias : Int) + (lin0 : Int) - (quad0 : Int) [ZMOD (2 ^ 96 : Int)] := by
        simpa [add_zero] using ht0Z.add hBias0
      exact (htb.add (Int.ModEq.mul_left (d : Int) homZ)).sub_right _
    have hR : ((Nat.sub (Nat.add qp.c0TBias linM) quadM : Nat) : Int) =
        ((qp.c0TBias : Int) + (lin0 : Int) - (quad0 : Int)) +
          (d : Int) * ((qp.c1T96 : Int) - 2 * (qp.c2T96 : Int) * (d0Abs : Int)) -
          (d : Int) * (d : Int) * (qp.c2T96 : Int) := by
      rw [nat_sub_eq, nat_add_eq, Int.natCast_sub hsubM, Int.natCast_add]
      dsimp only [linM, quadM, lin0, quad0]
      simp only [nat_mul_eq, Int.natCast_mul, hdAbsEq]; ring
    rw [hR]; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hL

/-! ### 3b. Cubic Taylor Bound & `buildWindowPhaseQuadPlan` Soundness -/

private theorem abs_cubic_of_deriv3 {t0 tc M : ℝ} (htc : t0 ≤ tc) (_hM : 0 ≤ M)
    {g g1 g2 g3 : ℝ → ℝ}
    (hg0 : g tc = 0) (hg10 : g1 tc = 0) (hg20 : g2 tc = 0)
    (hd1 : ∀ s ∈ Set.Ici t0, HasDerivAt g (g1 s) s)
    (hd2 : ∀ s ∈ Set.Ici t0, HasDerivAt g1 (g2 s) s)
    (hd3 : ∀ s ∈ Set.Ici t0, HasDerivAt g2 (g3 s) s)
    (hb3 : ∀ s ∈ Set.Ici t0, |g3 s| ≤ M) :
    ∀ s ∈ Set.Ici t0, |g s| ≤ (M / 6) * |s - tc| ^ 3 := by
  have hg2Le : ∀ s ∈ Set.Ici t0, |g2 s| ≤ M * |s - tc| := by
    intro s hs
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g2) (f' := g3) (s := Set.Ici t0) (C := M)
      (fun x hx => (hd3 x hx).hasDerivWithinAt) (fun x hx => by simpa [Real.norm_eq_abs] using hb3 x hx)
      (convex_Ici t0) htc hs
    simpa [hg20, Real.norm_eq_abs] using h
  have hg1Le : ∀ s ∈ Set.Ici t0, |g1 s| ≤ (M / 2) * (s - tc) ^ 2 := by
    intro s hs
    rcases le_total tc s with hge | hle
    · have hmono1 : MonotoneOn (fun x => g1 x + (M / 2) * (x - tc) ^ 2) (Set.Ici tc) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => g2 x + M * (x - tc)) (convex_Ici tc) ?_ ?_ ?_
        · intro x hx
          exact ((hd2 x (htc.trans hx)).continuousAt.add
            (((continuousAt_id.sub continuousAt_const).pow 2).const_mul (M / 2))).continuousWithinAt
        · intro x hx
          have hx' : tc ≤ x := interior_subset hx
          have h1 := hd2 x (htc.trans hx')
          have h2 : HasDerivAt (fun y : ℝ => (M / 2) * (y - tc) ^ 2) (M * (x - tc)) x :=
            ((((hasDerivAt_id x).sub_const tc).pow 2).const_mul (M / 2)).congr_deriv (by norm_num; ring)
          exact (h1.add h2).hasDerivWithinAt
        · intro x hx
          have hx' : tc ≤ x := interior_subset hx
          have hbd := (abs_le.mp (hg2Le x (htc.trans hx'))).1
          rw [abs_of_nonneg (sub_nonneg.mpr hx')] at hbd; linarith
      have hanti2 : AntitoneOn (fun x => g1 x - (M / 2) * (x - tc) ^ 2) (Set.Ici tc) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => g2 x - M * (x - tc)) (convex_Ici tc) ?_ ?_ ?_
        · intro x hx
          exact ((hd2 x (htc.trans hx)).continuousAt.sub
            (((continuousAt_id.sub continuousAt_const).pow 2).const_mul (M / 2))).continuousWithinAt
        · intro x hx
          have hx' : tc ≤ x := interior_subset hx
          have h1 := hd2 x (htc.trans hx')
          have h2 : HasDerivAt (fun y : ℝ => (M / 2) * (y - tc) ^ 2) (M * (x - tc)) x :=
            ((((hasDerivAt_id x).sub_const tc).pow 2).const_mul (M / 2)).congr_deriv (by norm_num; ring)
          exact (h1.sub h2).hasDerivWithinAt
        · intro x hx
          have hx' : tc ≤ x := interior_subset hx
          have hbd := (abs_le.mp (hg2Le x (htc.trans hx'))).2
          rw [abs_of_nonneg (sub_nonneg.mpr hx')] at hbd; linarith
      have h1 := hmono1 (Set.mem_Ici.mpr le_rfl) hge hge
      have h2 := hanti2 (Set.mem_Ici.mpr le_rfl) hge hge
      simp only [hg10, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h1 h2
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · have hanti1 : AntitoneOn (fun x => g1 x + (M / 2) * (tc - x) ^ 2) (Set.Icc t0 tc) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => g2 x + -(M * (tc - x))) (convex_Icc t0 tc) ?_ ?_ ?_
        · intro x hx
          exact ((hd2 x hx.1).continuousAt.add
            (((continuousAt_const.sub continuousAt_id).pow 2).const_mul (M / 2))).continuousWithinAt
        · intro x hx
          have hx' : x ∈ Set.Icc t0 tc := interior_subset hx
          have h1 := hd2 x hx'.1
          have h2 : HasDerivAt (fun y : ℝ => (M / 2) * (tc - y) ^ 2) (-(M * (tc - x))) x :=
            ((((hasDerivAt_const x tc).sub (hasDerivAt_id x)).pow 2).const_mul (M / 2)).congr_deriv (by norm_num; ring)
          exact (h1.add h2).hasDerivWithinAt
        · intro x hx
          have hx' : x ∈ Set.Icc t0 tc := interior_subset hx
          have hbd := (abs_le.mp (hg2Le x hx'.1)).2
          rw [abs_of_nonpos (sub_nonpos.mpr hx'.2)] at hbd; linarith
      have hmono2 : MonotoneOn (fun x => g1 x - (M / 2) * (tc - x) ^ 2) (Set.Icc t0 tc) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => g2 x - -(M * (tc - x))) (convex_Icc t0 tc) ?_ ?_ ?_
        · intro x hx
          exact ((hd2 x hx.1).continuousAt.sub
            (((continuousAt_const.sub continuousAt_id).pow 2).const_mul (M / 2))).continuousWithinAt
        · intro x hx
          have hx' : x ∈ Set.Icc t0 tc := interior_subset hx
          have h1 := hd2 x hx'.1
          have h2 : HasDerivAt (fun y : ℝ => (M / 2) * (tc - y) ^ 2) (-(M * (tc - x))) x :=
            ((((hasDerivAt_const x tc).sub (hasDerivAt_id x)).pow 2).const_mul (M / 2)).congr_deriv (by norm_num; ring)
          exact (h1.sub h2).hasDerivWithinAt
        · intro x hx
          have hx' : x ∈ Set.Icc t0 tc := interior_subset hx
          have hbd := (abs_le.mp (hg2Le x hx'.1)).1
          rw [abs_of_nonpos (sub_nonpos.mpr hx'.2)] at hbd; linarith
      have h1 := hanti1 ⟨hs, hle⟩ ⟨htc, le_rfl⟩ hle
      have h2 := hmono2 ⟨hs, hle⟩ ⟨htc, le_rfl⟩ hle
      simp only [hg10, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h1 h2
      have hsq : (tc - s) ^ 2 = (s - tc) ^ 2 := by ring
      rw [hsq] at h1 h2; rw [abs_le]; exact ⟨by linarith, by linarith⟩
  intro s hs
  rcases le_total tc s with hge | hle
  · have hmono1 : MonotoneOn (fun x => g x + (M / 6) * (x - tc) ^ 3) (Set.Ici tc) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => g1 x + (M / 2) * (x - tc) ^ 2) (convex_Ici tc) ?_ ?_ ?_
      · intro x hx
        exact ((hd1 x (htc.trans hx)).continuousAt.add
          (((continuousAt_id.sub continuousAt_const).pow 3).const_mul (M / 6))).continuousWithinAt
      · intro x hx
        have hx' : tc ≤ x := interior_subset hx
        have h1 := hd1 x (htc.trans hx')
        have h2 : HasDerivAt (fun y : ℝ => (M / 6) * (y - tc) ^ 3) ((M / 2) * (x - tc) ^ 2) x :=
          ((((hasDerivAt_id x).sub_const tc).pow 3).const_mul (M / 6)).congr_deriv (by norm_num; ring)
        exact (h1.add h2).hasDerivWithinAt
      · intro x hx
        have hbd := (abs_le.mp (hg1Le x (htc.trans (interior_subset hx)))).1; linarith
    have hanti2 : AntitoneOn (fun x => g x - (M / 6) * (x - tc) ^ 3) (Set.Ici tc) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => g1 x - (M / 2) * (x - tc) ^ 2) (convex_Ici tc) ?_ ?_ ?_
      · intro x hx
        exact ((hd1 x (htc.trans hx)).continuousAt.sub
          (((continuousAt_id.sub continuousAt_const).pow 3).const_mul (M / 6))).continuousWithinAt
      · intro x hx
        have hx' : tc ≤ x := interior_subset hx
        have h1 := hd1 x (htc.trans hx')
        have h2 : HasDerivAt (fun y : ℝ => (M / 6) * (y - tc) ^ 3) ((M / 2) * (x - tc) ^ 2) x :=
          ((((hasDerivAt_id x).sub_const tc).pow 3).const_mul (M / 6)).congr_deriv (by norm_num; ring)
        exact (h1.sub h2).hasDerivWithinAt
      · intro x hx
        have hbd := (abs_le.mp (hg1Le x (htc.trans (interior_subset hx)))).2; linarith
    have h1 := hmono1 (Set.mem_Ici.mpr le_rfl) hge hge
    have h2 := hanti2 (Set.mem_Ici.mpr le_rfl) hge hge
    simp only [hg0, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h1 h2
    rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_le]; exact ⟨by linarith, by linarith⟩
  · have hanti1 : AntitoneOn (fun x => g x + (M / 6) * (tc - x) ^ 3) (Set.Icc t0 tc) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => g1 x + -((M / 2) * (tc - x) ^ 2)) (convex_Icc t0 tc) ?_ ?_ ?_
      · intro x hx
        exact ((hd1 x hx.1).continuousAt.add
          (((continuousAt_const.sub continuousAt_id).pow 3).const_mul (M / 6))).continuousWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc t0 tc := interior_subset hx
        have h1 := hd1 x hx'.1
        have h2 : HasDerivAt (fun y : ℝ => (M / 6) * (tc - y) ^ 3) (-((M / 2) * (tc - x) ^ 2)) x :=
          ((((hasDerivAt_const x tc).sub (hasDerivAt_id x)).pow 3).const_mul (M / 6)).congr_deriv (by norm_num; ring)
        exact (h1.add h2).hasDerivWithinAt
      · intro x hx
        have hbd := (abs_le.mp (hg1Le x (interior_subset hx).1)).2
        have hsq : (tc - x) ^ 2 = (x - tc) ^ 2 := by ring
        rw [hsq]; linarith
    have hmono2 : MonotoneOn (fun x => g x - (M / 6) * (tc - x) ^ 3) (Set.Icc t0 tc) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => g1 x - -((M / 2) * (tc - x) ^ 2)) (convex_Icc t0 tc) ?_ ?_ ?_
      · intro x hx
        exact ((hd1 x hx.1).continuousAt.sub
          (((continuousAt_const.sub continuousAt_id).pow 3).const_mul (M / 6))).continuousWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc t0 tc := interior_subset hx
        have h1 := hd1 x hx'.1
        have h2 : HasDerivAt (fun y : ℝ => (M / 6) * (tc - y) ^ 3) (-((M / 2) * (tc - x) ^ 2)) x :=
          ((((hasDerivAt_const x tc).sub (hasDerivAt_id x)).pow 3).const_mul (M / 6)).congr_deriv (by norm_num; ring)
        exact (h1.sub h2).hasDerivWithinAt
      · intro x hx
        have hbd := (abs_le.mp (hg1Le x (interior_subset hx).1)).1
        have hsq : (tc - x) ^ 2 = (x - tc) ^ 2 := by ring
        rw [hsq]; linarith
    have h1 := hanti1 ⟨hs, hle⟩ ⟨htc, le_rfl⟩ hle
    have h2 := hmono2 ⟨hs, hle⟩ ⟨htc, le_rfl⟩ hle
    simp only [hg0, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h1 h2
    rw [abs_of_nonpos (sub_nonpos.mpr hle), show -(s - tc) = tc - s by ring, abs_le]
    exact ⟨by linarith, by linarith⟩

/-- Exact cubic remainder bound for the logarithmic part of `riemannSiegelThetaApproximant 2 0`:
    `|(t/4) log(u(t)/u(tc)) - (t - tc)/2 - (t - tc)²/(4 tc)| ≤ (1/2) Δ / t0² + Δ³ / (12 t0²)`
    whenever `100 ≤ t0 ≤ tc, t` and `|t - tc| ≤ Δ ≤ t0`. -/
private theorem psi_cubic_bound {t0 tc t Δ : ℝ} (ht0 : 100 ≤ t0) (htc : t0 ≤ tc) (ht : t0 ≤ t)
    (hΔ0 : 0 ≤ Δ) (hΔLe : Δ ≤ t0) (hd : |t - tc| ≤ Δ) :
    |(t / 4) * Real.log ((1 / 16 + t ^ 2 / 4) / (1 / 16 + tc ^ 2 / 4)) -
      (t - tc) / 2 - (t - tc) ^ 2 / (4 * tc)| ≤
      (1 / 2) * Δ / t0 ^ 2 + Δ ^ 3 / (12 * t0 ^ 2) := by
  have ht0Pos : 0 < t0 := by linarith
  have htcPos : 0 < tc := by linarith
  have htcGe : 100 ≤ tc := ht0.trans htc
  set u : ℝ → ℝ := fun s => 1 / 16 + s ^ 2 / 4
  have huPos : ∀ s : ℝ, 0 < u s := fun s => by dsimp only [u]; positivity
  set c1 : ℝ := -(1 / (2 * (1 + 4 * tc ^ 2)))
  set c2 : ℝ := (4 * tc ^ 2 - 1) / (2 * tc * (1 + 4 * tc ^ 2) ^ 2)
  set g : ℝ → ℝ := fun s =>
    (s / 4) * Real.log (u s / u tc) - (s - tc) / 2 - (s - tc) ^ 2 / (4 * tc) -
      c1 * (s - tc) - (c2 / 2) * (s - tc) ^ 2
  set g1 : ℝ → ℝ := fun s =>
    (1 / 4) * Real.log (u s / u tc) - 1 / (2 * (1 + 4 * s ^ 2)) - (s - tc) / (2 * tc) -
      c1 - c2 * (s - tc)
  set g2 : ℝ → ℝ := fun s =>
    (6 * s + 8 * s ^ 3) / (1 + 4 * s ^ 2) ^ 2 - 1 / (2 * tc) - c2
  set g3 : ℝ → ℝ := fun s => (6 - 48 * s ^ 2 - 32 * s ^ 4) / (1 + 4 * s ^ 2) ^ 3
  have hg0 : g tc = 0 := by
    dsimp only [g]; rw [div_self (huPos tc).ne', Real.log_one]; ring
  have hg10 : g1 tc = 0 := by
    dsimp only [g1, c1]; rw [div_self (huPos tc).ne', Real.log_one]; ring
  have hg20 : g2 tc = 0 := by
    dsimp only [g2, c2]
    have hden : 1 + 4 * tc ^ 2 ≠ 0 := by positivity
    field_simp [htcPos.ne', hden]; ring
  have hdLog : ∀ s : ℝ, HasDerivAt (fun x => Real.log (u x / u tc)) ((8 * s) / (1 + 4 * s ^ 2)) s := by
    intro s
    have h1 : HasDerivAt (fun x => u x / u tc) ((s / 2) / u tc) s := by
      have hu : HasDerivAt u (s / 2) s :=
        ((hasDerivAt_const s (1 / 16 : ℝ)).add (((hasDerivAt_id s).pow 2).div_const 4)).congr_deriv (by norm_num; ring)
      exact hu.div_const (u tc)
    have h2 := h1.log (div_pos (huPos s) (huPos tc)).ne'
    convert h2 using 1
    dsimp only [u]
    have hden : 1 + 4 * s ^ 2 ≠ 0 := by positivity
    have huc : 1 / 16 + tc ^ 2 / 4 ≠ 0 := by positivity
    field_simp [hden, huc]; ring
  have hd1 : ∀ s ∈ Set.Ici t0, HasDerivAt g (g1 s) s := by
    intro s _
    have hA : HasDerivAt (fun x => (x / 4) * Real.log (u x / u tc))
        ((1 / 4) * Real.log (u s / u tc) + (s / 4) * ((8 * s) / (1 + 4 * s ^ 2))) s :=
      (((hasDerivAt_id s).div_const 4).mul (hdLog s)).congr_deriv (by simp only [id_eq])
    have hB : HasDerivAt (fun x => (x - tc) / 2) (1 / 2) s :=
      ((hasDerivAt_id s).sub_const tc).div_const 2
    have hC : HasDerivAt (fun x => (x - tc) ^ 2 / (4 * tc)) ((s - tc) / (2 * tc)) s :=
      ((((hasDerivAt_id s).sub_const tc).pow 2).div_const (4 * tc)).congr_deriv (by norm_num; field_simp [htcPos.ne']; ring)
    have hD : HasDerivAt (fun x => c1 * (x - tc)) c1 s :=
      (((hasDerivAt_id s).sub_const tc).const_mul c1).congr_deriv (by ring)
    have hE : HasDerivAt (fun x => (c2 / 2) * (x - tc) ^ 2) (c2 * (s - tc)) s :=
      ((((hasDerivAt_id s).sub_const tc).pow 2).const_mul (c2 / 2)).congr_deriv (by norm_num; ring)
    convert (((hA.sub hB).sub hC).sub hD).sub hE using 1
    dsimp only [g1]
    have hden : 1 + 4 * s ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hd2 : ∀ s ∈ Set.Ici t0, HasDerivAt g1 (g2 s) s := by
    intro s _
    have hA : HasDerivAt (fun x => (1 / 4) * Real.log (u x / u tc)) ((1 / 4) * ((8 * s) / (1 + 4 * s ^ 2))) s :=
      (hdLog s).const_mul (1 / 4)
    have hden : 1 + 4 * s ^ 2 ≠ 0 := by positivity
    have hB : HasDerivAt (fun x => 1 / (2 * (1 + 4 * x ^ 2))) (-(16 * s) / (2 * (1 + 4 * s ^ 2)) ^ 2) s := by
      have hd : HasDerivAt (fun x => 2 * (1 + 4 * x ^ 2)) (16 * s) s :=
        (((hasDerivAt_const s (1 : ℝ)).add (((hasDerivAt_id s).pow 2).const_mul 4)).const_mul 2).congr_deriv (by norm_num; ring)
      exact ((hasDerivAt_const s (1 : ℝ)).div hd (by positivity)).congr_deriv (by ring)
    have hC : HasDerivAt (fun x => (x - tc) / (2 * tc)) (1 / (2 * tc)) s :=
      ((hasDerivAt_id s).sub_const tc).div_const (2 * tc)
    have hD : HasDerivAt (fun _ : ℝ => c1) 0 s := hasDerivAt_const s c1
    have hE : HasDerivAt (fun x => c2 * (x - tc)) c2 s :=
      (((hasDerivAt_id s).sub_const tc).const_mul c2).congr_deriv (by ring)
    convert (((hA.sub hB).sub hC).sub hD).sub hE using 1
    dsimp only [g2]; field_simp [hden, htcPos.ne']; ring
  have hd3 : ∀ s ∈ Set.Ici t0, HasDerivAt g2 (g3 s) s := by
    intro s _
    have hden : 1 + 4 * s ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun x => 6 * x + 8 * x ^ 3) (6 + 24 * s ^ 2) s :=
      (((hasDerivAt_id s).const_mul 6).add (((hasDerivAt_id s).pow 3).const_mul 8)).congr_deriv (by norm_num; ring)
    have hdenD : HasDerivAt (fun x => (1 + 4 * x ^ 2) ^ 2) (16 * s * (1 + 4 * s ^ 2)) s := by
      have h1 : HasDerivAt (fun x => 1 + 4 * x ^ 2) (8 * s) s :=
        ((hasDerivAt_const s (1 : ℝ)).add (((hasDerivAt_id s).pow 2).const_mul 4)).congr_deriv (by norm_num; ring)
      exact (h1.pow 2).congr_deriv (by norm_num; ring)
    have hA := hnum.div hdenD (by positivity)
    convert (hA.sub (hasDerivAt_const s (1 / (2 * tc)))).sub (hasDerivAt_const s c2) using 1
    dsimp only [g3]; field_simp [hden]; ring
  set M : ℝ := 1 / (2 * t0 ^ 2) + 1 / (2 * t0 ^ 4)
  have hM0 : 0 ≤ M := by dsimp only [M]; positivity
  have hb3 : ∀ s ∈ Set.Ici t0, |g3 s| ≤ M := by
    intro s hs
    have hsGe : 100 ≤ s := ht0.trans hs
    have hsPos : 0 < s := by linarith
    dsimp only [g3]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + 4 * s ^ 2) ^ 3)]
    have hneg : 6 - 48 * s ^ 2 - 32 * s ^ 4 ≤ 0 := by nlinarith only [hsGe, sq_nonneg s]
    rw [abs_of_nonpos hneg]
    have hstep1 : -(6 - 48 * s ^ 2 - 32 * s ^ 4) / (1 + 4 * s ^ 2) ^ 3 ≤ (s ^ 2 + 1) / (2 * s ^ 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : (s ^ 2 + 1) * (1 + 4 * s ^ 2) ^ 3 - -(6 - 48 * s ^ 2 - 32 * s ^ 4) * (2 * s ^ 4) =
          16 * s ^ 6 + 72 * s ^ 4 + 13 * s ^ 2 + 1 := by ring
      have hpos : 0 ≤ 16 * s ^ 6 + 72 * s ^ 4 + 13 * s ^ 2 + 1 := by positivity
      linarith
    have hstep2 : (s ^ 2 + 1) / (2 * s ^ 4) = 1 / (2 * s ^ 2) + 1 / (2 * s ^ 4) := by
      field_simp [hsPos.ne']
    have hle0 : t0 ≤ s := hs
    have hsq : t0 ^ 2 ≤ s ^ 2 := by nlinarith only [ht0Pos, hle0]
    have hq4 : t0 ^ 4 ≤ s ^ 4 := by nlinarith only [sq_nonneg t0, hsq]
    have hle1 : 1 / (2 * s ^ 2) ≤ 1 / (2 * t0 ^ 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have hle2 : 1 / (2 * s ^ 4) ≤ 1 / (2 * t0 ^ 4) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    linarith
  have hgBd := abs_cubic_of_deriv3 htc hM0 hg0 hg10 hg20 hd1 hd2 hd3 hb3 t ht
  have hgBdΔ : |g t| ≤ Δ ^ 3 / (12 * t0 ^ 2) + (1 / 12) * Δ / t0 ^ 2 := by
    have hpow : |t - tc| ^ 3 ≤ Δ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hd 3
    have h1 : (M / 6) * |t - tc| ^ 3 ≤ (M / 6) * Δ ^ 3 := mul_le_mul_of_nonneg_left hpow (by positivity)
    have h2 : (M / 6) * Δ ^ 3 = Δ ^ 3 / (12 * t0 ^ 2) + Δ ^ 3 / (12 * t0 ^ 4) := by dsimp only [M]; ring
    have h3 : Δ ^ 3 / (12 * t0 ^ 4) ≤ (1 / 12) * Δ / t0 ^ 2 := by
      have hΔ2 : Δ ^ 2 ≤ t0 ^ 2 := by nlinarith only [hΔ0, hΔLe]
      have hΔ3 : Δ ^ 3 ≤ Δ * t0 ^ 2 := by nlinarith only [hΔ0, hΔ2]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hΔ3, sq_nonneg t0]
    linarith
  have hc1Bd : |c1 * (t - tc)| ≤ (1 / 8) * Δ / t0 ^ 2 := by
    dsimp only [c1]; rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (1 + 4 * tc ^ 2)))]
    have hden : 8 * t0 ^ 2 ≤ 2 * (1 + 4 * tc ^ 2) := by nlinarith only [ht0Pos, htc]
    calc (1 / (2 * (1 + 4 * tc ^ 2))) * |t - tc|
        ≤ (1 / (8 * t0 ^ 2)) * Δ := mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by positivity) hden) hd (abs_nonneg _) (by positivity)
      _ = (1 / 8) * Δ / t0 ^ 2 := by ring
  have hc2Bd : |(c2 / 2) * (t - tc) ^ 2| ≤ (1 / 16) * Δ / t0 ^ 2 := by
    dsimp only [c2]
    have hposC2 : 0 ≤ (4 * tc ^ 2 - 1) / (2 * tc * (1 + 4 * tc ^ 2) ^ 2) / 2 := by
      have : 0 ≤ 4 * tc ^ 2 - 1 := by nlinarith only [htcGe]
      positivity
    rw [abs_mul, abs_of_nonneg hposC2, abs_of_nonneg (sq_nonneg _)]
    have hc2Le : (4 * tc ^ 2 - 1) / (2 * tc * (1 + 4 * tc ^ 2) ^ 2) / 2 ≤ 1 / (16 * tc ^ 3) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 16 * tc ^ 4 ≤ (1 + 4 * tc ^ 2) ^ 2 := by nlinarith only [sq_nonneg tc]
      nlinarith only [htcPos, h1, sq_nonneg tc]
    have hsqLe : (t - tc) ^ 2 ≤ Δ ^ 2 := by
      rw [← sq_abs (t - tc)]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    have hΔtc : Δ ^ 2 ≤ Δ * tc := by nlinarith only [hΔ0, hΔLe, htc]
    calc _ ≤ (1 / (16 * tc ^ 3)) * (Δ * tc) := mul_le_mul hc2Le (hsqLe.trans hΔtc) (sq_nonneg _) (by positivity)
      _ = (1 / 16) * Δ / tc ^ 2 := by field_simp [htcPos.ne']
      _ ≤ (1 / 16) * Δ / t0 ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [ht0Pos, htc])
  have hrew : (t / 4) * Real.log (u t / u tc) - (t - tc) / 2 - (t - tc) ^ 2 / (4 * tc) =
      g t + c1 * (t - tc) + (c2 / 2) * (t - tc) ^ 2 := by dsimp only [g]; ring
  rw [show (1 / 16 + t ^ 2 / 4) / (1 / 16 + tc ^ 2 / 4) = u t / u tc from rfl, hrew]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  have hpos : 0 ≤ Δ / t0 ^ 2 := by positivity
  linarith [show (1 / 12 : ℝ) * Δ / t0 ^ 2 + (1 / 8) * Δ / t0 ^ 2 + (1 / 16) * Δ / t0 ^ 2 ≤ (1 / 2) * Δ / t0 ^ 2 by
    rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc]; linarith]

private noncomputable def constTailV53 (t : ℝ) : ℝ :=
  1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * t))) +
  (t / 2) / (12 * (1 / 16 + t ^ 2 / 4)) -
  (3 * (1 / 16) * (t / 2) - (t / 2) ^ 3) / (360 * (1 / 16 + t ^ 2 / 4) ^ 3)

private theorem thetaApprox_eq_main_sub_constTailV53 {t : ℝ} (ht : 0 < t) :
    riemannSiegelThetaApproximant 2 0 t =
      t / 4 * Real.log (1 / 16 + t ^ 2 / 4) - t / 2 * (1 + Real.log Real.pi) - constTailV53 t := by
  rw [BSN.riemannSiegelThetaApproximant_two_zero ht]; unfold constTailV53; ring

private theorem arctan_sub_le_v53 (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.arctan) (f' := fun x => 1 / (1 + x ^ 2))
    (s := Set.univ) (C := 1)
    (fun x _ => (Real.hasDerivAt_arctan x).hasDerivWithinAt)
    (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (1 + x ^ 2))]
      exact div_le_one_of_le₀ (by nlinarith [sq_nonneg x]) (by positivity))
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using h

private theorem constTailV53_lip {t0 t tc Δ : ℝ} (ht0 : 100 ≤ t0) (ht : t0 ≤ t) (htc : t0 ≤ tc)
    (hΔ1 : 1 ≤ Δ) (hd : |t - tc| ≤ Δ) :
    |constTailV53 t - constTailV53 tc| ≤ (1 / 2) * Δ / t0 ^ 2 := by
  have ht0Pos : 0 < t0 := by linarith
  have htPos : 0 < t := by linarith
  have htcPos : 0 < tc := by linarith
  have h1 : |1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * t))) -
      1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * tc)))| ≤ (1 / 8) * Δ / t0 ^ 2 := by
    have heq : 1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * t))) -
        1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * tc))) =
        -(1 / 4) * (Real.arctan (1 / (2 * t)) - Real.arctan (1 / (2 * tc))) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have ha := arctan_sub_le_v53 (1 / (2 * t)) (1 / (2 * tc))
    have hdiff : 1 / (2 * t) - 1 / (2 * tc) = -(t - tc) / (2 * t * tc) := by
      field_simp [htPos.ne', htcPos.ne']; ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * t * tc)] at ha
    have hden : 2 * t0 ^ 2 ≤ 2 * t * tc := by nlinarith only [ht0Pos, ht, htc]
    have hbd : |t - tc| / (2 * t * tc) ≤ Δ / (2 * t0 ^ 2) :=
      (div_le_div_of_nonneg_right hd (by positivity)).trans (div_le_div_of_nonneg_left (by linarith) (by positivity) hden)
    linarith [show (1 / 4) * (Δ / (2 * t0 ^ 2)) = (1 / 8) * Δ / t0 ^ 2 by ring]
  have h2 : |(t / 2) / (12 * (1 / 16 + t ^ 2 / 4)) - (tc / 2) / (12 * (1 / 16 + tc ^ 2 / 4))| ≤
      (1 / 6) * Δ / t0 ^ 2 := by
    have hu1 : 0 < 1 + 4 * t ^ 2 := by positivity
    have hu2 : 0 < 1 + 4 * tc ^ 2 := by positivity
    have hrew : (t / 2) / (12 * (1 / 16 + t ^ 2 / 4)) - (tc / 2) / (12 * (1 / 16 + tc ^ 2 / 4)) =
        (2 / 3) * (t - tc) * (1 - 4 * t * tc) / ((1 + 4 * t ^ 2) * (1 + 4 * tc ^ 2)) := by
      have h16t : 12 * (1 / 16 + t ^ 2 / 4) = 3 / 4 * (1 + 4 * t ^ 2) := by ring
      have h16c : 12 * (1 / 16 + tc ^ 2 / 4) = 3 / 4 * (1 + 4 * tc ^ 2) := by ring
      rw [h16t, h16c]; field_simp [hu1.ne', hu2.ne']; ring
    rw [hrew, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3), abs_of_pos (mul_pos hu1 hu2)]
    have hnum : |1 - 4 * t * tc| ≤ 4 * t * tc := by
      rw [abs_of_neg (by nlinarith only [ht0, ht, htc])]; nlinarith only [ht0, ht, htc]
    have hden : 16 * t ^ 2 * tc ^ 2 ≤ (1 + 4 * t ^ 2) * (1 + 4 * tc ^ 2) := by nlinarith only [sq_nonneg t, sq_nonneg tc]
    have hnumLe : (2 / 3) * |t - tc| * |1 - 4 * t * tc| ≤ (2 / 3) * Δ * (4 * t * tc) :=
      mul_le_mul (by linarith) hnum (abs_nonneg _) (by linarith)
    calc _ ≤ ((2 / 3) * Δ * (4 * t * tc)) / (16 * t ^ 2 * tc ^ 2) := div_le_div₀ (by positivity) hnumLe (by positivity) hden
      _ = (1 / 6) * Δ / (t * tc) := by field_simp [htPos.ne', htcPos.ne']; ring
      _ ≤ (1 / 6) * Δ / t0 ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [ht0Pos, ht, htc])
  have hf3 : ∀ s : ℝ, t0 ≤ s →
      |(3 * (1 / 16) * (s / 2) - (s / 2) ^ 3) / (360 * (1 / 16 + s ^ 2 / 4) ^ 3)| ≤ (1 / 2000) * Δ / t0 ^ 2 := by
    intro s hs
    have hsPos : 0 < s := by linarith
    have hsGe : 100 ≤ s := by linarith
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 360 * (1 / 16 + s ^ 2 / 4) ^ 3)]
    have hnum : |3 * (1 / 16) * (s / 2) - (s / 2) ^ 3| ≤ s ^ 3 / 8 := by
      rw [abs_of_nonpos (by nlinarith only [hsGe, sq_nonneg s])]; nlinarith only [hsPos]
    have hden : 360 * (s ^ 2 / 4) ^ 3 ≤ 360 * (1 / 16 + s ^ 2 / 4) ^ 3 := by gcongr; linarith
    calc _ ≤ (s ^ 3 / 8) / (360 * (s ^ 2 / 4) ^ 3) := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 1 / (45 * s ^ 3) := by field_simp [hsPos.ne']; ring
      _ ≤ 1 / (45 * (100 * t0 ^ 2)) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          have h1 : t0 ^ 2 ≤ s ^ 2 := by nlinarith only [ht0Pos, hs]
          have h2 : 100 * t0 ^ 2 ≤ s * s ^ 2 := by nlinarith only [hsGe, h1, sq_nonneg t0]
          linarith [show s ^ 3 = s * s ^ 2 by ring]
      _ ≤ (1 / 2000) * Δ / t0 ^ 2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hΔ1, sq_nonneg t0]
  have h3 : |(3 * (1 / 16) * (t / 2) - (t / 2) ^ 3) / (360 * (1 / 16 + t ^ 2 / 4) ^ 3) -
      (3 * (1 / 16) * (tc / 2) - (tc / 2) ^ 3) / (360 * (1 / 16 + tc ^ 2 / 4) ^ 3)| ≤ (1 / 1000) * Δ / t0 ^ 2 := by
    have htri := (abs_sub _ _).trans (add_le_add (hf3 t ht) (hf3 tc htc))
    linarith [show (1 / 2000) * Δ / t0 ^ 2 + (1 / 2000) * Δ / t0 ^ 2 = (1 / 1000) * Δ / t0 ^ 2 by ring]
  have hsp : constTailV53 t - constTailV53 tc =
      (1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * t))) - 1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * tc)))) +
      ((t / 2) / (12 * (1 / 16 + t ^ 2 / 4)) - (tc / 2) / (12 * (1 / 16 + tc ^ 2 / 4))) -
      ((3 * (1 / 16) * (t / 2) - (t / 2) ^ 3) / (360 * (1 / 16 + t ^ 2 / 4) ^ 3) -
       (3 * (1 / 16) * (tc / 2) - (tc / 2) ^ 3) / (360 * (1 / 16 + tc ^ 2 / 4) ^ 3)) := by
    unfold constTailV53; ring
  rw [hsp]
  refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  have hpos : 0 ≤ Δ / t0 ^ 2 := by positivity
  linarith [show (1 / 8 : ℝ) * Δ / t0 ^ 2 + (1 / 6) * Δ / t0 ^ 2 + (1 / 1000) * Δ / t0 ^ 2 ≤ (1 / 2) * Δ / t0 ^ 2 by
    rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc]; linarith]

private theorem abs_log_sub_log_le_two_v53 {u v : ℝ} (hu : 1 / 2 ≤ u) (hv : 1 / 2 ≤ v) :
    |Real.log u - Real.log v| ≤ 2 * |u - v| := by
  have h1 : ∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b → Real.log b - Real.log a ≤ 2 * (b - a) := by
    intro a b ha hab
    have haPos : 0 < a := by linarith
    have hbPos : 0 < b := by linarith
    rw [← Real.log_div hbPos.ne' haPos.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos hbPos haPos)
    have hdiv : b / a - 1 = (b - a) / a := by field_simp [haPos.ne']
    rw [hdiv] at hle
    have h2 : (b - a) / a ≤ (b - a) / (1 / 2) := div_le_div_of_nonneg_left (by linarith) (by norm_num) ha
    linarith
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) huv)),
      abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h1 u v hu huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hvu)), abs_of_nonneg (by linarith)]
    exact h1 v u hv hvu

private theorem buildWindowThetaPlan_corr2_err_v53 {t2_96 uc96 : Nat} {tcR : ℝ}
    (htcGe100 : 100 ≤ tcR) (htcLe4e10 : tcR ≤ 40000000000)
    (ht2Eq : (t2_96 : ℝ) / Q96R = tcR / 2)
    (hucPosN : 0 < uc96)
    (hucErr : |(uc96 : ℝ) / Q96R - (1 / 16 + tcR ^ 2 / 4)| ≤ 1 / Q96R)
    (huc96Ge : 2499 * 2 ^ 96 ≤ uc96)
    (hcorr2True : Nat.shiftRight (Nat.mul t2_96 3) 4 <
      Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul t2_96 t2_96) 96) t2_96) 96) :
    let invUcRaw := Nat.div (Nat.shiftLeft 1 192) uc96
    let invUc3_96 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96) invUcRaw) 96
    let t2Cube := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul t2_96 t2_96) 96) t2_96) 96
    let t2Term := Nat.shiftRight (Nat.mul t2_96 3) 4
    let corr2Mag := Nat.div (Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96) 360
    |(corr2Mag : ℝ) / Q96R - ((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2)) / (360 * (1 / 16 + tcR ^ 2 / 4) ^ 3)| ≤
      1 / Q48R := by
  intro invUcRaw invUc3_96 t2Cube t2Term corr2Mag
  set ucR : ℝ := 1 / 16 + tcR ^ 2 / 4
  have hq96 : ((2 ^ 96 : Nat) : ℝ) = Q96R := rfl
  have hucGe : 2500 ≤ ucR := by dsimp only [ucR]; nlinarith only [htcGe100]
  have huc96Ge2 : (2499 : ℝ) ≤ (uc96 : ℝ) / Q96R := by
    have h1 : ((2499 * 2 ^ 96 : Nat) : ℝ) ≤ (uc96 : ℝ) := by exact_mod_cast huc96Ge
    rw [Nat.cast_mul, Nat.cast_ofNat, hq96] at h1
    exact (le_div_iff₀ Q96R_pos).mpr h1
  have hinvUcErr : |(invUcRaw : ℝ) / Q96R - 1 / ucR| ≤ 2 / Q96R := by
    have hdiv := abs_nat_div_sub_le (Nat.shiftLeft 1 192) uc96 hucPosN
    have h1 : |(invUcRaw : ℝ) / Q96R - 1 / ((uc96 : ℝ) / Q96R)| ≤ 1 / Q96R := by
      have heq : (invUcRaw : ℝ) / Q96R - 1 / ((uc96 : ℝ) / Q96R) =
          ((invUcRaw : ℝ) - ((Nat.shiftLeft 1 192 : Nat) : ℝ) / (uc96 : ℝ)) / Q96R := by
        rw [nat_shiftLeft_mul, one_mul, pow_192_eq_Q96R_sq]
        field_simp [Q96R_pos.ne', (Nat.cast_pos.mpr hucPosN).ne']
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hdiv Q96R_pos.le
    have h2 : |1 / ((uc96 : ℝ) / Q96R) - 1 / ucR| ≤ 1 / Q96R := by
      have hu1 : (0 : ℝ) < (uc96 : ℝ) / Q96R := div_pos (Nat.cast_pos.mpr hucPosN) Q96R_pos
      have heq : 1 / ((uc96 : ℝ) / Q96R) - 1 / ucR = (ucR - (uc96 : ℝ) / Q96R) / (((uc96 : ℝ) / Q96R) * ucR) := by
        field_simp [hu1.ne', (by linarith : ucR ≠ 0)]
      rw [heq, abs_div, abs_of_pos (mul_pos hu1 (by linarith)), abs_sub_comm]
      exact (div_le_self (abs_nonneg _) (by nlinarith only [huc96Ge2, hucGe])).trans hucErr
    exact (abs_sub_le ((invUcRaw : ℝ) / Q96R) (1 / ((uc96 : ℝ) / Q96R)) (1 / ucR)).trans (by linarith only [h1, h2])
  have hinvUcRawLe : (invUcRaw : ℝ) / Q96R ≤ 1 / ucR + 2 / Q96R := by linarith [(abs_le.mp hinvUcErr).2]
  have ht2CubeLe : (t2Cube : ℝ) / Q96R ≤ (tcR / 2) ^ 3 := by
    have h1 := (nat_shiftRight_bounds (Nat.mul (Nat.shiftRight (Nat.mul t2_96 t2_96) 96) t2_96) 96).1
    have h2 := (nat_shiftRight_bounds (Nat.mul t2_96 t2_96) 96).1
    rw [nat_mul_eq, Nat.cast_mul, hq96] at h1 h2
    have hsq : ((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R ≤ (tcR / 2) ^ 2 := by
      have : (t2_96 : ℝ) * (t2_96 : ℝ) / Q96R / Q96R = (tcR / 2) ^ 2 := by rw [← ht2Eq]; ring
      rw [← this]; exact div_le_div_of_nonneg_right h2 Q96R_pos.le
    have hcb : (t2Cube : ℝ) / Q96R ≤ ((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R * (tcR / 2) := by
      have : ((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) * (t2_96 : ℝ) / Q96R / Q96R =
          ((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R * (tcR / 2) := by rw [← ht2Eq]; ring
      rw [← this]; exact div_le_div_of_nonneg_right h1 Q96R_pos.le
    calc (t2Cube : ℝ) / Q96R ≤ (tcR / 2) ^ 2 * (tcR / 2) := hcb.trans (mul_le_mul_of_nonneg_right hsq (by linarith))
      _ = (tcR / 2) ^ 3 := by ring
  by_cases hbig : 100000 < tcR
  · have hinvLe : 1 / ucR + 2 / Q96R ≤ 5 / tcR ^ 2 := by
      have h1 : 1 / ucR ≤ 4 / tcR ^ 2 := by rw [div_le_div_iff₀ (by linarith) (by positivity)]; dsimp only [ucR]; linarith
      have h2 : 2 / Q96R ≤ 1 / tcR ^ 2 := by
        rw [div_le_div_iff₀ Q96R_pos (by positivity), one_mul]
        have hsq : tcR ^ 2 ≤ (40000000000 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) htcLe4e10 2
        linarith only [hsq, Q96R_ge_4e28]
      linarith [show 4 / tcR ^ 2 + 1 / tcR ^ 2 = 5 / tcR ^ 2 by ring]
    have hinvUc3Le : (invUc3_96 : ℝ) / Q96R ≤ (5 / tcR ^ 2) ^ 3 := by
      have h1 := (nat_shiftRight_bounds (Nat.mul (Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96) invUcRaw) 96).1
      have h2 := (nat_shiftRight_bounds (Nat.mul invUcRaw invUcRaw) 96).1
      rw [nat_mul_eq, Nat.cast_mul, hq96] at h1 h2
      have hsq : ((Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96 : Nat) : ℝ) / Q96R ≤ (5 / tcR ^ 2) ^ 2 := by
        have heq : (invUcRaw : ℝ) * (invUcRaw : ℝ) / Q96R / Q96R = ((invUcRaw : ℝ) / Q96R) ^ 2 := by ring
        exact (div_le_div_of_nonneg_right h2 Q96R_pos.le).trans (by rw [heq]; exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le) (hinvUcRawLe.trans hinvLe) 2)
      have hcb : (invUc3_96 : ℝ) / Q96R ≤ ((Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96 : Nat) : ℝ) / Q96R * ((invUcRaw : ℝ) / Q96R) := by
        have heq : ((Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96 : Nat) : ℝ) * (invUcRaw : ℝ) / Q96R / Q96R =
            ((Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96 : Nat) : ℝ) / Q96R * ((invUcRaw : ℝ) / Q96R) := by ring
        rw [← heq]; exact div_le_div_of_nonneg_right h1 Q96R_pos.le
      calc _ ≤ (5 / tcR ^ 2) ^ 2 * (5 / tcR ^ 2) := hcb.trans (mul_le_mul hsq (hinvUcRawLe.trans hinvLe) (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le) (by positivity))
        _ = (5 / tcR ^ 2) ^ 3 := by ring
    have hcorr2MagLe : (corr2Mag : ℝ) / Q96R ≤ 1 / Q48R := by
      have hd1 : (corr2Mag : ℝ) ≤ ((Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96 : Nat) : ℝ) / 360 := by
        dsimp only [corr2Mag]; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 360)]; exact_mod_cast Nat.div_mul_le_self _ 360
      have hs1 := (nat_shiftRight_bounds (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96).1
      rw [nat_mul_eq, Nat.cast_mul, hq96] at hs1
      have hsubLe : ((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R ≤ (tcR / 2) ^ 3 :=
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le t2Cube t2Term) Q96R_pos.le).trans ht2CubeLe
      have hA : (corr2Mag : ℝ) / Q96R ≤ (((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R * ((invUc3_96 : ℝ) / Q96R)) / 360 := by
        have heq : ((Nat.sub t2Cube t2Term : Nat) : ℝ) * (invUc3_96 : ℝ) / Q96R / 360 / Q96R =
            (((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R * ((invUc3_96 : ℝ) / Q96R)) / 360 := by ring
        rw [← heq]
        exact (div_le_div_of_nonneg_right hd1 Q96R_pos.le).trans
          (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hs1 (by norm_num)) Q96R_pos.le)
      have hprod : (corr2Mag : ℝ) / Q96R ≤ 125 / (2880 * tcR ^ 3) := by
        calc _ ≤ ((tcR / 2) ^ 3 * (5 / tcR ^ 2) ^ 3) / 360 :=
              hA.trans (div_le_div_of_nonneg_right (mul_le_mul hsubLe hinvUc3Le (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le) (by positivity)) (by norm_num))
          _ = 125 / (2880 * tcR ^ 3) := by field_simp [(by linarith : tcR ≠ 0)]; ring
      calc _ ≤ 125 / (2880 * (100000 : ℝ) ^ 3) := hprod.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hbig.le 3) (by norm_num)))
        _ ≤ 1 / Q48R := by rw [div_le_div_iff₀ (by positivity) Q48R_pos, one_mul]; linarith only [Q48R_le_3e14]
    have hexPos : 0 ≤ ((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2)) / (360 * ucR ^ 3) :=
      div_nonneg (by nlinarith only [htcGe100, sq_nonneg tcR]) (by positivity)
    have hexLe : ((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2)) / (360 * ucR ^ 3) ≤ 1 / Q48R := by
      have hden : 360 * (tcR ^ 2 / 4) ^ 3 ≤ 360 * ucR ^ 3 := by gcongr; dsimp only [ucR]; linarith
      calc _ ≤ (tcR / 2) ^ 3 / (360 * (tcR ^ 2 / 4) ^ 3) := div_le_div₀ (by positivity) (by linarith) (by positivity) hden
        _ = 8 / (360 * tcR ^ 3) := by field_simp [(by linarith : tcR ≠ 0)]; ring
        _ ≤ 8 / (360 * (100000 : ℝ) ^ 3) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hbig.le 3) (by norm_num))
        _ ≤ 1 / Q48R := by rw [div_le_div_iff₀ (by positivity) Q48R_pos, one_mul]; linarith only [Q48R_le_3e14]
    rw [abs_le]; constructor <;> linarith only [hcorr2MagLe, hexPos, hexLe, div_nonneg (Nat.cast_nonneg corr2Mag) Q96R_pos.le]
  · have hbig : tcR ≤ 100000 := le_of_not_gt hbig
    have hinvUc3Err : |(invUc3_96 : ℝ) / Q96R - 1 / ucR ^ 3| ≤ 10 / Q96R := by
      have hi1 : (invUcRaw : ℝ) / Q96R ≤ 1 := by
        have : 1 / ucR ≤ 1 / 2500 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hucGe
        have hq : (2 : ℝ) / Q96R ≤ 1 / 2 := div_Q96R_le_of_le (by norm_num) (by norm_num)
        linarith
      have hu1 : 1 / ucR ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      set sq96 := Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96
      have hsqErr : |(sq96 : ℝ) / Q96R - 1 / ucR ^ 2| ≤ 5 / Q96R := by
        have hs := abs_nat_shiftRight_sub_le (Nat.mul invUcRaw invUcRaw) 96; rw [hq96] at hs
        have hA : |(sq96 : ℝ) / Q96R - ((invUcRaw : ℝ) / Q96R) ^ 2| ≤ 1 / Q96R := by
          have heq : (sq96 : ℝ) / Q96R - ((invUcRaw : ℝ) / Q96R) ^ 2 = ((sq96 : ℝ) - ((Nat.mul invUcRaw invUcRaw : Nat) : ℝ) / Q96R) / Q96R := by
            rw [nat_mul_eq, Nat.cast_mul]; ring
          rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs Q96R_pos.le
        have hB : |((invUcRaw : ℝ) / Q96R) ^ 2 - 1 / ucR ^ 2| ≤ 4 / Q96R := by
          rw [show ((invUcRaw : ℝ) / Q96R) ^ 2 - 1 / ucR ^ 2 = ((invUcRaw : ℝ) / Q96R - 1 / ucR) * ((invUcRaw : ℝ) / Q96R + 1 / ucR) by
            field_simp [(by linarith only [hucGe] : ucR ≠ 0)]; ring, abs_mul]
          have hsum : |(invUcRaw : ℝ) / Q96R + 1 / ucR| ≤ 2 := by
            rw [abs_of_nonneg (add_nonneg (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le) (div_nonneg zero_le_one (by linarith only [hucGe])))]; linarith only [hi1, hu1]
          calc _ ≤ (2 / Q96R) * 2 := mul_le_mul hinvUcErr hsum (abs_nonneg _) (div_nonneg (by norm_num) Q96R_pos.le)
            _ = 4 / Q96R := by ring
        exact (abs_sub_le ((sq96 : ℝ) / Q96R) (((invUcRaw : ℝ) / Q96R) ^ 2) (1 / ucR ^ 2)).trans (by linarith only [hA, hB])
      have hsqLe : (sq96 : ℝ) / Q96R ≤ 1 := by
        have : 1 / ucR ^ 2 ≤ 1 / 2500 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith only [hucGe])
        have hq : (5 : ℝ) / Q96R ≤ 1 / 2 := div_Q96R_le_of_le (by norm_num) (by norm_num)
        linarith [(abs_le.mp hsqErr).2]
      have hs2 := abs_nat_shiftRight_sub_le (Nat.mul sq96 invUcRaw) 96; rw [hq96] at hs2
      have hA : |(invUc3_96 : ℝ) / Q96R - ((sq96 : ℝ) / Q96R) * ((invUcRaw : ℝ) / Q96R)| ≤ 1 / Q96R := by
        have heq : (invUc3_96 : ℝ) / Q96R - ((sq96 : ℝ) / Q96R) * ((invUcRaw : ℝ) / Q96R) =
            ((invUc3_96 : ℝ) - ((Nat.mul sq96 invUcRaw : Nat) : ℝ) / Q96R) / Q96R := by
          rw [nat_mul_eq, Nat.cast_mul]; ring
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs2 Q96R_pos.le
      have hB : |((sq96 : ℝ) / Q96R) * ((invUcRaw : ℝ) / Q96R) - 1 / ucR ^ 3| ≤ 7 / Q96R := by
        have hsp : ((sq96 : ℝ) / Q96R) * ((invUcRaw : ℝ) / Q96R) - 1 / ucR ^ 3 =
            ((sq96 : ℝ) / Q96R) * ((invUcRaw : ℝ) / Q96R - 1 / ucR) + ((sq96 : ℝ) / Q96R - 1 / ucR ^ 2) * (1 / ucR) := by
          field_simp [(by linarith only [hucGe] : ucR ≠ 0)]; ring
        rw [hsp]
        have h1 : |((sq96 : ℝ) / Q96R) * ((invUcRaw : ℝ) / Q96R - 1 / ucR)| ≤ 2 / Q96R := by
          rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le)]
          exact (mul_le_mul hsqLe hinvUcErr (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
        have h2 : |((sq96 : ℝ) / Q96R - 1 / ucR ^ 2) * (1 / ucR)| ≤ 5 / Q96R := by
          have hucPos : (0 : ℝ) ≤ 1 / ucR := div_nonneg zero_le_one (by linarith only [hucGe])
          rw [abs_mul, abs_of_nonneg hucPos]
          exact (mul_le_mul hsqErr hu1 hucPos (div_nonneg (by norm_num) Q96R_pos.le)).trans (by rw [mul_one])
        exact (abs_add_le _ _).trans (by linarith only [h1, h2])
      exact (abs_sub_le ((invUc3_96 : ℝ) / Q96R) (((sq96 : ℝ) / Q96R) * ((invUcRaw : ℝ) / Q96R)) (1 / ucR ^ 3)).trans (by linarith only [hA, hB])
    have ht2Le50k : tcR / 2 ≤ 50000 := by linarith
    have ht2DiffErr : |((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R - ((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2))| ≤ 60000 / Q96R := by
      have hs1 := abs_nat_shiftRight_sub_le (Nat.mul t2_96 t2_96) 96; rw [hq96] at hs1
      have hsqE : |((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R - (tcR / 2) ^ 2| ≤ 1 / Q96R := by
        have heq : ((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R - (tcR / 2) ^ 2 =
            (((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) - ((Nat.mul t2_96 t2_96 : Nat) : ℝ) / Q96R) / Q96R := by
          rw [← ht2Eq, nat_mul_eq, Nat.cast_mul]; ring
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs1 Q96R_pos.le
      have hs2 := abs_nat_shiftRight_sub_le (Nat.mul (Nat.shiftRight (Nat.mul t2_96 t2_96) 96) t2_96) 96; rw [hq96] at hs2
      have hcbE : |(t2Cube : ℝ) / Q96R - (tcR / 2) ^ 3| ≤ 50001 / Q96R := by
        have hA : |(t2Cube : ℝ) / Q96R - ((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R * (tcR / 2)| ≤ 1 / Q96R := by
          have heq : (t2Cube : ℝ) / Q96R - ((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R * (tcR / 2) =
              ((t2Cube : ℝ) - ((Nat.mul (Nat.shiftRight (Nat.mul t2_96 t2_96) 96) t2_96 : Nat) : ℝ) / Q96R) / Q96R := by
            rw [← ht2Eq]; simp only [nat_mul_eq, Nat.cast_mul]; ring
          rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs2 Q96R_pos.le
        have hB : |((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R * (tcR / 2) - (tcR / 2) ^ 3| ≤ 50000 / Q96R := by
          rw [show ((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R * (tcR / 2) - (tcR / 2) ^ 3 =
            (((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R - (tcR / 2) ^ 2) * (tcR / 2) by ring,
            abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ tcR / 2)]
          calc _ ≤ (1 / Q96R) * 50000 := mul_le_mul hsqE ht2Le50k (by linarith) (by positivity)
            _ = 50000 / Q96R := by ring
        exact (abs_sub_le ((t2Cube : ℝ) / Q96R) (((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R * (tcR / 2)) ((tcR / 2) ^ 3)).trans (by linarith only [hA, hB])
      have htmE : |(t2Term : ℝ) / Q96R - 3 * (1 / 16) * (tcR / 2)| ≤ 1 / Q96R := by
        have hs3 := abs_nat_shiftRight_sub_le (Nat.mul t2_96 3) 4
        have heq : (t2Term : ℝ) / Q96R - 3 * (1 / 16) * (tcR / 2) =
            ((t2Term : ℝ) - ((Nat.mul t2_96 3 : Nat) : ℝ) / ((2 ^ 4 : Nat) : ℝ)) / Q96R := by
          rw [← ht2Eq, nat_mul_eq, Nat.cast_mul]; norm_num; ring
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs3 Q96R_pos.le
      rw [nat_sub_eq, Nat.cast_sub hcorr2True.le, sub_div]
      have hsp : (t2Cube : ℝ) / Q96R - (t2Term : ℝ) / Q96R - ((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2)) =
          ((t2Cube : ℝ) / Q96R - (tcR / 2) ^ 3) - ((t2Term : ℝ) / Q96R - 3 * (1 / 16) * (tcR / 2)) := by ring
      rw [hsp]; exact (abs_sub _ _).trans (by linarith only [hcbE, htmE])
    have hdiv := abs_nat_div_sub_le (Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96) 360 (by decide)
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96; rw [hq96] at hsh
    have hA : |(corr2Mag : ℝ) / Q96R - (((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R * ((invUc3_96 : ℝ) / Q96R)) / 360| ≤ 2 / Q96R := by
      have h1 : |(corr2Mag : ℝ) / Q96R - ((Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96 : Nat) : ℝ) / (360 * Q96R)| ≤ 1 / Q96R := by
        have heq : (corr2Mag : ℝ) / Q96R - ((Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96 : Nat) : ℝ) / (360 * Q96R) =
            ((corr2Mag : ℝ) - ((Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96 : Nat) : ℝ) / ((360 : Nat) : ℝ)) / Q96R := by norm_num; ring
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hdiv Q96R_pos.le
      have h2 : |((Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96 : Nat) : ℝ) / (360 * Q96R) -
          (((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R * ((invUc3_96 : ℝ) / Q96R)) / 360| ≤ 1 / Q96R := by
        have heq : ((Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96 : Nat) : ℝ) / (360 * Q96R) -
            (((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R * ((invUc3_96 : ℝ) / Q96R)) / 360 =
            (((Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96 : Nat) : ℝ) -
              ((Nat.mul (Nat.sub t2Cube t2Term) invUc3_96 : Nat) : ℝ) / Q96R) / (360 * Q96R) := by
          rw [nat_mul_eq, Nat.cast_mul]; ring
        rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 360 * Q96R)]
        calc _ ≤ 1 / (360 * Q96R) := div_le_div_of_nonneg_right hsh (by positivity)
          _ ≤ 1 / Q96R := div_le_div_of_nonneg_left (by norm_num) Q96R_pos (by linarith [Q96R_pos])
      exact (abs_sub_le ((corr2Mag : ℝ) / Q96R) (((Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96 : Nat) : ℝ) / (360 * Q96R)) _).trans (by linarith only [h1, h2])
    have hB : |(((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R * ((invUc3_96 : ℝ) / Q96R)) / 360 -
        ((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2)) / (360 * ucR ^ 3)| ≤ (1 / 2) / Q48R := by
      have hsp : (((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R * ((invUc3_96 : ℝ) / Q96R)) / 360 -
          ((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2)) / (360 * ucR ^ 3) =
          ((((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R) * ((invUc3_96 : ℝ) / Q96R - 1 / ucR ^ 3) +
           (((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R - ((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2))) * (1 / ucR ^ 3)) / 360 := by
        field_simp [(by linarith only [hucGe] : ucR ≠ 0)]; ring
      rw [hsp, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 360)]
      have hsubB : ((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R ≤ 50000 ^ 3 :=
        ((div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le t2Cube t2Term) Q96R_pos.le).trans ht2CubeLe).trans
          (pow_le_pow_left₀ (by linarith) ht2Le50k 3)
      have hu3Le : 1 / ucR ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hucGe, sq_nonneg ucR]
      have h1 : |(((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R) * ((invUc3_96 : ℝ) / Q96R - 1 / ucR ^ 3)| ≤ 50000 ^ 3 * (10 / Q96R) := by
        rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le)]; exact mul_le_mul hsubB hinvUc3Err (abs_nonneg _) (by norm_num)
      have h2 : |(((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R - ((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2))) * (1 / ucR ^ 3)| ≤ 60000 / Q96R := by
        have huc3Pos : (0 : ℝ) ≤ 1 / ucR ^ 3 := div_nonneg zero_le_one (pow_nonneg (by linarith only [hucGe]) 3)
        rw [abs_mul, abs_of_nonneg huc3Pos]
        exact (mul_le_mul ht2DiffErr hu3Le huc3Pos (div_nonneg (by norm_num) Q96R_pos.le)).trans (by rw [mul_one])
      calc _ ≤ (50000 ^ 3 * (10 / Q96R) + 60000 / Q96R) / 360 := div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h1 h2)) (by norm_num)
        _ = ((50000 ^ 3 * 10 + 60000) / 360 : ℝ) / Q96R := by ring
        _ ≤ (1 / 2) / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    have hq : (2 : ℝ) / Q96R ≤ (1 / 2) / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    exact (abs_sub_le ((corr2Mag : ℝ) / Q96R) ((((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R * ((invUc3_96 : ℝ) / Q96R)) / 360) _).trans (by linarith only [hA, hB, hq])

private theorem if_none_eq_some_v53 {α : Type} {c : Bool} {e : Option α} {v : α}
    (h : (if c = true then none else e) = some v) : c = false ∧ e = some v := by
  cases hc : c with
  | true => rw [hc] at h; cases h
  | false => rw [hc] at h; exact ⟨rfl, h⟩

private theorem le_of_blt_false_v53 {a b : Nat} (h : Nat.blt a b = false) : b ≤ a := by
  by_contra hlt
  have : a < b := Nat.lt_of_not_le hlt
  exact Bool.false_ne_true (h.symm.trans (Nat.blt_eq.mpr this))

private theorem buildWindowThetaPlan_destruct_v53 {cert : OSWindowCert} {tp : WindowThetaPlan}
    (h : buildWindowThetaPlan cert = some tp) :
    let tcNum := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
    let tc96 := Nat.shiftLeft tcNum (Nat.sub 96 cert.tShift)
    let t2_96 := Nat.shiftRight tc96 1
    let uc96 := Nat.add (Nat.shiftLeft 1 92) (Nat.shiftRight (Nat.mul t2_96 t2_96) 96)
    let u0_96 := Nat.shiftLeft cert.anchor.u0.c.toNat 16
    let x0Neg := Nat.blt uc96 u0_96
    let du0 := if x0Neg then Nat.sub u0_96 uc96 else Nat.sub uc96 u0_96
    let x0_96 := Nat.div (Nat.shiftLeft du0 96) u0_96
    let logU0_96 := Nat.shiftLeft cert.anchor.logU0.c.toNat 16
    let res0 := log1pSigned96 x0Neg x0_96
    let logUc96 := if res0.1 then Nat.sub logU0_96 res0.2 else Nat.add logU0_96 res0.2
    let inv2tc96 := Nat.div (Nat.shiftLeft 1 (Nat.add 95 cert.tShift)) tcNum
    let atanC96 := arctan96Once inv2tc96
    let corr1C96 := Nat.div (Nat.div (Nat.shiftLeft t2_96 96) uc96) 12
    let uShift := Nat.log2 (Nat.shiftRight uc96 96)
    let invUcShift := Nat.add 96 uShift
    let invUc96 := Nat.div (Nat.shiftLeft 1 (Nat.add 192 uShift)) uc96
    let invUcRaw := Nat.div (Nat.shiftLeft 1 192) uc96
    let invUc3_96 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96) invUcRaw) 96
    let t2Cube := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul t2_96 t2_96) 96) t2_96) 96
    let t2Term := Nat.shiftRight (Nat.mul t2_96 3) 4
    let corr2Neg := Nat.blt t2Term t2Cube
    let corr2Mag := Nat.div (Nat.shiftRight (Nat.mul (if corr2Neg then Nat.sub t2Cube t2Term else Nat.sub t2Term t2Cube) invUc3_96) 96) 360
    let baseNegMag := Nat.add (Nat.shiftRight (Nat.sub halfPi96N atanC96) 2) corr1C96
    let tailMag96 := if corr2Neg then Nat.add baseNegMag corr2Mag else Nat.sub baseNegMag corr2Mag
    let t0Int := Nat.shiftRight cert.t0Num cert.tShift
    let tEndNum := Nat.add cert.t0Num (Nat.mul (Nat.sub cert.M 1) cert.hNum)
    let tEnd96 := Nat.shiftLeft tEndNum (Nat.sub 96 cert.tShift)
    let tEndInt := Nat.add (Nat.shiftRight tEndNum cert.tShift) 1
    let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
    let maxDelta96 := Nat.shiftLeft (Nat.mul maxDeltaIdx cert.hNum) (Nat.sub 96 cert.tShift)
    let maxDeltaInt := Nat.add (Nat.shiftRight (Nat.mul maxDeltaIdx cert.hNum) cert.tShift) 1
    let maxDu96 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.add tc96 tEnd96) 1) maxDelta96) 97
    let maxX96 := Nat.shiftRight (Nat.mul maxDu96 invUc96) invUcShift
    let t0Sq := Nat.mul t0Int t0Int
    let lipErr48 := Nat.add (Nat.div (Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48) t0Sq) 4
    let t4Err48 := Nat.add (Nat.div (Nat.shiftLeft 12 48) (Nat.mul t0Sq t0Sq)) 2
    let ancErr48 := Nat.add (Nat.shiftRight (Nat.mul cert.anchor.logU0.r tEndInt) 34) 16
    let logSumErr96 := Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32
    let logErr48 := Nat.add (Nat.shiftRight (Nat.mul logSumErr96 tEndInt) 50) 32
    let thetaErr48 := Nat.add (Nat.add (Nat.add lipErr48 t4Err48) ancErr48) logErr48
    (0 < cert.anchor.u0.c ∧ cert.anchor.u0.r = 0 ∧ 0 < cert.anchor.logU0.c ∧ uc96 ≠ 0 ∧ tcNum ≠ 0) ∧
    x0_96 ≤ 2 ^ 94 ∧
    (100 ≤ t0Int ∧ tEndInt ≤ 40000000000 ∧ maxX96 ≤ 2 ^ 94) ∧
    tp.tc96 = tc96 ∧ tp.uc96 = uc96 ∧ tp.invUc96 = invUc96 ∧ tp.invUcShift = invUcShift ∧
    tp.logUc96 = logUc96 ∧ tp.tailMag96 = tailMag96 ∧ tp.thetaErr48 = thetaErr48 := by
  intro tcNum tc96 t2_96 uc96 u0_96 x0Neg du0 x0_96 logU0_96 res0 logUc96 inv2tc96 atanC96 corr1C96
    uShift invUcShift invUc96 invUcRaw invUc3_96 t2Cube t2Term corr2Neg corr2Mag baseNegMag tailMag96
    t0Int tEndNum tEnd96 tEndInt maxDeltaIdx maxDelta96 maxDeltaInt maxDu96 maxX96
    t0Sq lipErr48 t4Err48 ancErr48 logSumErr96 logErr48 thetaErr48
  unfold buildWindowThetaPlan at h
  obtain ⟨h1, h⟩ := if_none_eq_some_v53 h
  obtain ⟨h2, h⟩ := if_none_eq_some_v53 h
  cases hres : log1pSigned96 x0Neg x0_96 with
  | mk lNeg lMag =>
    dsimp only [x0Neg, x0_96, du0, u0_96, uc96, t2_96, tc96, tcNum] at hres
    rw [hres] at h
    obtain ⟨h3, h⟩ := if_none_eq_some_v53 h
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Nat.beq_eq,
      decide_eq_false_iff_not, not_le] at h1 h3
    have hx0Le : x0_96 ≤ 2 ^ 94 :=
      (le_of_blt_false_v53 h2).trans_eq (by rw [nat_shiftLeft_mul, one_mul])
    have hmaxXLe : maxX96 ≤ 2 ^ 94 :=
      (le_of_blt_false_v53 h3.2).trans_eq (by rw [nat_shiftLeft_mul, one_mul])
    have hres1 : res0 = (lNeg, lMag) := hres
    have hEq := Option.some.inj h
    exact ⟨⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2,
      fun hz => Bool.false_ne_true (h1.1.2.symm.trans (Nat.beq_eq.mpr hz)),
      fun hz => Bool.false_ne_true (h1.2.symm.trans (Nat.beq_eq.mpr hz))⟩,
      hx0Le,
      ⟨le_of_blt_false_v53 h3.1.1, le_of_blt_false_v53 h3.1.2, hmaxXLe⟩,
      congrArg WindowThetaPlan.tc96 hEq.symm,
      congrArg WindowThetaPlan.uc96 hEq.symm,
      congrArg WindowThetaPlan.invUc96 hEq.symm,
      congrArg WindowThetaPlan.invUcShift hEq.symm,
      by have hL := congrArg WindowThetaPlan.logUc96 hEq.symm; dsimp only [logUc96]; rw [hres1]; exact hL,
      congrArg WindowThetaPlan.tailMag96 hEq.symm,
      congrArg WindowThetaPlan.thetaErr48 hEq.symm⟩

private theorem buildWindowThetaPlan_logUc_bound {cert : OSWindowCert} {tp : WindowThetaPlan}
    (hValid : cert.anchor.Valid) (hShift : cert.tShift ≤ 80)
    (hM1 : 1 ≤ cert.M) (hcIdx : cert.cIdx < cert.M)
    (htp : buildWindowThetaPlan cert = some tp) :
    let tcNum := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
    let tc96 := Nat.shiftLeft tcNum (Nat.sub 96 cert.tShift)
    let t2_96 := Nat.shiftRight tc96 1
    let uc96 := Nat.add (Nat.shiftLeft 1 92) (Nat.shiftRight (Nat.mul t2_96 t2_96) 96)
    let u0_96 := Nat.shiftLeft cert.anchor.u0.c.toNat 16
    let x0Neg := Nat.blt uc96 u0_96
    let du0 := if x0Neg then Nat.sub u0_96 uc96 else Nat.sub uc96 u0_96
    let x0_96 := Nat.div (Nat.shiftLeft du0 96) u0_96
    |(tp.logUc96 : ℝ) / Q96R - Real.log (1 / 16 + (tCenter cert) ^ 2 / 4)| ≤
      (cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ) + ((log1pSignedErr96 x0_96 : ℝ) + 6) / Q96R := by
  intro tcNum tc96 t2_96 uc96 u0_96 x0Neg du0 x0_96
  have hTP := buildWindowThetaPlan_spec hValid hShift hM1 hcIdx htp
  obtain ⟨u0Val, hu0Pos, hu0E, hlogU0E⟩ := hValid.hAnchor
  obtain ⟨⟨hu0cPos, hu0r0, hlogU0cPos, _, _⟩, hx0Le, _, htpTc, _, _, _, htpLog, _, _⟩ :=
    buildWindowThetaPlan_destruct_v53 htp
  have htcEq : (tc96 : ℝ) / Q96R = tCenter cert := by dsimp only [tc96, tcNum]; rw [← htpTc]; exact hTP.htcEq
  have htcEven : tc96 % 2 = 0 := by dsimp only [tc96, tcNum]; rw [← htpTc]; exact hTP.htcEven
  have htcGe100 : 100 ≤ tCenter cert := hTP.ht0Ge100.trans (gridPoint_mono cert (Nat.zero_le _))
  have ht2Eq : (t2_96 : ℝ) / Q96R = tCenter cert / 2 := by
    dsimp only [t2_96]; rw [nat_shiftRight_div, ← htcEq]
    have hev : (tc96 / 2 : Nat) * 2 = tc96 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero htcEven)
    have hR : ((tc96 / 2 : Nat) : ℝ) * 2 = (tc96 : ℝ) := by exact_mod_cast hev
    linarith [show ((tc96 / 2 : Nat) : ℝ) / Q96R = (((tc96 / 2 : Nat) : ℝ) * 2 / Q96R) / 2 by ring]
  set ucR : ℝ := 1 / 16 + (tCenter cert) ^ 2 / 4
  have hucGe : 2500 ≤ ucR := by dsimp only [ucR]; nlinarith only [htcGe100]
  have hucErr : |(uc96 : ℝ) / Q96R - ucR| ≤ 1 / Q96R := by
    have hb := abs_nat_shiftRight_sub_le (Nat.mul t2_96 t2_96) 96
    have hq : ((2 ^ 96 : Nat) : ℝ) = Q96R := rfl; rw [hq] at hb
    have h16 : ((Nat.shiftLeft 1 92 : Nat) : ℝ) / Q96R = 1 / 16 := by
      rw [nat_shiftLeft_mul, one_mul, Nat.cast_pow, Nat.cast_ofNat, Q96R_eq_pow96]; norm_num
    have hsq : ((Nat.mul t2_96 t2_96 : Nat) : ℝ) / Q96R / Q96R = (tCenter cert) ^ 2 / 4 := by
      rw [nat_mul_eq, Nat.cast_mul]
      have : (t2_96 : ℝ) / Q96R * ((t2_96 : ℝ) / Q96R) = (tCenter cert / 2) * (tCenter cert / 2) := by rw [ht2Eq]
      linarith [show (t2_96 : ℝ) * (t2_96 : ℝ) / Q96R / Q96R = (t2_96 : ℝ) / Q96R * ((t2_96 : ℝ) / Q96R) by ring,
        show (tCenter cert / 2) * (tCenter cert / 2) = (tCenter cert) ^ 2 / 4 by ring]
    have hcast : (uc96 : ℝ) / Q96R - ucR =
        (((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) - ((Nat.mul t2_96 t2_96 : Nat) : ℝ) / Q96R) / Q96R := by
      dsimp only [uc96, ucR]; rw [nat_add_eq, Nat.cast_add, add_div, h16, ← hsq]; ring
    rw [hcast, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hb Q96R_pos.le
  have hu0Eq : u0Val = (u0_96 : ℝ) / Q96R := by
    unfold F80.Encloses at hu0E; rw [hu0r0] at hu0E; simp only [Nat.cast_zero, zero_div] at hu0E
    rw [sub_eq_zero.mp (abs_nonpos_iff.mp hu0E)]; dsimp only [u0_96]
    have hnat : (cert.anchor.u0.c.toNat : ℝ) = (cert.anchor.u0.c : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hu0cPos.le
    rw [nat_shiftLeft_mul, Nat.cast_mul, hnat, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      Q96R_eq_pow96, show (96 : Nat) = 80 + 16 by rfl, pow_add, mul_div_mul_right _ _ (by positivity)]
  have hu0_96Pos : 0 < u0_96 := by
    dsimp only [u0_96]; rw [nat_shiftLeft_mul]
    exact Nat.mul_pos (by clear * - hu0cPos; omega) (by positivity)
  have hx0R : (x0_96 : ℝ) / Q96R ≤ 1 / 4 := by
    rw [div_le_div_iff₀ Q96R_pos (by norm_num : (0 : ℝ) < 4), one_mul]
    have h1 : (x0_96 : ℝ) ≤ (2 ^ 94 : ℝ) := by exact_mod_cast hx0Le
    linarith only [h1, four_mul_pow94_eq_Q96R]
  have hx0Diff : |((if x0Neg then -((x0_96 : ℝ) / Q96R) else (x0_96 : ℝ) / Q96R)) - (ucR - u0Val) / u0Val| ≤ 3 / Q96R := by
    have hdiv := abs_nat_div_sub_le (Nat.shiftLeft du0 96) u0_96 hu0_96Pos
    have h1 : |(x0_96 : ℝ) / Q96R - (du0 : ℝ) / (u0_96 : ℝ)| ≤ 1 / Q96R := by
      have heq : (x0_96 : ℝ) / Q96R - (du0 : ℝ) / (u0_96 : ℝ) =
          ((x0_96 : ℝ) - ((Nat.shiftLeft du0 96 : Nat) : ℝ) / (u0_96 : ℝ)) / Q96R := by
        rw [nat_shiftLeft_mul, Nat.cast_mul, show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl]
        field_simp [Q96R_pos.ne', (Nat.cast_pos.mpr hu0_96Pos).ne']
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hdiv Q96R_pos.le
    have hdu0R : (if x0Neg then -((du0 : ℝ) / (u0_96 : ℝ)) else (du0 : ℝ) / (u0_96 : ℝ)) =
        ((uc96 : ℝ) / Q96R - u0Val) / u0Val := by
      dsimp only [du0, x0Neg]; rw [hu0Eq]
      by_cases hlt : uc96 < u0_96
      · simp only [Nat.blt_eq.mpr hlt, ite_true]; rw [nat_sub_eq, Nat.cast_sub hlt.le]
        field_simp [Q96R_pos.ne', (Nat.cast_pos.mpr hu0_96Pos).ne']; ring
      · have hb : Nat.blt uc96 u0_96 = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
        simp only [hb, Bool.false_eq_true, ite_false]; rw [nat_sub_eq, Nat.cast_sub (Nat.le_of_not_lt hlt)]
        field_simp [Q96R_pos.ne', (Nat.cast_pos.mpr hu0_96Pos).ne']
    have hu0Ge1 : (1 : ℝ) ≤ u0Val := by
      have hq : (1 : ℝ) / Q96R ≤ 1 / 4 := div_Q96R_le_of_le (by norm_num) (by norm_num)
      have hucLo : (2499 : ℝ) ≤ (uc96 : ℝ) / Q96R := by linarith [(abs_le.mp hucErr).1]
      have h2 : (du0 : ℝ) / (u0_96 : ℝ) ≤ 1 / 2 := by linarith [(abs_le.mp h1).1]
      by_cases hlt : uc96 < u0_96
      · rw [hu0Eq]; have : (uc96 : ℝ) / Q96R ≤ (u0_96 : ℝ) / Q96R := div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) Q96R_pos.le
        linarith
      · have hb : x0Neg = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
        dsimp only [du0] at h2; rw [hb] at h2; simp only [Bool.false_eq_true, ite_false, nat_sub_eq] at h2
        rw [Nat.cast_sub (Nat.le_of_not_lt hlt), div_le_iff₀ (Nat.cast_pos.mpr hu0_96Pos)] at h2
        rw [hu0Eq]; have := div_le_div_of_nonneg_right (show (uc96 : ℝ) ≤ 3 / 2 * (u0_96 : ℝ) by linarith) Q96R_pos.le; linarith
    have h2 : |((uc96 : ℝ) / Q96R - u0Val) / u0Val - (ucR - u0Val) / u0Val| ≤ 1 / Q96R := by
      rw [← sub_div, show (uc96 : ℝ) / Q96R - u0Val - (ucR - u0Val) = (uc96 : ℝ) / Q96R - ucR by ring, abs_div, abs_of_pos hu0Pos]
      exact (div_le_self (abs_nonneg _) hu0Ge1).trans hucErr
    have h1s : |(if x0Neg then -((x0_96 : ℝ) / Q96R) else (x0_96 : ℝ) / Q96R) - ((uc96 : ℝ) / Q96R - u0Val) / u0Val| ≤ 1 / Q96R := by
      rw [← hdu0R]; cases hx0 : x0Neg
      · simp only [Bool.false_eq_true, ite_false]; exact h1
      · simp only [ite_true]; rw [show -((x0_96 : ℝ) / Q96R) - -((du0 : ℝ) / (u0_96 : ℝ)) = -((x0_96 : ℝ) / Q96R - (du0 : ℝ) / (u0_96 : ℝ)) by ring, abs_neg]; exact h1
    exact (abs_sub_le _ (((uc96 : ℝ) / Q96R - u0Val) / u0Val) _).trans (by linarith only [h1s, h2])
  set res0 := log1pSigned96 x0Neg x0_96
  have hlog0Spec := log1pSigned96_spec (xNeg := x0Neg) (x96 := x0_96) (xMax96 := x0_96) le_rfl hx0Le
  have hlog0Err : |signedQ96Val res0 - Real.log (ucR / u0Val)| ≤ ((log1pSignedErr96 x0_96 : ℝ) + 6) / Q96R := by
    have h1p : 1 + (ucR - u0Val) / u0Val = ucR / u0Val := by rw [one_add_div hu0Pos.ne']; ring
    have haGe : 1 / 2 ≤ 1 + (if x0Neg then -((x0_96 : ℝ) / Q96R) else (x0_96 : ℝ) / Q96R) := by
      cases hx0 : x0Neg
      · simp only [Bool.false_eq_true, ite_false]; linarith [div_nonneg (Nat.cast_nonneg x0_96) Q96R_pos.le]
      · simp only [ite_true]; linarith
    have hbGe : 1 / 2 ≤ 1 + (ucR - u0Val) / u0Val := by
      have hq : (3 : ℝ) / Q96R ≤ 1 / 4 := div_Q96R_le_of_le (by norm_num) (by norm_num)
      have haGe34 : 3 / 4 ≤ 1 + (if x0Neg then -((x0_96 : ℝ) / Q96R) else (x0_96 : ℝ) / Q96R) := by
        cases hx0 : x0Neg
        · simp only [Bool.false_eq_true, ite_false]; linarith only [div_nonneg (Nat.cast_nonneg x0_96) Q96R_pos.le]
        · simp only [ite_true]; linarith only [hx0R]
      linarith only [haGe34, hq, (abs_le.mp hx0Diff).2]
    have hlip := abs_log_sub_log_le_two_v53 haGe hbGe
    rw [show (1 + (if x0Neg then -((x0_96 : ℝ) / Q96R) else (x0_96 : ℝ) / Q96R)) - (1 + (ucR - u0Val) / u0Val) =
      (if x0Neg then -((x0_96 : ℝ) / Q96R) else (x0_96 : ℝ) / Q96R) - (ucR - u0Val) / u0Val by ring, h1p] at hlip
    conv_rhs => rw [add_div]
    exact (abs_sub_le (signedQ96Val res0) (Real.log (1 + if x0Neg then -((x0_96 : ℝ) / Q96R) else (x0_96 : ℝ) / Q96R))
      (Real.log (ucR / u0Val))).trans (add_le_add hlog0Spec
        ((hlip.trans (mul_le_mul_of_nonneg_left hx0Diff (by norm_num : (0 : ℝ) ≤ 2))).trans_eq (show (2 : ℝ) * (3 / Q96R) = 6 / Q96R by ring)))
  set logU0_96 := Nat.shiftLeft cert.anchor.logU0.c.toNat 16
  have hlogU0Eq : |Real.log u0Val - (logU0_96 : ℝ) / Q96R| ≤ (cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ) := by
    have hnat : (cert.anchor.logU0.c.toNat : ℝ) = (cert.anchor.logU0.c : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hlogU0cPos.le
    have heq : (logU0_96 : ℝ) / Q96R = (cert.anchor.logU0.c : ℝ) / ((2 ^ 80 : Nat) : ℝ) := by
      dsimp only [logU0_96]
      rw [nat_shiftLeft_mul, Nat.cast_mul, hnat, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        Q96R_eq_pow96, show (96 : Nat) = 80 + 16 by rfl, pow_add, mul_div_mul_right _ _ (by positivity)]
    rw [heq]; exact hlogU0E
  have hcastEq : (tp.logUc96 : ℝ) / Q96R = (logU0_96 : ℝ) / Q96R + signedQ96Val res0 := by
    have hge6 := hTP.hlogUcLo
    rw [htpLog] at hge6 ⊢
    cases hres1 : res0.1
    · simp only [Bool.false_eq_true, ite_false, signedQ96Val, hres1, nat_add_eq, Nat.cast_add, add_div]
    · simp only [ite_true, signedQ96Val, hres1] at hge6 ⊢
      have hpos : 0 < Nat.sub logU0_96 res0.2 := by
        by_contra hz
        have h0 : Nat.sub logU0_96 res0.2 = 0 := Nat.eq_zero_of_not_pos hz
        rw [h0, Nat.cast_zero, zero_div] at hge6; linarith
      have hleN : res0.2 ≤ logU0_96 := by rw [nat_sub_eq] at hpos; omega
      rw [nat_sub_eq, Nat.cast_sub hleN, sub_div]; ring
  rw [hcastEq, ← show Real.log u0Val + Real.log (ucR / u0Val) = Real.log ucR by rw [Real.log_div (by linarith) hu0Pos.ne']; ring]
  have hsp : (logU0_96 : ℝ) / Q96R + signedQ96Val res0 - (Real.log u0Val + Real.log (ucR / u0Val)) =
      -(Real.log u0Val - (logU0_96 : ℝ) / Q96R) + (signedQ96Val res0 - Real.log (ucR / u0Val)) := by ring
  rw [hsp]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add hlogU0Eq hlog0Err)

private theorem buildWindowThetaPlan_tail_and_delta {cert : OSWindowCert} {tp : WindowThetaPlan}
    (hValid : cert.anchor.Valid) (hShift : cert.tShift ≤ 80)
    (hM1 : 1 ≤ cert.M) (hcIdx : cert.cIdx < cert.M)
    (htp : buildWindowThetaPlan cert = some tp) :
    let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
    let maxDeltaInt := Nat.add (Nat.shiftRight (Nat.mul maxDeltaIdx cert.hNum) cert.tShift) 1
    |(tp.tailMag96 : ℝ) / Q96R - constTailV53 (tCenter cert)| ≤ 2 / Q48R ∧
    (maxDeltaInt : ℝ) ≤ gridPoint cert 0 := by
  intro maxDeltaIdx maxDeltaInt
  have hTP := buildWindowThetaPlan_spec hValid hShift hM1 hcIdx htp
  obtain ⟨⟨_, _, _, hucNe0, htcNumNe0⟩, _, ⟨_, htEndIntLe, hmaxXLe⟩, htpTc, _, _, _, _, htpTail, _⟩ :=
    buildWindowThetaPlan_destruct_v53 htp
  set tcNum := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
  set tc96 := Nat.shiftLeft tcNum (Nat.sub 96 cert.tShift)
  set t2_96 := Nat.shiftRight tc96 1
  set uc96 := Nat.add (Nat.shiftLeft 1 92) (Nat.shiftRight (Nat.mul t2_96 t2_96) 96)
  set inv2tc96 := Nat.div (Nat.shiftLeft 1 (Nat.add 95 cert.tShift)) tcNum
  set atanC96 := arctan96Once inv2tc96
  set corr1C96 := Nat.div (Nat.div (Nat.shiftLeft t2_96 96) uc96) 12
  set invUcRaw := Nat.div (Nat.shiftLeft 1 192) uc96
  set invUc3_96 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96) invUcRaw) 96
  set t2Cube := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul t2_96 t2_96) 96) t2_96) 96
  set t2Term := Nat.shiftRight (Nat.mul t2_96 3) 4
  have hucPosN : 0 < uc96 := Nat.pos_of_ne_zero hucNe0
  have htcNumPos : 0 < tcNum := Nat.pos_of_ne_zero htcNumNe0
  have htcEq : (tc96 : ℝ) / Q96R = tCenter cert := by rw [← htpTc]; exact hTP.htcEq
  have htcEven : tc96 % 2 = 0 := by rw [← htpTc]; exact hTP.htcEven
  have htcGe100 : 100 ≤ tCenter cert := hTP.ht0Ge100.trans (gridPoint_mono cert (Nat.zero_le _))
  have htcLe4e10 : tCenter cert ≤ 40000000000 :=
    (gridPoint_mono cert (Nat.le_sub_one_of_lt hcIdx)).trans hTP.htEndLe
  have ht2Eq : (t2_96 : ℝ) / Q96R = tCenter cert / 2 := by
    dsimp only [t2_96]; rw [nat_shiftRight_div, ← htcEq]
    have hR : ((tc96 / 2 : Nat) : ℝ) * 2 = (tc96 : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero htcEven)
    linarith [show ((tc96 / 2 : Nat) : ℝ) / Q96R = (((tc96 / 2 : Nat) : ℝ) * 2 / Q96R) / 2 by ring]
  set ucR : ℝ := 1 / 16 + (tCenter cert) ^ 2 / 4
  have hucGe : 2500 ≤ ucR := by dsimp only [ucR]; nlinarith only [htcGe100]
  have hucErr : |(uc96 : ℝ) / Q96R - ucR| ≤ 1 / Q96R := by
    have hb := abs_nat_shiftRight_sub_le (Nat.mul t2_96 t2_96) 96
    rw [show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl] at hb
    have h16 : ((Nat.shiftLeft 1 92 : Nat) : ℝ) / Q96R = 1 / 16 := by
      rw [nat_shiftLeft_mul, one_mul, Nat.cast_pow, Nat.cast_ofNat, Q96R_eq_pow96]; norm_num
    have hsq : ((Nat.mul t2_96 t2_96 : Nat) : ℝ) / Q96R / Q96R = (tCenter cert) ^ 2 / 4 := by
      rw [nat_mul_eq, Nat.cast_mul]; have : (t2_96 : ℝ) / Q96R = tCenter cert / 2 := ht2Eq
      have h1 : (t2_96 : ℝ) * (t2_96 : ℝ) / Q96R / Q96R = ((t2_96 : ℝ) / Q96R) * ((t2_96 : ℝ) / Q96R) := by ring
      rw [h1, this]; ring
    have hcast : (uc96 : ℝ) / Q96R - ucR =
        (((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) - ((Nat.mul t2_96 t2_96 : Nat) : ℝ) / Q96R) / Q96R := by
      dsimp only [uc96, ucR]; rw [nat_add_eq, Nat.cast_add, add_div, h16, ← hsq]; ring
    rw [hcast, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hb Q96R_pos.le
  have huc96Ge : 2499 * 2 ^ 96 ≤ uc96 := by
    have hq : (1 : ℝ) / Q96R ≤ 1 := div_Q96R_le_of_le (by norm_num) (by norm_num)
    have h2 : (2499 : ℝ) * Q96R ≤ (uc96 : ℝ) := (le_div_iff₀ Q96R_pos).mp (by linarith [(abs_le.mp hucErr).1])
    unfold Q96R at h2; exact_mod_cast h2
  -- Part 1: `|(tp.tailMag96 : ℝ) / Q96R - constTailV53 (tCenter cert)| ≤ 2 / Q48R`
  have htailErr : |(tp.tailMag96 : ℝ) / Q96R - constTailV53 (tCenter cert)| ≤ 2 / Q48R := by
    have hinv2tcErr : |(inv2tc96 : ℝ) / Q96R - 1 / (2 * tCenter cert)| ≤ 1 / Q96R := by
      have hdiv := abs_nat_div_sub_le (Nat.shiftLeft 1 (Nat.add 95 cert.tShift)) tcNum htcNumPos
      have hpow : ((Nat.shiftLeft 1 (Nat.add 95 cert.tShift) : Nat) : ℝ) / (tcNum : ℝ) / Q96R = 1 / (2 * tCenter cert) := by
        rw [← htcEq]; dsimp only [tc96]; rw [nat_shiftLeft_mul, nat_shiftLeft_mul, one_mul, nat_add_eq, nat_sub_eq,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
        have h95 : (2 : ℝ) ^ (95 + cert.tShift) * (2 : ℝ) ^ (96 - cert.tShift) * 2 = Q96R * Q96R := by
          rw [← pow_add, ← pow_succ, show (95 + cert.tShift) + (96 - cert.tShift) + 1 = 192 by clear * - hShift; omega,
            Q96R_eq_pow96, ← pow_add]
        field_simp [(Nat.cast_pos.mpr htcNumPos).ne', Q96R_pos.ne', (by positivity : (2 : ℝ) ^ (96 - cert.tShift) ≠ 0)]
        linarith
      have heq : (inv2tc96 : ℝ) / Q96R - 1 / (2 * tCenter cert) =
          ((inv2tc96 : ℝ) - ((Nat.shiftLeft 1 (Nat.add 95 cert.tShift) : Nat) : ℝ) / (tcNum : ℝ)) / Q96R := by
        rw [← hpow]; ring
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hdiv Q96R_pos.le
    have hinv2tcLe : inv2tc96 ≤ 2 ^ 89 := by
      have h1 : (inv2tc96 : ℝ) / Q96R ≤ 1 / 200 + 1 / Q96R := by
        have : 1 / (2 * tCenter cert) ≤ 1 / 200 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        linarith [(abs_le.mp hinv2tcErr).2]
      have h2 : (inv2tc96 : ℝ) ≤ ((2 ^ 89 : Nat) : ℝ) := by
        have h3 := (div_le_iff₀ Q96R_pos).mp h1
        have hq : (1 / 200 + 1 / Q96R) * Q96R ≤ ((2 ^ 89 : Nat) : ℝ) := by unfold Q96R; norm_num
        exact h3.trans hq
      exact_mod_cast h2
    have hatanErr : |(atanC96 : ℝ) / Q96R - Real.arctan (1 / (2 * tCenter cert))| ≤ 129 / Q96R :=
      (abs_sub_le _ (Real.arctan ((inv2tc96 : ℝ) / Q96R)) _).trans (by
        linarith only [arctan96Once_spec hinv2tcLe, (arctan_sub_le_v53 ((inv2tc96 : ℝ) / Q96R) (1 / (2 * tCenter cert))).trans hinv2tcErr])
    have hatanLeHalfPi : atanC96 ≤ halfPi96N := by
      have h1 : Real.arctan (1 / (2 * tCenter cert)) ≤ 1 / 200 := by
        have hlip := arctan_sub_le_v53 (1 / (2 * tCenter cert)) 0
        rw [Real.arctan_zero, sub_zero, sub_zero, abs_of_nonneg (Real.arctan_nonneg.mpr (by positivity)),
          abs_of_nonneg (by positivity)] at hlip
        exact hlip.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
      have h2 : (atanC96 : ℝ) / Q96R ≤ 1 := by
        have hq : (129 : ℝ) / Q96R ≤ 1 / 2 := div_Q96R_le_of_le (by norm_num) (by norm_num)
        linarith [(abs_le.mp hatanErr).2]
      have hpi : Q96R ≤ (halfPi96N : ℝ) := by unfold halfPi96N Q96R; norm_num
      have hle : (atanC96 : ℝ) ≤ (halfPi96N : ℝ) := by linarith only [(div_le_iff₀ Q96R_pos).mp h2, hpi]
      exact Nat.cast_le.mp hle
    have hbase1Err : |((Nat.shiftRight (Nat.sub halfPi96N atanC96) 2 : Nat) : ℝ) / Q96R -
        1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * tCenter cert)))| ≤ 40 / Q96R := by
      have hsh := abs_nat_shiftRight_sub_le (Nat.sub halfPi96N atanC96) 2
      have h1 : |((Nat.shiftRight (Nat.sub halfPi96N atanC96) 2 : Nat) : ℝ) / Q96R -
          ((halfPi96N : ℝ) / Q96R - (atanC96 : ℝ) / Q96R) / 4| ≤ 1 / Q96R := by
        have heq : ((Nat.shiftRight (Nat.sub halfPi96N atanC96) 2 : Nat) : ℝ) / Q96R -
            ((halfPi96N : ℝ) / Q96R - (atanC96 : ℝ) / Q96R) / 4 =
            (((Nat.shiftRight (Nat.sub halfPi96N atanC96) 2 : Nat) : ℝ) - ((Nat.sub halfPi96N atanC96 : Nat) : ℝ) / ((2 ^ 2 : Nat) : ℝ)) / Q96R := by
          rw [nat_sub_eq, Nat.cast_sub hatanLeHalfPi]; norm_num; ring
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hsh Q96R_pos.le
      have h2 : |((halfPi96N : ℝ) / Q96R - (atanC96 : ℝ) / Q96R) / 4 -
          1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * tCenter cert)))| ≤ 35 / Q96R := by
        rw [show ((halfPi96N : ℝ) / Q96R - (atanC96 : ℝ) / Q96R) / 4 - 1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * tCenter cert))) =
          1 / 4 * (((halfPi96N : ℝ) / Q96R - Real.pi / 2) - ((atanC96 : ℝ) / Q96R - Real.arctan (1 / (2 * tCenter cert)))) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        linarith [(abs_sub _ _).trans (add_le_add verifiedQ96Consts.halfPi hatanErr)]
      exact (abs_sub_le _ (((halfPi96N : ℝ) / Q96R - (atanC96 : ℝ) / Q96R) / 4) _).trans (by linarith only [h1, h2])
    have hcorr1Err : |(corr1C96 : ℝ) / Q96R - (tCenter cert / 2) / (12 * ucR)| ≤ 4 / Q96R := by
      have hdiv1 := abs_nat_div_sub_le (Nat.div (Nat.shiftLeft t2_96 96) uc96) 12 (by decide)
      have hdiv2 := abs_nat_div_sub_le (Nat.shiftLeft t2_96 96) uc96 hucPosN
      have hA : |(corr1C96 : ℝ) / Q96R - ((Nat.div (Nat.shiftLeft t2_96 96) uc96 : Nat) : ℝ) / (12 * Q96R)| ≤ 1 / Q96R := by
        have heq : (corr1C96 : ℝ) / Q96R - ((Nat.div (Nat.shiftLeft t2_96 96) uc96 : Nat) : ℝ) / (12 * Q96R) =
            ((corr1C96 : ℝ) - ((Nat.div (Nat.shiftLeft t2_96 96) uc96 : Nat) : ℝ) / ((12 : Nat) : ℝ)) / Q96R := by norm_num; ring
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hdiv1 Q96R_pos.le
      have hB : |((Nat.div (Nat.shiftLeft t2_96 96) uc96 : Nat) : ℝ) / (12 * Q96R) -
          ((t2_96 : ℝ) / Q96R) / (12 * ((uc96 : ℝ) / Q96R))| ≤ 1 / Q96R := by
        have heq : ((Nat.div (Nat.shiftLeft t2_96 96) uc96 : Nat) : ℝ) / (12 * Q96R) -
            ((t2_96 : ℝ) / Q96R) / (12 * ((uc96 : ℝ) / Q96R)) =
            (((Nat.div (Nat.shiftLeft t2_96 96) uc96 : Nat) : ℝ) - ((Nat.shiftLeft t2_96 96 : Nat) : ℝ) / (uc96 : ℝ)) / (12 * Q96R) := by
          rw [nat_shiftLeft_mul, Nat.cast_mul, show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl]
          field_simp [Q96R_pos.ne', (Nat.cast_pos.mpr hucPosN).ne']
        rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 12 * Q96R)]
        calc _ ≤ 1 / (12 * Q96R) := div_le_div_of_nonneg_right hdiv2 (by positivity)
          _ ≤ 1 / Q96R := div_le_div_of_nonneg_left (by norm_num) Q96R_pos (by linarith [Q96R_pos])
      have h2 : |((t2_96 : ℝ) / Q96R) / (12 * ((uc96 : ℝ) / Q96R)) - (tCenter cert / 2) / (12 * ucR)| ≤ 1 / Q96R := by
        rw [ht2Eq]
        have huc96RPos : (0 : ℝ) < (uc96 : ℝ) / Q96R := div_pos (Nat.cast_pos.mpr hucPosN) Q96R_pos
        have hdenPos : (0 : ℝ) < 12 * ((uc96 : ℝ) / Q96R) * ucR := by positivity
        have heq : (tCenter cert / 2) / (12 * ((uc96 : ℝ) / Q96R)) - (tCenter cert / 2) / (12 * ucR) =
            -(tCenter cert / 2) * ((uc96 : ℝ) / Q96R - ucR) / (12 * ((uc96 : ℝ) / Q96R) * ucR) := by
          field_simp [huc96RPos.ne', (by linarith : ucR ≠ 0)]; ring
        rw [heq, abs_div, abs_mul, abs_neg, abs_of_nonneg (by linarith), abs_of_pos hdenPos]
        have huc96Ge2 : (2499 : ℝ) ≤ (uc96 : ℝ) / Q96R := by
          have : (2499 * 2 ^ 96 : ℝ) ≤ (uc96 : ℝ) := by exact_mod_cast huc96Ge
          rw [le_div_iff₀ Q96R_pos]; unfold Q96R; push_cast at this ⊢; linarith
        have htcLeUc : tCenter cert / 2 ≤ 12 * ((uc96 : ℝ) / Q96R) * ucR := by
          have h1 : tCenter cert / 2 ≤ ucR := by dsimp only [ucR]; nlinarith only [htcGe100]
          nlinarith only [h1, huc96Ge2, hucGe]
        calc _ ≤ (12 * ((uc96 : ℝ) / Q96R) * ucR) * (1 / Q96R) / (12 * ((uc96 : ℝ) / Q96R) * ucR) :=
              div_le_div_of_nonneg_right (mul_le_mul htcLeUc hucErr (abs_nonneg _) hdenPos.le) hdenPos.le
          _ = 1 / Q96R := mul_div_cancel_left₀ (1 / Q96R) hdenPos.ne'
      have h1 : |(corr1C96 : ℝ) / Q96R - ((t2_96 : ℝ) / Q96R) / (12 * ((uc96 : ℝ) / Q96R))| ≤ 2 / Q96R :=
        (abs_sub_le ((corr1C96 : ℝ) / Q96R) (((Nat.div (Nat.shiftLeft t2_96 96) uc96 : Nat) : ℝ) / (12 * Q96R))
          (((t2_96 : ℝ) / Q96R) / (12 * ((uc96 : ℝ) / Q96R)))).trans (by linarith only [hA, hB])
      exact (abs_sub_le ((corr1C96 : ℝ) / Q96R) (((t2_96 : ℝ) / Q96R) / (12 * ((uc96 : ℝ) / Q96R)))
        ((tCenter cert / 2) / (12 * ucR))).trans (by linarith only [h1, h2, Q96R_pos])
    have ht2Ge50 : 50 * 2 ^ 96 ≤ t2_96 := by
      have : (50 : ℝ) * Q96R ≤ (t2_96 : ℝ) := (le_div_iff₀ Q96R_pos).mp (by rw [ht2Eq]; linarith)
      unfold Q96R at this; exact_mod_cast this
    have hcorr2True : t2Term < t2Cube := by
      have h1 : t2Term ≤ t2_96 := by
        dsimp only [t2Term]; rw [nat_shiftRight_div, nat_mul_eq]
        exact Nat.div_le_of_le_mul (by rw [mul_comm (2 ^ 4)]; exact Nat.mul_le_mul_left _ (by decide : 3 ≤ 2 ^ 4))
      have hsq : 50 * t2_96 ≤ Nat.shiftRight (Nat.mul t2_96 t2_96) 96 := by
        rw [nat_shiftRight_div, nat_mul_eq]
        exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr
          ((show (50 * t2_96) * 2 ^ 96 = (50 * 2 ^ 96) * t2_96 by ring) ▸ Nat.mul_le_mul_right _ ht2Ge50)
      have hcb : 2500 * t2_96 ≤ t2Cube := by
        dsimp only [t2Cube]; rw [nat_shiftRight_div, nat_mul_eq]
        exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr <|
          calc (2500 * t2_96) * 2 ^ 96 = 50 * (50 * 2 ^ 96) * t2_96 := by ring
            _ ≤ 50 * t2_96 * t2_96 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 50 ht2Ge50)
            _ ≤ Nat.shiftRight (Nat.mul t2_96 t2_96) 96 * t2_96 := Nat.mul_le_mul_right _ hsq
      have ht2Pos : 0 < t2_96 := lt_of_lt_of_le (by positivity) ht2Ge50
      have hlt2500 : t2_96 < 2500 * t2_96 :=
        calc t2_96 = 1 * t2_96 := (Nat.one_mul t2_96).symm
          _ < 2500 * t2_96 := Nat.mul_lt_mul_of_pos_right (by decide : 1 < 2500) ht2Pos
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hlt2500 hcb)
    set corr2Mag := Nat.div (Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96) 360
    have hcorr2Err := buildWindowThetaPlan_corr2_err_v53 htcGe100 htcLe4e10 ht2Eq hucPosN hucErr huc96Ge hcorr2True
    have htpTailEq : tp.tailMag96 = Nat.add (Nat.add (Nat.shiftRight (Nat.sub halfPi96N atanC96) 2) corr1C96) corr2Mag := by
      rw [htpTail]; simp only [Nat.blt_eq.mpr hcorr2True, ite_true]; rfl
    rw [htpTailEq]; simp only [nat_add_eq, Nat.cast_add, add_div]
    have hsp : ((Nat.shiftRight (Nat.sub halfPi96N atanC96) 2 : Nat) : ℝ) / Q96R + (corr1C96 : ℝ) / Q96R + (corr2Mag : ℝ) / Q96R -
        constTailV53 (tCenter cert) =
        (((Nat.shiftRight (Nat.sub halfPi96N atanC96) 2 : Nat) : ℝ) / Q96R - 1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * tCenter cert)))) +
        ((corr1C96 : ℝ) / Q96R - (tCenter cert / 2) / (12 * ucR)) +
        ((corr2Mag : ℝ) / Q96R - ((tCenter cert / 2) ^ 3 - 3 * (1 / 16) * (tCenter cert / 2)) / (360 * ucR ^ 3)) := by
      unfold constTailV53; dsimp only [ucR]; ring
    rw [hsp]
    have hq : (40 : ℝ) / Q96R + 4 / Q96R ≤ 1 / Q48R := by rw [← add_div]; exact div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith only [hbase1Err, hcorr1Err, hcorr2Err, hq])
  -- Part 2: `(maxDeltaInt : ℝ) ≤ gridPoint cert 0` (from `maxX96 ≤ 2^94`)
  have hDeltaLe : (maxDeltaInt : ℝ) ≤ gridPoint cert 0 := by
    set tEndNum := Nat.add cert.t0Num (Nat.mul (Nat.sub cert.M 1) cert.hNum)
    set tEnd96 := Nat.shiftLeft tEndNum (Nat.sub 96 cert.tShift)
    set maxDelta96 := Nat.shiftLeft (Nat.mul maxDeltaIdx cert.hNum) (Nat.sub 96 cert.tShift)
    set maxDu96 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.add tc96 tEnd96) 1) maxDelta96) 97
    set uShift := Nat.log2 (Nat.shiftRight uc96 96)
    set invUcShift := Nat.add 96 uShift
    set invUc96 := Nat.div (Nat.shiftLeft 1 (Nat.add 192 uShift)) uc96
    have hucDivPos : 0 < Nat.shiftRight uc96 96 := by
      rw [nat_shiftRight_div]; exact Nat.div_pos ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2499)).trans huc96Ge) (by positivity)
    have hucLt : uc96 < 2 ^ (97 + uShift) := by
      have hlog : Nat.shiftRight uc96 96 < 2 ^ (uShift + 1) := (Nat.log2_lt hucDivPos.ne').mp (Nat.lt_succ_self uShift)
      rw [nat_shiftRight_div] at hlog
      have hmul : uc96 < 2 ^ (uShift + 1) * 2 ^ 96 := Nat.lt_mul_of_div_lt hlog (by positivity)
      rwa [← pow_add, show uShift + 1 + 96 = 97 + uShift by omega] at hmul
    have hinvGe : 2 ^ 95 ≤ invUc96 := by
      dsimp only [invUc96]; rw [nat_shiftLeft_mul, one_mul, nat_add_eq]
      exact (Nat.le_div_iff_mul_le hucPosN).mpr <|
        calc 2 ^ 95 * uc96 ≤ 2 ^ 95 * 2 ^ (97 + uShift) := Nat.mul_le_mul_left _ hucLt.le
          _ = 2 ^ (192 + uShift) := by rw [← pow_add]; congr 1; omega
    have hinvUp : 100 * 2 ^ (192 + uShift) ≤ 101 * invUc96 * uc96 := by
      have h1 : 2 ^ (192 + uShift) ≤ (invUc96 + 1) * uc96 := by
        have hlt := Nat.lt_mul_div_succ (2 ^ (192 + uShift)) hucPosN
        rw [mul_comm uc96] at hlt
        have hinvEq : invUc96 = 2 ^ (192 + uShift) / uc96 := by
          dsimp only [invUc96]; rw [nat_shiftLeft_mul, one_mul, nat_add_eq]; rfl
        rw [hinvEq]; exact hlt.le
      have h2 : 100 * (invUc96 + 1) ≤ 101 * invUc96 := by
        have : 100 ≤ invUc96 := (by decide : 100 ≤ 2 ^ 95).trans hinvGe
        omega
      calc 100 * 2 ^ (192 + uShift) ≤ 100 * ((invUc96 + 1) * uc96) := Nat.mul_le_mul_left _ h1
        _ = (100 * (invUc96 + 1)) * uc96 := by ring
        _ ≤ (101 * invUc96) * uc96 := Nat.mul_le_mul_right _ h2
    have hmaxDuInv : maxDu96 * invUc96 ≤ (2 ^ 94 + 1) * 2 ^ (96 + uShift) := by
      have hlt := Nat.lt_mul_div_succ (maxDu96 * invUc96) (by positivity : 0 < 2 ^ invUcShift)
      have hdiv : (maxDu96 * invUc96) / 2 ^ invUcShift ≤ 2 ^ 94 := by
        have h1 := hmaxXLe
        rw [nat_shiftRight_div, nat_mul_eq] at h1
        exact h1
      have hle : (maxDu96 * invUc96) / 2 ^ invUcShift + 1 ≤ 2 ^ 94 + 1 := Nat.add_le_add_right hdiv 1
      calc maxDu96 * invUc96 ≤ 2 ^ invUcShift * ((maxDu96 * invUc96) / 2 ^ invUcShift + 1) := hlt.le
        _ ≤ 2 ^ invUcShift * (2 ^ 94 + 1) := Nat.mul_le_mul_left _ hle
        _ = (2 ^ 94 + 1) * 2 ^ (96 + uShift) := by dsimp only [invUcShift]; rw [nat_add_eq, mul_comm]
    have hmaxDuNat : 100 * maxDu96 * 2 ^ 96 ≤ 101 * (2 ^ 94 + 1) * uc96 := by
      have h1 : 100 * maxDu96 * 2 ^ 96 * 2 ^ (96 + uShift) ≤ 101 * (2 ^ 94 + 1) * uc96 * 2 ^ (96 + uShift) :=
        calc 100 * maxDu96 * 2 ^ 96 * 2 ^ (96 + uShift)
            = maxDu96 * (100 * 2 ^ (192 + uShift)) := by
                rw [show 192 + uShift = 96 + (96 + uShift) by omega, pow_add]; ring
          _ ≤ maxDu96 * (101 * invUc96 * uc96) := Nat.mul_le_mul_left _ hinvUp
          _ = 101 * (maxDu96 * invUc96) * uc96 := by ring
          _ ≤ 101 * ((2 ^ 94 + 1) * 2 ^ (96 + uShift)) * uc96 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmaxDuInv)
          _ = 101 * (2 ^ 94 + 1) * uc96 * 2 ^ (96 + uShift) := by ring
      exact Nat.le_of_mul_le_mul_right h1 (by positivity)
    have hmaxDuLeR : (maxDu96 : ℝ) / Q96R ≤ (tCenter cert) ^ 2 / 10 := by
      have hR : 100 * (maxDu96 : ℝ) * Q96R ≤ 101 * ((2 : ℝ) ^ 94 + 1) * (uc96 : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hmaxDuNat
        rw [Q96R_eq_pow96]
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using h
      have hucUp : (uc96 : ℝ) / Q96R ≤ (tCenter cert) ^ 2 / 3 := by
        have hq : (1 : ℝ) / Q96R ≤ 1 := div_Q96R_le_of_le (by norm_num) (by norm_num)
        have h1 : (uc96 : ℝ) / Q96R ≤ ucR + 1 := by linarith [(abs_le.mp hucErr).2]
        dsimp only [ucR] at h1; nlinarith only [htcGe100, h1]
      have hfac : 101 * ((2 : ℝ) ^ 94 + 1) / (100 * Q96R) ≤ 3 / 10 := by
        rw [Q96R_eq_pow96]; norm_num
      have hdiv : (maxDu96 : ℝ) / Q96R ≤ (101 * ((2 : ℝ) ^ 94 + 1) / (100 * Q96R)) * ((uc96 : ℝ) / Q96R) := by
        have hq2 : (0 : ℝ) < 100 * Q96R * Q96R := mul_pos (mul_pos (by norm_num) Q96R_pos) Q96R_pos
        have h1 := div_le_div_of_nonneg_right hR hq2.le
        have hL : 100 * (maxDu96 : ℝ) * Q96R / (100 * Q96R * Q96R) = (maxDu96 : ℝ) / Q96R := by field_simp [Q96R_pos.ne']
        have hR' : 101 * ((2 : ℝ) ^ 94 + 1) * (uc96 : ℝ) / (100 * Q96R * Q96R) =
            (101 * ((2 : ℝ) ^ 94 + 1) / (100 * Q96R)) * ((uc96 : ℝ) / Q96R) := by ring
        rwa [hL, hR'] at h1
      calc _ ≤ (3 / 10) * ((tCenter cert) ^ 2 / 3) := hdiv.trans (mul_le_mul hfac hucUp (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le) (by norm_num))
        _ = (tCenter cert) ^ 2 / 10 := by ring
    have hmaxDeltaEq : (maxDelta96 : ℝ) / Q96R = ((maxDeltaIdx * cert.hNum : Nat) : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ) := by
      simpa [maxDelta96, nat_mul_eq] using gridPoint_exact_shift (maxDeltaIdx * cert.hNum) cert.tShift hShift
    have hmaxDuGeR : tCenter cert * ((maxDelta96 : ℝ) / Q96R) / 2 - 1 / Q96R ≤ (maxDu96 : ℝ) / Q96R := by
      have htcLeEnd96 : tc96 ≤ tEnd96 := by
        dsimp only [tc96, tEnd96, tcNum, tEndNum]; rw [nat_shiftLeft_mul, nat_shiftLeft_mul]
        exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hcIdx)) _)
      have havgGe : tc96 ≤ Nat.shiftRight (Nat.add tc96 tEnd96) 1 := by
        rw [nat_shiftRight_div, nat_add_eq]; omega
      have hsh := (nat_shiftRight_bounds (Nat.mul (Nat.shiftRight (Nat.add tc96 tEnd96) 1) maxDelta96) 97).2
      rw [show ((2 ^ 97 : Nat) : ℝ) = 2 * Q96R by rw [Q96R_eq_pow96, Nat.cast_pow, Nat.cast_ofNat]; ring,
        show ((Nat.mul (Nat.shiftRight (Nat.add tc96 tEnd96) 1) maxDelta96 : Nat) : ℝ) =
          ((Nat.shiftRight (Nat.add tc96 tEnd96) 1 : Nat) : ℝ) * (maxDelta96 : ℝ) by rw [nat_mul_eq, Nat.cast_mul]] at hsh
      have h1 : (tc96 : ℝ) * (maxDelta96 : ℝ) / (2 * Q96R) - 1 ≤ (maxDu96 : ℝ) := by
        have havgR : (tc96 : ℝ) ≤ ((Nat.shiftRight (Nat.add tc96 tEnd96) 1 : Nat) : ℝ) := by exact_mod_cast havgGe
        have hm : (tc96 : ℝ) * (maxDelta96 : ℝ) ≤ ((Nat.shiftRight (Nat.add tc96 tEnd96) 1 : Nat) : ℝ) * (maxDelta96 : ℝ) :=
          mul_le_mul_of_nonneg_right havgR (Nat.cast_nonneg _)
        have hd := div_le_div_of_nonneg_right hm (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Q96R_pos.le)
        change ((Nat.shiftRight (Nat.add tc96 tEnd96) 1 : Nat) : ℝ) * (maxDelta96 : ℝ) / (2 * Q96R) < (maxDu96 : ℝ) + 1 at hsh
        linarith only [hd, hsh]
      have h2 := div_le_div_of_nonneg_right h1 Q96R_pos.le
      rw [sub_div, show (tc96 : ℝ) * (maxDelta96 : ℝ) / (2 * Q96R) / Q96R = ((tc96 : ℝ) / Q96R) * ((maxDelta96 : ℝ) / Q96R) / 2 by ring,
        htcEq] at h2
      exact h2
    have hmaxDeltaLe : (maxDelta96 : ℝ) / Q96R ≤ tCenter cert / 4 := by
      have hq : (1 : ℝ) / Q96R ≤ 1 := div_Q96R_le_of_le (by norm_num) (by norm_num)
      nlinarith only [htcGe100, hmaxDuGeR, hmaxDuLeR, hq]
    have hmaxDeltaIntLe : (maxDeltaInt : ℝ) ≤ (maxDelta96 : ℝ) / Q96R + 1 := by
      dsimp only [maxDeltaInt]; rw [hmaxDeltaEq, nat_add_eq, nat_shiftRight_div, nat_mul_eq, Nat.cast_add, Nat.cast_one]
      have h1 : (((maxDeltaIdx * cert.hNum) / 2 ^ cert.tShift : Nat) : ℝ) ≤ ((maxDeltaIdx * cert.hNum : Nat) : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self _ _
      linarith only [h1]
    have ht0Ge : 3 / 4 * tCenter cert ≤ gridPoint cert 0 := by
      have hdiff : tCenter cert - gridPoint cert 0 ≤ (maxDelta96 : ℝ) / Q96R := by
        rw [hmaxDeltaEq]; unfold tCenter gridPoint; simp only [zero_mul, add_zero]
        have heq : ((cert.t0Num : ℝ) + (cert.cIdx : ℝ) * (cert.hNum : ℝ)) / ((2 ^ cert.tShift : Nat) : ℝ) -
            (cert.t0Num : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ) =
            ((cert.cIdx * cert.hNum : Nat) : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ) := by rw [Nat.cast_mul]; ring
        rw [Nat.cast_add, Nat.cast_mul, heq]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right cert.hNum (Nat.le_max_left _ _)) (by positivity)
      linarith only [hdiff, hmaxDeltaLe]
    linarith only [ht0Ge, hmaxDeltaLe, hmaxDeltaIntLe, htcGe100]
  exact ⟨htailErr, hDeltaLe⟩

private theorem buildWindowPhaseQuadPlan_coeff_bounds {cert : OSWindowCert} {tp : WindowThetaPlan}
    (hValid : cert.anchor.Valid) (hShift : cert.tShift ≤ 80) (hDuShift : cert.duShift ≤ 80)
    (hM1 : 1 ≤ cert.M) (hcIdx : cert.cIdx < cert.M) (hMLe : cert.M ≤ 65536)
    (htp : buildWindowThetaPlan cert = some tp)
    {h96 halfDu96 halfAlpha96 : Nat}
    (hh96 : h96 = Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
    (hhalfDu : halfDu96 = Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
    (hLt1 : halfDu96 < Nat.sub (Nat.shiftRight tp.logUc96 2) (Nat.shiftRight logPi96N 1))
    (hLe2 : Nat.div (Nat.shiftLeft (Nat.shiftRight (Nat.mul h96 h96) 96) cert.tShift)
        (Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) 2) ≤ halfAlpha96) :
    let tcNum := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
    let t0Int := Nat.shiftRight cert.t0Num cert.tShift
    let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
    let maxDeltaInt := Nat.add (Nat.shiftRight (Nat.mul maxDeltaIdx cert.hNum) cert.tShift) 1
    let mainPos0 := Nat.shiftRight (Nat.mul (Nat.shiftRight tp.tc96 2) tp.logUc96) 96
    let subLin0 := Nat.shiftRight (Nat.mul (Nat.shiftRight tp.tc96 1) onePlusLogPi96N) 96
    let theta0 := Nat.sub (Nat.sub mainPos0 subLin0) tp.tailMag96
    let thetaPrime96 := Nat.sub (Nat.shiftRight tp.logUc96 2) (Nat.shiftRight logPi96N 1)
    let c1_96 := Nat.shiftRight (Nat.mul (Nat.sub thetaPrime96 halfDu96) h96) 96
    let h2_96 := Nat.shiftRight (Nat.mul h96 h96) 96
    let thetaQuad96 := Nat.div (Nat.shiftLeft h2_96 cert.tShift) (Nat.shiftLeft tcNum 2)
    let c2_96 := Nat.sub halfAlpha96 thetaQuad96
    let t0Sq := Nat.mul t0Int t0Int
    let d3 := Nat.mul (Nat.mul maxDeltaInt maxDeltaInt) maxDeltaInt
    theta0 ≤ 2 ^ 137 ∧
    c1_96 ≤ 30 * h96 ∧
    ∀ m < cert.M,
      let dInt : ℝ := (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ)
      let φEx : ℝ := riemannSiegelThetaApproximant 2 0 (gridPoint cert m) -
        (dInt * hR cert) * (duR cert / 2) - ((halfAlpha96 : ℝ) / Q96R) * dInt ^ 2
      |((theta0 : ℝ) / Q96R + ((c1_96 : ℝ) / Q96R) * dInt - ((c2_96 : ℝ) / Q96R) * dInt ^ 2) - φEx| ≤
        (tp.thetaErr48 : ℝ) / Q48R + ((Nat.div (Nat.shiftLeft d3 48) (Nat.mul 12 t0Sq) : Nat) : ℝ) / Q48R +
        16 / Q48R := by
  intro tcNum t0Int maxDeltaIdx maxDeltaInt mainPos0 subLin0 theta0 thetaPrime96 c1_96 h2_96 thetaQuad96 c2_96 t0Sq d3
  have hTP := buildWindowThetaPlan_spec hValid hShift hM1 hcIdx htp
  have hlogUcErr := buildWindowThetaPlan_logUc_bound hValid hShift hM1 hcIdx htp
  have ⟨htailErr, hDeltaLeT0⟩ := buildWindowThetaPlan_tail_and_delta hValid hShift hM1 hcIdx htp
  obtain ⟨⟨_, _, _, _, htcNumNe0⟩, _, ⟨ht0IntGe, htEndIntLe, _⟩, htpTc, _, _, _, _, _, htpErrEq⟩ :=
    buildWindowThetaPlan_destruct_v53 htp
  have htcNumPos : 0 < tcNum := Nat.pos_of_ne_zero htcNumNe0
  have htcEq : (tp.tc96 : ℝ) / Q96R = tCenter cert := hTP.htcEq
  have htcGe100 : 100 ≤ tCenter cert := hTP.ht0Ge100.trans (gridPoint_mono cert (Nat.zero_le _))
  have htcLe4e10 : tCenter cert ≤ 40000000000 := (gridPoint_mono cert (Nat.le_sub_one_of_lt hcIdx)).trans hTP.htEndLe
  have hh96R : (h96 : ℝ) / Q96R = hR cert := by
    rw [hh96]; unfold hR Q96R; rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : ((2 ^ 96 : Nat) : ℝ) = ((2 ^ cert.tShift : Nat) : ℝ) * (2 : ℝ) ^ (96 - cert.tShift) := by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, show cert.tShift + (96 - cert.tShift) = 96 by clear * - hShift; omega]
    rw [hpow, mul_div_mul_right _ _ (by positivity)]
  have hhalfDuR : (halfDu96 : ℝ) / Q96R = duR cert / 2 := by
    rw [hhalfDu]; unfold duR Q96R
    have hev : Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) =
        2 * Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1 := by
      rw [nat_shiftRight_div, pow_one, nat_shiftLeft_mul, nat_sub_eq,
        show 2 ^ (96 - cert.duShift) = 2 * 2 ^ (95 - cert.duShift) by rw [← pow_succ', show 95 - cert.duShift + 1 = 96 - cert.duShift by clear * - hDuShift; omega],
        ← mul_assoc, mul_comm cert.duNum 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    have hpow : ((2 ^ 96 : Nat) : ℝ) = ((2 ^ cert.duShift : Nat) : ℝ) * (2 : ℝ) ^ (96 - cert.duShift) := by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, show cert.duShift + (96 - cert.duShift) = 96 by clear * - hDuShift; omega]
    have h1 : ((Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) : Nat) : ℝ) / ((2 ^ 96 : Nat) : ℝ) =
        (cert.duNum : ℝ) / ((2 ^ cert.duShift : Nat) : ℝ) := by
      rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow,
        mul_div_mul_right _ _ (by positivity)]
    conv_rhs => rw [← h1, hev]
    rw [Nat.cast_mul, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat]; ring
  have hlogPiErr : |(logPi96N : ℝ) / Q96R - Real.log Real.pi| ≤ 1 / Q96R := by
    have hge : Nat.shiftLeft 1 96 ≤ onePlusLogPi96N := by unfold onePlusLogPi96N; decide
    have hcast : (logPi96N : ℝ) / Q96R = (onePlusLogPi96N : ℝ) / Q96R - 1 := by
      unfold logPi96N; rw [nat_sub_eq, Nat.cast_sub hge, sub_div, nat_shiftLeft_mul, one_mul,
        show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl, div_self Q96R_pos.ne']
    rw [hcast, show (onePlusLogPi96N : ℝ) / Q96R - 1 - Real.log Real.pi = (onePlusLogPi96N : ℝ) / Q96R - (1 + Real.log Real.pi) by ring]
    exact verifiedQ96Consts.onePlusLogPi
  have hlogUcUp : (tp.logUc96 : ℝ) / Q96R ≤ 120 := by
    have hrSmall : (cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hValid.hLogRad.le
    have hucUp : 1 / 16 + (tCenter cert) ^ 2 / 4 ≤ Real.exp 100 := by
      have h1 : 1 / 16 + (tCenter cert) ^ 2 / 4 ≤ (40000000000 : ℝ) ^ 2 := by nlinarith only [htcGe100, htcLe4e10]
      have h2 : (40000000000 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 100 := by norm_num
      have h3 : (2 : ℝ) ^ 100 ≤ Real.exp 100 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (2 : ℝ) ^ 100 ≤ (Real.exp 1) ^ 100 := pow_le_pow_left₀ (by norm_num) he 100
          _ = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hlogLe : Real.log (1 / 16 + (tCenter cert) ^ 2 / 4) ≤ 100 :=
      (Real.log_le_iff_le_exp (by positivity)).mpr hucUp
    have hlogErrLe : ∀ y : Nat, y ≤ 2 ^ 94 → (log1pSignedErr96 y : ℝ) / Q96R ≤ 1 := fun y hy => by
      have hN : log1pSignedErr96 y ≤ 2 ^ 96 := by
        have hx2 : Nat.shiftRight (Nat.mul y y) 96 ≤ 2 ^ 92 := by
          rw [nat_shiftRight_div, nat_mul_eq]
          exact Nat.div_le_of_le_mul ((Nat.mul_le_mul hy hy).trans (by decide))
        have hx3 : Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) y) 96 ≤ 2 ^ 90 := by
          rw [nat_shiftRight_div, nat_mul_eq]
          exact Nat.div_le_of_le_mul ((Nat.mul_le_mul hx2 hy).trans (by decide))
        have hx4 : Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) (Nat.shiftRight (Nat.mul y y) 96)) 96 ≤ 2 ^ 88 := by
          rw [nat_shiftRight_div, nat_mul_eq]
          exact Nat.div_le_of_le_mul ((Nat.mul_le_mul hx2 hx2).trans (by decide))
        have hx6 : Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) (Nat.shiftRight (Nat.mul y y) 96)) 96)
            (Nat.shiftRight (Nat.mul y y) 96)) 96 ≤ 2 ^ 84 := by
          rw [nat_shiftRight_div, nat_mul_eq]
          exact Nat.div_le_of_le_mul ((Nat.mul_le_mul hx4 hx2).trans (by decide))
        unfold log1pSignedErr96; dsimp only
        split_ifs
        · rw [nat_add_eq]; exact (Nat.add_le_add_right hx3 16).trans (by decide)
        · rw [nat_add_eq]; exact (Nat.add_le_add_right (max_le (by decide) hx4) 32).trans (by decide)
        · rw [nat_add_eq]; exact (Nat.add_le_add_right (max_le (by decide) hx6) 64).trans (by decide)
        · decide
        · decide
      rw [div_le_one Q96R_pos]; exact_mod_cast hN
    have ⟨_, hx0Le, _, _, _, _, _, _, _, _⟩ := buildWindowThetaPlan_destruct_v53 htp
    have hq6 : (6 : ℝ) / Q96R ≤ 1 := div_Q96R_le_of_le (by norm_num) (by norm_num)
    have h1 := hlogErrLe _ hx0Le
    have hlogUcErr' := hlogUcErr
    dsimp only at hlogUcErr'
    rw [add_div] at hlogUcErr'
    linarith only [(abs_le.mp hlogUcErr').2, hrSmall, hlogLe, h1, hq6]
  have htheta0Le : theta0 ≤ 2 ^ 137 := by
    have h1 : theta0 ≤ mainPos0 := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    have h2 : (mainPos0 : ℝ) / Q96R ≤ (tCenter cert / 4) * ((tp.logUc96 : ℝ) / Q96R) := by
      have hs := (nat_shiftRight_bounds (Nat.mul (Nat.shiftRight tp.tc96 2) tp.logUc96) 96).1
      rw [nat_mul_eq, Nat.cast_mul, show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl] at hs
      have htc4 : ((Nat.shiftRight tp.tc96 2 : Nat) : ℝ) / Q96R ≤ tCenter cert / 4 := by
        rw [← htcEq, nat_shiftRight_div]
        have : (((tp.tc96 / 4 : Nat) : ℝ) * 4) ≤ (tp.tc96 : ℝ) := by exact_mod_cast Nat.div_mul_le_self tp.tc96 4
        have := div_le_div_of_nonneg_right this Q96R_pos.le; linarith
      have hA := div_le_div_of_nonneg_right hs Q96R_pos.le
      rw [show ((Nat.shiftRight tp.tc96 2 : Nat) : ℝ) * (tp.logUc96 : ℝ) / Q96R / Q96R =
          (((Nat.shiftRight tp.tc96 2 : Nat) : ℝ) / Q96R) * ((tp.logUc96 : ℝ) / Q96R) by ring] at hA
      exact hA.trans (mul_le_mul_of_nonneg_right htc4 (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le))
    have h3 : (mainPos0 : ℝ) / Q96R ≤ 2 ^ 41 := by nlinarith only [h2, htcGe100, htcLe4e10, hlogUcUp]
    have h4 : (mainPos0 : ℝ) ≤ ((2 ^ 137 : Nat) : ℝ) := by
      have h3' := (div_le_iff₀ Q96R_pos).mp h3
      rw [Q96R_eq_pow96] at h3'
      rw [Nat.cast_pow, Nat.cast_ofNat]
      linarith only [h3', show (2 : ℝ) ^ 41 * (2 : ℝ) ^ 96 = (2 : ℝ) ^ 137 by norm_num]
    exact h1.trans (Nat.cast_le.mp h4)
  have hc1Le : c1_96 ≤ 30 * h96 := by
    have htp30 : Nat.sub thetaPrime96 halfDu96 ≤ 30 * 2 ^ 96 := by
      have h1 : (tp.logUc96 : ℝ) ≤ 120 * Q96R := (div_le_iff₀ Q96R_pos).mp hlogUcUp
      have h2 : tp.logUc96 ≤ 120 * 2 ^ 96 := by unfold Q96R at h1; exact_mod_cast h1
      have h3 : Nat.shiftRight tp.logUc96 2 ≤ 30 * 2 ^ 96 := by
        rw [nat_shiftRight_div]; exact Nat.div_le_of_le_mul (h2.trans (by ring_nf; rfl))
      exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans h3)
    dsimp only [c1_96]; rw [nat_shiftRight_div, nat_mul_eq]
    exact Nat.div_le_of_le_mul ((Nat.mul_le_mul_right h96 htp30).trans (by ring_nf; rfl))
  refine ⟨htheta0Le, hc1Le, fun m hm => ?_⟩
  intro dInt φEx
  set tR : ℝ := gridPoint cert m
  set tcR : ℝ := tCenter cert
  set t0R : ℝ := gridPoint cert 0
  set ucR : ℝ := 1 / 16 + tcR ^ 2 / 4
  have htEq : tR = tcR + dInt * hR cert := gridPoint_eq_tCenter_add cert m
  have ht0Ge100 : 100 ≤ t0R := hTP.ht0Ge100
  have htGe : t0R ≤ tR := gridPoint_mono cert (Nat.zero_le m)
  have htcGe : t0R ≤ tcR := gridPoint_mono cert (Nat.zero_le cert.cIdx)
  have htLeEnd : tR ≤ gridPoint cert (cert.M - 1) := gridPoint_mono cert (Nat.le_sub_one_of_lt hm)
  set tEndNum := Nat.add cert.t0Num (Nat.mul (Nat.sub cert.M 1) cert.hNum)
  set tEndInt := Nat.add (Nat.shiftRight tEndNum cert.tShift) 1
  have htLtEndInt : tR < (tEndInt : ℝ) := by
    have hlt : gridPoint cert (cert.M - 1) < (tEndInt : ℝ) := by
      unfold gridPoint; dsimp only [tEndInt, tEndNum]; rw [nat_add_eq, nat_shiftRight_div, nat_add_eq, nat_mul_eq, nat_sub_eq]
      rw [div_lt_iff₀ (by positivity)]
      have h1 := Nat.lt_mul_div_succ (cert.t0Num + (cert.M - 1) * cert.hNum) (by positivity : 0 < 2 ^ cert.tShift)
      rw [mul_comm (2 ^ cert.tShift)] at h1; exact_mod_cast h1
    linarith
  have hdAbsLe : |dInt| ≤ (maxDeltaIdx : ℝ) := by
    dsimp only [dInt, maxDeltaIdx]
    by_cases hlt : m < cert.cIdx
    · have hltR : (m : ℝ) < (cert.cIdx : ℝ) := Nat.cast_lt.mpr hlt
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_of_neg (by linarith only [hltR])]
      have h1 : (cert.cIdx : ℝ) ≤ ((max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx) : Nat) : ℝ) :=
        Nat.cast_le.mpr (Nat.le_max_left _ _)
      linarith only [h1, Nat.cast_nonneg (α := ℝ) m]
    · have hgeR : (cert.cIdx : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.le_of_not_lt hlt)
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (by linarith only [hgeR])]
      have h1 : m - cert.cIdx ≤ max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx) :=
        (by rw [nat_sub_eq, nat_sub_eq]; omega : m - cert.cIdx ≤ Nat.sub (Nat.sub cert.M 1) cert.cIdx).trans (Nat.le_max_right _ _)
      have h2 : ((m - cert.cIdx : Nat) : ℝ) ≤ ((max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx) : Nat) : ℝ) :=
        Nat.cast_le.mpr h1
      rwa [Nat.cast_sub (Nat.le_of_not_lt hlt)] at h2
  have hdAbs65k : |dInt| ≤ 65536 := hdAbsLe.trans (by
    exact_mod_cast (show maxDeltaIdx ≤ 65536 by dsimp only [maxDeltaIdx]; rw [nat_sub_eq, nat_sub_eq]; omega))
  have hδLeΔ : |tR - tcR| ≤ (maxDeltaInt : ℝ) := by
    have hhNonneg : 0 ≤ hR cert := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [htEq, add_sub_cancel_left, abs_mul, abs_of_nonneg hhNonneg]
    have h1 : |dInt| * hR cert ≤ ((maxDeltaIdx * cert.hNum : Nat) : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ) := by
      unfold hR; rw [Nat.cast_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_right hdAbsLe (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have h2 : ((maxDeltaIdx * cert.hNum : Nat) : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ) < (maxDeltaInt : ℝ) := by
      dsimp only [maxDeltaInt]; rw [nat_add_eq, nat_shiftRight_div, nat_mul_eq, div_lt_iff₀ (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2)))]
      have hlt := Nat.lt_mul_div_succ (maxDeltaIdx * cert.hNum) (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ cert.tShift)
      rw [mul_comm (2 ^ cert.tShift)] at hlt; exact_mod_cast hlt
    linarith only [h1, h2]
  have hΔGe1 : (1 : ℝ) ≤ (maxDeltaInt : ℝ) := by dsimp only [maxDeltaInt]; rw [nat_add_eq, Nat.cast_add, Nat.cast_one]; linarith [Nat.cast_nonneg (α := ℝ) (Nat.shiftRight (Nat.mul maxDeltaIdx cert.hNum) cert.tShift)]
  have hpsi := psi_cubic_bound ht0Ge100 htcGe htGe (by linarith) hDeltaLeT0 hδLeΔ
  have htailLip := constTailV53_lip ht0Ge100 htGe htcGe hΔGe1 hδLeΔ
  -- Exact decomposition of `theta0 / Q96R`, `c1_96 / Q96R`, `c2_96 / Q96R` vs `φEx`:
  have htheta0Err : |(theta0 : ℝ) / Q96R - ((tcR / 4) * ((tp.logUc96 : ℝ) / Q96R) - (tcR / 2) * (1 + Real.log Real.pi) - (tp.tailMag96 : ℝ) / Q96R)| ≤ 1 / Q48R := by
    have hmain : |(mainPos0 : ℝ) / Q96R - (tcR / 4) * ((tp.logUc96 : ℝ) / Q96R)| ≤ 121 / Q96R := by
      have hs := abs_nat_shiftRight_sub_le (Nat.mul (Nat.shiftRight tp.tc96 2) tp.logUc96) 96
      rw [show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl] at hs
      have hA : |(mainPos0 : ℝ) / Q96R - (((Nat.shiftRight tp.tc96 2 : Nat) : ℝ) / Q96R) * ((tp.logUc96 : ℝ) / Q96R)| ≤ 1 / Q96R := by
        have heq : (mainPos0 : ℝ) / Q96R - (((Nat.shiftRight tp.tc96 2 : Nat) : ℝ) / Q96R) * ((tp.logUc96 : ℝ) / Q96R) =
            ((mainPos0 : ℝ) - ((Nat.mul (Nat.shiftRight tp.tc96 2) tp.logUc96 : Nat) : ℝ) / Q96R) / Q96R := by rw [nat_mul_eq, Nat.cast_mul]; ring
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs Q96R_pos.le
      have htc4 : |((Nat.shiftRight tp.tc96 2 : Nat) : ℝ) / Q96R - tcR / 4| ≤ 1 / Q96R := by
        have hs4 := abs_nat_shiftRight_sub_le tp.tc96 2
        have heq : ((Nat.shiftRight tp.tc96 2 : Nat) : ℝ) / Q96R - tcR / 4 =
            (((Nat.shiftRight tp.tc96 2 : Nat) : ℝ) - (tp.tc96 : ℝ) / ((2 ^ 2 : Nat) : ℝ)) / Q96R := by rw [← htcEq]; norm_num; ring
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs4 Q96R_pos.le
      have hB : |(((Nat.shiftRight tp.tc96 2 : Nat) : ℝ) / Q96R) * ((tp.logUc96 : ℝ) / Q96R) - (tcR / 4) * ((tp.logUc96 : ℝ) / Q96R)| ≤ 120 / Q96R := by
        rw [← sub_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le)]
        calc |((Nat.shiftRight tp.tc96 2 : Nat) : ℝ) / Q96R - tcR / 4| * ((tp.logUc96 : ℝ) / Q96R)
            ≤ (1 / Q96R) * 120 := mul_le_mul htc4 hlogUcUp (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le) (div_nonneg zero_le_one Q96R_pos.le)
          _ = 120 / Q96R := by ring
      exact (abs_sub_le _ ((((Nat.shiftRight tp.tc96 2 : Nat) : ℝ) / Q96R) * ((tp.logUc96 : ℝ) / Q96R)) _).trans (by linarith only [hA, hB])
    have hsubL : |(subLin0 : ℝ) / Q96R - (tcR / 2) * (1 + Real.log Real.pi)| ≤ 30000000000 / Q96R := by
      have hs := abs_nat_shiftRight_sub_le (Nat.mul (Nat.shiftRight tp.tc96 1) onePlusLogPi96N) 96
      rw [show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl] at hs
      have ht2 : ((Nat.shiftRight tp.tc96 1 : Nat) : ℝ) / Q96R = tcR / 2 := by
        rw [nat_shiftRight_div, ← htcEq]
        have hR : ((tp.tc96 / 2 : Nat) : ℝ) * 2 = (tp.tc96 : ℝ) := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hTP.htcEven)
        linarith [show ((tp.tc96 / 2 : Nat) : ℝ) / Q96R = (((tp.tc96 / 2 : Nat) : ℝ) * 2 / Q96R) / 2 by ring]
      have hA : |(subLin0 : ℝ) / Q96R - (tcR / 2) * ((onePlusLogPi96N : ℝ) / Q96R)| ≤ 1 / Q96R := by
        have heq : (subLin0 : ℝ) / Q96R - (tcR / 2) * ((onePlusLogPi96N : ℝ) / Q96R) =
            ((subLin0 : ℝ) - ((Nat.mul (Nat.shiftRight tp.tc96 1) onePlusLogPi96N : Nat) : ℝ) / Q96R) / Q96R := by rw [← ht2, nat_mul_eq, Nat.cast_mul]; ring
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs Q96R_pos.le
      have hB : |(tcR / 2) * ((onePlusLogPi96N : ℝ) / Q96R) - (tcR / 2) * (1 + Real.log Real.pi)| ≤ 20000000000 / Q96R := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith)]
        calc _ ≤ 20000000000 * (1 / Q96R) := mul_le_mul (by linarith) verifiedQ96Consts.onePlusLogPi (abs_nonneg _) (by norm_num)
          _ = 20000000000 / Q96R := by ring
      exact (abs_sub_le _ ((tcR / 2) * ((onePlusLogPi96N : ℝ) / Q96R)) _).trans (by linarith only [hA, hB, Q96R_pos])
    have hnoUnder : subLin0 + tp.tailMag96 ≤ mainPos0 := by
      have hpi : 1 + Real.log Real.pi ≤ 2.2 := by
        have h1 := verifiedQ96Consts.onePlusLogPi
        have h2 : (onePlusLogPi96N : ℝ) / Q96R ≤ 2.15 := by unfold onePlusLogPi96N Q96R; norm_num
        have hq : (1 : ℝ) / Q96R ≤ 0.05 := div_Q96R_le_of_le (by norm_num) (by norm_num)
        linarith [(abs_le.mp h1).1]
      have hq1 : (30000000000 : ℝ) / Q96R ≤ 1 := div_Q96R_le_of_le (by norm_num) (by norm_num)
      have hq2 : (121 : ℝ) / Q96R ≤ 1 := div_Q96R_le_of_le (by norm_num) (by norm_num)
      have hleR : ((subLin0 + tp.tailMag96 : Nat) : ℝ) / Q96R ≤ (mainPos0 : ℝ) / Q96R := by
        rw [Nat.cast_add, add_div]
        have h1 : (mainPos0 : ℝ) / Q96R ≥ (tcR / 4) * 6 - 1 := by
          have : (tcR / 4) * 6 ≤ (tcR / 4) * ((tp.logUc96 : ℝ) / Q96R) := mul_le_mul_of_nonneg_left hTP.hlogUcLo (by linarith)
          linarith [(abs_le.mp hmain).1]
        have h2 : (subLin0 : ℝ) / Q96R ≤ (tcR / 2) * 2.2 + 1 := by
          have : (tcR / 2) * (1 + Real.log Real.pi) ≤ (tcR / 2) * 2.2 := mul_le_mul_of_nonneg_left hpi (by linarith)
          linarith [(abs_le.mp hsubL).2]
        linarith [hTP.htailLe]
      exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right Q96R_pos).mp hleR)
    have hcast : (theta0 : ℝ) / Q96R = (mainPos0 : ℝ) / Q96R - (subLin0 : ℝ) / Q96R - (tp.tailMag96 : ℝ) / Q96R := by
      dsimp only [theta0]; rw [nat_sub_eq, nat_sub_eq, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
    rw [hcast]
    have hsp : (mainPos0 : ℝ) / Q96R - (subLin0 : ℝ) / Q96R - (tp.tailMag96 : ℝ) / Q96R -
        ((tcR / 4) * ((tp.logUc96 : ℝ) / Q96R) - (tcR / 2) * (1 + Real.log Real.pi) - (tp.tailMag96 : ℝ) / Q96R) =
        ((mainPos0 : ℝ) / Q96R - (tcR / 4) * ((tp.logUc96 : ℝ) / Q96R)) - ((subLin0 : ℝ) / Q96R - (tcR / 2) * (1 + Real.log Real.pi)) := by ring
    rw [hsp]
    have hq : (121 : ℝ) / Q96R + 30000000000 / Q96R ≤ 1 / Q48R := by rw [← add_div]; exact div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    exact (abs_sub _ _).trans (by linarith only [hmain, hsubL, hq])
  have hc1Err : |((c1_96 : ℝ) / Q96R) * dInt - (((tp.logUc96 : ℝ) / Q96R / 4 - Real.log Real.pi / 2 - duR cert / 2) * (dInt * hR cert))| ≤ 1 / Q48R := by
    have htpR : |((Nat.sub thetaPrime96 halfDu96 : Nat) : ℝ) / Q96R - ((tp.logUc96 : ℝ) / Q96R / 4 - Real.log Real.pi / 2 - duR cert / 2)| ≤ 3 / Q96R := by
      have hlogPiLe : Nat.shiftRight logPi96N 1 ≤ Nat.shiftRight tp.logUc96 2 := by
        have h1 : (Nat.shiftRight logPi96N 1 : ℝ) / Q96R ≤ 1 := by
          have : Nat.shiftRight logPi96N 1 ≤ 2 ^ 96 := by unfold logPi96N onePlusLogPi96N; decide
          rw [div_le_one Q96R_pos]; exact_mod_cast this
        have h2 : (Nat.shiftRight tp.logUc96 2 : ℝ) / Q96R ≥ 1 := by
          have hs := (nat_shiftRight_bounds tp.logUc96 2).2
          have hq : (1 : ℝ) / Q96R ≤ 1 / 2 := div_Q96R_le_of_le (by norm_num) (by norm_num)
          rw [show ((2 ^ 2 : Nat) : ℝ) = 4 by norm_num] at hs
          have h3 : (tp.logUc96 : ℝ) / 4 - 1 ≤ (Nat.shiftRight tp.logUc96 2 : ℝ) := by linarith only [hs]
          have h4 := div_le_div_of_nonneg_right h3 Q96R_pos.le
          rw [sub_div, div_right_comm] at h4; linarith only [h4, hq, hTP.hlogUcLo]
        exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right Q96R_pos).mp (h1.trans h2))
      rw [nat_sub_eq, Nat.cast_sub hLt1.le, sub_div, hhalfDuR]
      rw [nat_sub_eq, Nat.cast_sub hlogPiLe, sub_div]
      have hs1 := abs_nat_shiftRight_sub_le tp.logUc96 2
      have hs2 := abs_nat_shiftRight_sub_le logPi96N 1
      have hA : |((Nat.shiftRight tp.logUc96 2 : Nat) : ℝ) / Q96R - (tp.logUc96 : ℝ) / Q96R / 4| ≤ 1 / Q96R := by
        have heq : ((Nat.shiftRight tp.logUc96 2 : Nat) : ℝ) / Q96R - (tp.logUc96 : ℝ) / Q96R / 4 =
            (((Nat.shiftRight tp.logUc96 2 : Nat) : ℝ) - (tp.logUc96 : ℝ) / ((2 ^ 2 : Nat) : ℝ)) / Q96R := by norm_num; ring
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs1 Q96R_pos.le
      have hB : |((Nat.shiftRight logPi96N 1 : Nat) : ℝ) / Q96R - Real.log Real.pi / 2| ≤ 2 / Q96R := by
        have hB1 : |((Nat.shiftRight logPi96N 1 : Nat) : ℝ) / Q96R - (logPi96N : ℝ) / Q96R / 2| ≤ 1 / Q96R := by
          have heq : ((Nat.shiftRight logPi96N 1 : Nat) : ℝ) / Q96R - (logPi96N : ℝ) / Q96R / 2 =
              (((Nat.shiftRight logPi96N 1 : Nat) : ℝ) - (logPi96N : ℝ) / ((2 ^ 1 : Nat) : ℝ)) / Q96R := by norm_num; ring
          rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs2 Q96R_pos.le
        have hB2 : |(logPi96N : ℝ) / Q96R / 2 - Real.log Real.pi / 2| ≤ 1 / Q96R := by
          rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        exact (abs_sub_le _ ((logPi96N : ℝ) / Q96R / 2) _).trans (by linarith only [hB1, hB2])
      have hsp : ((Nat.shiftRight tp.logUc96 2 : Nat) : ℝ) / Q96R - ((Nat.shiftRight logPi96N 1 : Nat) : ℝ) / Q96R - duR cert / 2 -
          ((tp.logUc96 : ℝ) / Q96R / 4 - Real.log Real.pi / 2 - duR cert / 2) =
          (((Nat.shiftRight tp.logUc96 2 : Nat) : ℝ) / Q96R - (tp.logUc96 : ℝ) / Q96R / 4) -
          (((Nat.shiftRight logPi96N 1 : Nat) : ℝ) / Q96R - Real.log Real.pi / 2) := by ring
      rw [hsp]; exact (abs_sub _ _).trans (by linarith only [hA, hB])
    have hs := abs_nat_shiftRight_sub_le (Nat.mul (Nat.sub thetaPrime96 halfDu96) h96) 96
    rw [show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl] at hs
    have hA : |(c1_96 : ℝ) / Q96R - (((Nat.sub thetaPrime96 halfDu96 : Nat) : ℝ) / Q96R) * hR cert| ≤ 1 / Q96R := by
      have heq : (c1_96 : ℝ) / Q96R - (((Nat.sub thetaPrime96 halfDu96 : Nat) : ℝ) / Q96R) * hR cert =
          ((c1_96 : ℝ) - ((Nat.mul (Nat.sub thetaPrime96 halfDu96) h96 : Nat) : ℝ) / Q96R) / Q96R := by
        rw [← hh96R, nat_mul_eq, Nat.cast_mul]; ring
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs Q96R_pos.le
    have h1 : |((c1_96 : ℝ) / Q96R) * dInt - (((Nat.sub thetaPrime96 halfDu96 : Nat) : ℝ) / Q96R) * (dInt * hR cert)| ≤ 65536 / Q96R := by
      rw [show ((c1_96 : ℝ) / Q96R) * dInt - (((Nat.sub thetaPrime96 halfDu96 : Nat) : ℝ) / Q96R) * (dInt * hR cert) =
        ((c1_96 : ℝ) / Q96R - (((Nat.sub thetaPrime96 halfDu96 : Nat) : ℝ) / Q96R) * hR cert) * dInt by ring, abs_mul]
      calc _ ≤ (1 / Q96R) * 65536 := mul_le_mul hA hdAbs65k (abs_nonneg _) (by positivity)
        _ = 65536 / Q96R := by ring
    have h2 : |(((Nat.sub thetaPrime96 halfDu96 : Nat) : ℝ) / Q96R) * (dInt * hR cert) -
        (((tp.logUc96 : ℝ) / Q96R / 4 - Real.log Real.pi / 2 - duR cert / 2) * (dInt * hR cert))| ≤ (3 * 40000000000) / Q96R := by
      rw [← sub_mul, abs_mul]
      have hδLe4e10 : |dInt * hR cert| ≤ 40000000000 := by
        have : tR - tcR = dInt * hR cert := by linarith
        rw [← this]; exact hδLeΔ.trans (hDeltaLeT0.trans (htcGe.trans htcLe4e10))
      calc _ ≤ (3 / Q96R) * 40000000000 := mul_le_mul htpR hδLe4e10 (abs_nonneg _) (by positivity)
        _ = (3 * 40000000000) / Q96R := by ring
    have hq : (65536 : ℝ) / Q96R + (3 * 40000000000) / Q96R ≤ 1 / Q48R := by rw [← add_div]; exact div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    exact (abs_sub_le _ ((((Nat.sub thetaPrime96 halfDu96 : Nat) : ℝ) / Q96R) * (dInt * hR cert)) _).trans (by linarith only [h1, h2, hq])
  have hc2Err : |((c2_96 : ℝ) / Q96R) * dInt ^ 2 - (((halfAlpha96 : ℝ) / Q96R) * dInt ^ 2 - (dInt * hR cert) ^ 2 / (4 * tcR))| ≤ 1 / Q48R := by
    have hqErr : |(thetaQuad96 : ℝ) / Q96R - (hR cert) ^ 2 / (4 * tcR)| ≤ 2 / Q96R := by
      have hs := abs_nat_shiftRight_sub_le (Nat.mul h96 h96) 96
      rw [show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl] at hs
      have hh2 : |(h2_96 : ℝ) / Q96R - (hR cert) ^ 2| ≤ 1 / Q96R := by
        have heq : (h2_96 : ℝ) / Q96R - (hR cert) ^ 2 = ((h2_96 : ℝ) - ((Nat.mul h96 h96 : Nat) : ℝ) / Q96R) / Q96R := by
          rw [← hh96R, nat_mul_eq, Nat.cast_mul]; ring
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs Q96R_pos.le
      have htcSh : ((Nat.shiftLeft tcNum 2 : Nat) : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ) = 4 * tcR := by
        rw [nat_shiftLeft_mul, Nat.cast_mul, show ((2 ^ 2 : Nat) : ℝ) = 4 by norm_num]
        dsimp only [tcR, tcNum]; unfold tCenter gridPoint; rw [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul]; ring
      have hdiv := abs_nat_div_sub_le (Nat.shiftLeft h2_96 cert.tShift) (Nat.shiftLeft tcNum 2) (by rw [nat_shiftLeft_mul]; exact Nat.mul_pos htcNumPos (by decide))
      have hA : |(thetaQuad96 : ℝ) / Q96R - ((h2_96 : ℝ) / Q96R) / (4 * tcR)| ≤ 1 / Q96R := by
        have hpow : ((Nat.shiftLeft h2_96 cert.tShift : Nat) : ℝ) / ((Nat.shiftLeft tcNum 2 : Nat) : ℝ) / Q96R =
            ((h2_96 : ℝ) / Q96R) / (4 * tcR) := by
          rw [← htcSh, nat_shiftLeft_mul, Nat.cast_mul]
          have hne1 : ((2 ^ cert.tShift : Nat) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2))).ne'
          have hne2 : ((Nat.shiftLeft tcNum 2 : Nat) : ℝ) ≠ 0 :=
            (Nat.cast_pos.mpr (by rw [nat_shiftLeft_mul]; exact Nat.mul_pos htcNumPos (by decide))).ne'
          field_simp [hne1, hne2, Q96R_pos.ne']
        have heq : (thetaQuad96 : ℝ) / Q96R - ((h2_96 : ℝ) / Q96R) / (4 * tcR) =
            ((thetaQuad96 : ℝ) - ((Nat.shiftLeft h2_96 cert.tShift : Nat) : ℝ) / ((Nat.shiftLeft tcNum 2 : Nat) : ℝ)) / Q96R := by
          rw [← hpow]; ring
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hdiv Q96R_pos.le
      have hB : |((h2_96 : ℝ) / Q96R) / (4 * tcR) - (hR cert) ^ 2 / (4 * tcR)| ≤ 1 / Q96R := by
        rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 4 * tcR)]
        exact (div_le_self (abs_nonneg _) (by linarith)).trans hh2
      exact (abs_sub_le _ (((h2_96 : ℝ) / Q96R) / (4 * tcR)) _).trans (by linarith only [hA, hB])
    have hc2Cast : (c2_96 : ℝ) / Q96R = (halfAlpha96 : ℝ) / Q96R - (thetaQuad96 : ℝ) / Q96R := by
      dsimp only [c2_96]; rw [nat_sub_eq, Nat.cast_sub hLe2, sub_div]
    rw [hc2Cast]
    have hsp : ((halfAlpha96 : ℝ) / Q96R - (thetaQuad96 : ℝ) / Q96R) * dInt ^ 2 -
        (((halfAlpha96 : ℝ) / Q96R) * dInt ^ 2 - (dInt * hR cert) ^ 2 / (4 * tcR)) =
        -((thetaQuad96 : ℝ) / Q96R - (hR cert) ^ 2 / (4 * tcR)) * dInt ^ 2 := by ring
    rw [hsp, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg dInt)]
    have hdSq : dInt ^ 2 ≤ 65536 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdAbs65k 2
    calc _ ≤ (2 / Q96R) * 65536 ^ 2 := mul_le_mul hqErr hdSq (sq_nonneg _) (by positivity)
      _ = (2 * 65536 ^ 2 : ℝ) / Q96R := by ring
      _ ≤ 1 / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
  -- Assemble ALL error terms against `tp.thetaErr48 + d3/(12 t0Sq) + 16`:
  have hexId : ((tcR / 4) * ((tp.logUc96 : ℝ) / Q96R) - (tcR / 2) * (1 + Real.log Real.pi) - (tp.tailMag96 : ℝ) / Q96R) +
      (((tp.logUc96 : ℝ) / Q96R / 4 - Real.log Real.pi / 2 - duR cert / 2) * (dInt * hR cert)) -
      (((halfAlpha96 : ℝ) / Q96R) * dInt ^ 2 - (dInt * hR cert) ^ 2 / (4 * tcR)) - φEx =
      (tR / 4) * ((tp.logUc96 : ℝ) / Q96R - Real.log ucR) - ((tp.tailMag96 : ℝ) / Q96R - constTailV53 tcR) -
      ((tR / 4) * Real.log ((1 / 16 + tR ^ 2 / 4) / ucR) - (tR - tcR) / 2 - (tR - tcR) ^ 2 / (4 * tcR)) +
      (constTailV53 tR - constTailV53 tcR) := by
    dsimp only [φEx]; rw [show gridPoint cert m = tR from rfl, thetaApprox_eq_main_sub_constTailV53 (by linarith only [ht0Ge100, htGe])]
    have hlogDiv : Real.log ((1 / 16 + tR ^ 2 / 4) / ucR) = Real.log (1 / 16 + tR ^ 2 / 4) - Real.log ucR :=
      Real.log_div (by positivity) (by dsimp only [ucR]; positivity)
    rw [hlogDiv, htEq]; ring
  let tc96 := Nat.shiftLeft tcNum (Nat.sub 96 cert.tShift)
  let t2_96 := Nat.shiftRight tc96 1
  let uc96 := Nat.add (Nat.shiftLeft 1 92) (Nat.shiftRight (Nat.mul t2_96 t2_96) 96)
  let u0_96 := Nat.shiftLeft cert.anchor.u0.c.toNat 16
  let x0Neg := Nat.blt uc96 u0_96
  let du0 := if x0Neg then Nat.sub u0_96 uc96 else Nat.sub uc96 u0_96
  let x0_96 := Nat.div (Nat.shiftLeft du0 96) u0_96
  let tEnd96 := Nat.shiftLeft tEndNum (Nat.sub 96 cert.tShift)
  let maxDelta96 := Nat.shiftLeft (Nat.mul maxDeltaIdx cert.hNum) (Nat.sub 96 cert.tShift)
  let maxDu96 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.add tc96 tEnd96) 1) maxDelta96) 97
  let uShift := Nat.log2 (Nat.shiftRight uc96 96)
  let invUcShift := Nat.add 96 uShift
  let invUc96 := Nat.div (Nat.shiftLeft 1 (Nat.add 192 uShift)) uc96
  let maxX96 := Nat.shiftRight (Nat.mul maxDu96 invUc96) invUcShift
  have hlogTerm : |(tR / 4) * ((tp.logUc96 : ℝ) / Q96R - Real.log ucR)| ≤
      ((Nat.add (Nat.shiftRight (Nat.mul cert.anchor.logU0.r tEndInt) 34) 16 : Nat) : ℝ) / Q48R +
      ((Nat.add (Nat.shiftRight (Nat.mul (Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32) tEndInt) 50) 32 : Nat) : ℝ) / Q48R := by
    rw [abs_mul, abs_of_pos (by linarith only [ht0Ge100, htGe] : (0 : ℝ) < tR / 4)]
    have h1 := mul_le_mul_of_nonneg_left hlogUcErr (by linarith only [ht0Ge100, htGe] : (0 : ℝ) ≤ tR / 4)
    have htLe : tR / 4 ≤ (tEndInt : ℝ) / 4 := by linarith only [htLtEndInt]
    have hanc : (tR / 4) * ((cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ)) ≤
        ((Nat.add (Nat.shiftRight (Nat.mul cert.anchor.logU0.r tEndInt) 34) 16 : Nat) : ℝ) / Q48R := by
      have hs := (nat_shiftRight_bounds (Nat.mul cert.anchor.logU0.r tEndInt) 34).2
      rw [show ((Nat.mul cert.anchor.logU0.r tEndInt : Nat) : ℝ) = (cert.anchor.logU0.r : ℝ) * (tEndInt : ℝ) by rw [nat_mul_eq, Nat.cast_mul],
        Nat.cast_pow, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat] at hs
      have hA : (tR / 4) * ((cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ)) ≤
          ((cert.anchor.logU0.r : ℝ) * (tEndInt : ℝ) / (2 : ℝ) ^ 34) / Q48R := by
        have heq : ((cert.anchor.logU0.r : ℝ) * (tEndInt : ℝ) / (2 : ℝ) ^ 34) / Q48R =
            ((tEndInt : ℝ) / 4) * ((cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ)) := by
          rw [Q48R_eq_pow48, Nat.cast_pow, Nat.cast_ofNat]; ring
        rw [heq]; exact mul_le_mul_of_nonneg_right htLe (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hB : ((cert.anchor.logU0.r : ℝ) * (tEndInt : ℝ) / (2 : ℝ) ^ 34) / Q48R ≤
          ((Nat.add (Nat.shiftRight (Nat.mul cert.anchor.logU0.r tEndInt) 34) 16 : Nat) : ℝ) / Q48R := by
        refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
        rw [nat_add_eq, Nat.cast_add, show ((16 : Nat) : ℝ) = 16 from Nat.cast_ofNat]; linarith only [hs]
      exact hA.trans hB
    have hlg : (tR / 4) * (((log1pSignedErr96 x0_96 : ℝ) + 6) / Q96R) ≤
        ((Nat.add (Nat.shiftRight (Nat.mul (Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32) tEndInt) 50) 32 : Nat) : ℝ) / Q48R := by
      have hs := (nat_shiftRight_bounds (Nat.mul (Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32) tEndInt) 50).2
      rw [show ((Nat.mul (Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32) tEndInt : Nat) : ℝ) =
          ((Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32 : Nat) : ℝ) * (tEndInt : ℝ) by rw [nat_mul_eq, Nat.cast_mul],
        Nat.cast_pow, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat] at hs
      have hleSum : (log1pSignedErr96 x0_96 : ℝ) + 6 ≤ ((Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32 : Nat) : ℝ) := by
        simp only [nat_add_eq, Nat.cast_add, show ((32 : Nat) : ℝ) = 32 from Nat.cast_ofNat]
        linarith only [Nat.cast_nonneg (α := ℝ) (log1pSignedErr96 maxX96)]
      have hA : (tR / 4) * (((log1pSignedErr96 x0_96 : ℝ) + 6) / Q96R) ≤
          (((Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32 : Nat) : ℝ) * (tEndInt : ℝ) / (2 : ℝ) ^ 50) / Q48R := by
        have heq : (((Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32 : Nat) : ℝ) * (tEndInt : ℝ) / (2 : ℝ) ^ 50) / Q48R =
            ((tEndInt : ℝ) / 4) * (((Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32 : Nat) : ℝ) / Q96R) := by
          rw [Q48R_eq_pow48, Q96R_eq_pow96]; ring
        rw [heq]; exact mul_le_mul htLe (div_le_div_of_nonneg_right hleSum Q96R_pos.le)
          (div_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (log1pSignedErr96 x0_96)]) Q96R_pos.le) (by linarith only [ht0Ge100, htGe, htLtEndInt])
      have hB : (((Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32 : Nat) : ℝ) * (tEndInt : ℝ) / (2 : ℝ) ^ 50) / Q48R ≤
          ((Nat.add (Nat.shiftRight (Nat.mul (Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32) tEndInt) 50) 32 : Nat) : ℝ) / Q48R := by
        refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
        have hadd32 : ((Nat.add (Nat.shiftRight (Nat.mul (Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32) tEndInt) 50) 32 : Nat) : ℝ) =
            ((Nat.shiftRight (Nat.mul (Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32) tEndInt) 50 : Nat) : ℝ) + 32 := by
          conv_lhs => rw [nat_add_eq, Nat.cast_add, show ((32 : Nat) : ℝ) = 32 from Nat.cast_ofNat]
        rw [hadd32]; linarith only [hs]
      exact hA.trans hB
    rw [mul_add] at h1; linarith only [h1, hanc, hlg]
  have ht0IntLe : (t0Int : ℝ) ≤ t0R := by
    dsimp only [t0Int, t0R]; unfold gridPoint; simp only [zero_mul, add_zero]
    rw [nat_shiftRight_div, le_div_iff₀ (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2)))]; exact_mod_cast Nat.div_mul_le_self cert.t0Num (2 ^ cert.tShift)
  have ht0SqPos : 0 < t0Sq := Nat.mul_pos (by omega) (by omega)
  have hlipCmp : (maxDeltaInt : ℝ) / t0R ^ 2 ≤ ((Nat.add (Nat.div (Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48) t0Sq) 4 : Nat) : ℝ) / Q48R := by
    have hdiv := (abs_le.mp (abs_nat_div_sub_le (Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48) t0Sq ht0SqPos)).1
    have ht0SqLe : (t0Sq : ℝ) ≤ t0R ^ 2 := by dsimp only [t0Sq]; rw [nat_mul_eq, Nat.cast_mul]; nlinarith only [ht0IntLe, ht0IntGe]
    have h1 : (maxDeltaInt : ℝ) / t0R ^ 2 ≤ (2 * (maxDeltaInt : ℝ)) / (t0Sq : ℝ) := by
      calc (maxDeltaInt : ℝ) / t0R ^ 2 ≤ (maxDeltaInt : ℝ) / (t0Sq : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr ht0SqPos) ht0SqLe
        _ ≤ (2 * (maxDeltaInt : ℝ)) / (t0Sq : ℝ) := div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) maxDeltaInt]) (Nat.cast_nonneg _)
    have h2 : (2 * (maxDeltaInt : ℝ)) / (t0Sq : ℝ) = ((Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48 : Nat) : ℝ) / (t0Sq : ℝ) / Q48R := by
      rw [nat_shiftLeft_mul, nat_mul_eq, Nat.cast_mul, Nat.cast_mul, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat, Q48R_eq_pow48, Nat.cast_pow, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat]; ring
    have h3 : ((Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48 : Nat) : ℝ) / (t0Sq : ℝ) / Q48R ≤
        ((Nat.add (Nat.div (Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48) t0Sq) 4 : Nat) : ℝ) / Q48R := by
      refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
      rw [nat_add_eq, Nat.cast_add, show ((4 : Nat) : ℝ) = 4 from Nat.cast_ofNat]
      change _ ≤ ((Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48 / t0Sq : Nat) : ℝ) + 4
      linarith only [hdiv]
    linarith only [h1, h2, h3]
  have hcubCmp : (maxDeltaInt : ℝ) ^ 3 / (12 * t0R ^ 2) ≤ ((Nat.div (Nat.shiftLeft d3 48) (Nat.mul 12 t0Sq) : Nat) : ℝ) / Q48R + 1 / Q48R := by
    have hdiv := (abs_le.mp (abs_nat_div_sub_le (Nat.shiftLeft d3 48) (Nat.mul 12 t0Sq) (Nat.mul_pos (by decide) ht0SqPos))).1
    have ht0SqLe : (t0Sq : ℝ) ≤ t0R ^ 2 := by dsimp only [t0Sq]; rw [nat_mul_eq, Nat.cast_mul]; nlinarith only [ht0IntLe, ht0IntGe]
    have hd3R : (d3 : ℝ) = (maxDeltaInt : ℝ) ^ 3 := by dsimp only [d3]; simp only [nat_mul_eq, Nat.cast_mul]; ring
    have h1 : (maxDeltaInt : ℝ) ^ 3 / (12 * t0R ^ 2) ≤ ((Nat.shiftLeft d3 48 : Nat) : ℝ) / ((Nat.mul 12 t0Sq : Nat) : ℝ) / Q48R := by
      have heq : ((Nat.shiftLeft d3 48 : Nat) : ℝ) / ((Nat.mul 12 t0Sq : Nat) : ℝ) / Q48R = (maxDeltaInt : ℝ) ^ 3 / (12 * (t0Sq : ℝ)) := by
        rw [nat_shiftLeft_mul, nat_mul_eq, Nat.cast_mul, Nat.cast_mul, show ((12 : Nat) : ℝ) = 12 from Nat.cast_ofNat, hd3R, Q48R_eq_pow48, Nat.cast_pow, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat]; ring
      rw [heq]; exact div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg _) 3) (mul_pos (by norm_num) (Nat.cast_pos.mpr ht0SqPos)) (by linarith only [ht0SqLe])
    have h2 : ((Nat.shiftLeft d3 48 : Nat) : ℝ) / ((Nat.mul 12 t0Sq : Nat) : ℝ) / Q48R - 1 / Q48R ≤
        ((Nat.div (Nat.shiftLeft d3 48) (Nat.mul 12 t0Sq) : Nat) : ℝ) / Q48R := by
      rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
      change _ ≤ ((Nat.shiftLeft d3 48 / Nat.mul 12 t0Sq : Nat) : ℝ)
      linarith only [hdiv]
    linarith only [h1, h2]
  have htpErrSplit : (tp.thetaErr48 : ℝ) / Q48R =
      ((Nat.add (Nat.div (Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48) t0Sq) 4 : Nat) : ℝ) / Q48R +
      ((Nat.add (Nat.div (Nat.shiftLeft 12 48) (Nat.mul t0Sq t0Sq)) 2 : Nat) : ℝ) / Q48R +
      ((Nat.add (Nat.shiftRight (Nat.mul cert.anchor.logU0.r tEndInt) 34) 16 : Nat) : ℝ) / Q48R +
      ((Nat.add (Nat.shiftRight (Nat.mul (Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32) tEndInt) 50) 32 : Nat) : ℝ) / Q48R := by
    rw [htpErrEq]; simp only [nat_add_eq, Nat.cast_add, add_div]; rfl
  have ht4Ge2 : (2 : ℝ) / Q48R ≤ ((Nat.add (Nat.div (Nat.shiftLeft 12 48) (Nat.mul t0Sq t0Sq)) 2 : Nat) : ℝ) / Q48R := by
    refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
    rw [nat_add_eq, Nat.cast_add, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat]
    linarith only [Nat.cast_nonneg (α := ℝ) (Nat.div (Nat.shiftLeft 12 48) (Nat.mul t0Sq t0Sq))]
  have hcomb : |((tcR / 4) * ((tp.logUc96 : ℝ) / Q96R) - (tcR / 2) * (1 + Real.log Real.pi) - (tp.tailMag96 : ℝ) / Q96R) +
      (((tp.logUc96 : ℝ) / Q96R / 4 - Real.log Real.pi / 2 - duR cert / 2) * (dInt * hR cert)) -
      (((halfAlpha96 : ℝ) / Q96R) * dInt ^ 2 - (dInt * hR cert) ^ 2 / (4 * tcR)) - φEx| ≤
      (tp.thetaErr48 : ℝ) / Q48R + ((Nat.div (Nat.shiftLeft d3 48) (Nat.mul 12 t0Sq) : Nat) : ℝ) / Q48R + 1 / Q48R := by
    rw [hexId]
    refine ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)).trans ?_
    have hhalf : (1 / 2 : ℝ) * (maxDeltaInt : ℝ) / t0R ^ 2 + (1 / 2) * (maxDeltaInt : ℝ) / t0R ^ 2 = (maxDeltaInt : ℝ) / t0R ^ 2 := by ring
    rw [htpErrSplit]; linarith only [hlogTerm, htailErr, hpsi, htailLip, hlipCmp, hcubCmp, ht4Ge2, hhalf]
  have hspF : ((theta0 : ℝ) / Q96R + ((c1_96 : ℝ) / Q96R) * dInt - ((c2_96 : ℝ) / Q96R) * dInt ^ 2) - φEx =
      ((theta0 : ℝ) / Q96R - ((tcR / 4) * ((tp.logUc96 : ℝ) / Q96R) - (tcR / 2) * (1 + Real.log Real.pi) - (tp.tailMag96 : ℝ) / Q96R)) +
      (((c1_96 : ℝ) / Q96R) * dInt - (((tp.logUc96 : ℝ) / Q96R / 4 - Real.log Real.pi / 2 - duR cert / 2) * (dInt * hR cert))) -
      (((c2_96 : ℝ) / Q96R) * dInt ^ 2 - (((halfAlpha96 : ℝ) / Q96R) * dInt ^ 2 - (dInt * hR cert) ^ 2 / (4 * tcR))) +
      (((tcR / 4) * ((tp.logUc96 : ℝ) / Q96R) - (tcR / 2) * (1 + Real.log Real.pi) - (tp.tailMag96 : ℝ) / Q96R) +
       (((tp.logUc96 : ℝ) / Q96R / 4 - Real.log Real.pi / 2 - duR cert / 2) * (dInt * hR cert)) -
       (((halfAlpha96 : ℝ) / Q96R) * dInt ^ 2 - (dInt * hR cert) ^ 2 / (4 * tcR)) - φEx) := by ring
  rw [hspF]
  refine ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
  linarith only [htheta0Err, hc1Err, hc2Err, hcomb, Q48R_pos]

/-- Complete soundness of `buildWindowPhaseQuadPlan`: for every sample `m < cert.M`, the
    `turns96` value evaluated by `evalPhaseCosSinV5` tracks `φEx(m) = θ(t_m) - z_m - β d²`
    modulo `2π` within `qp.phaseErr48 / Q48R`, and satisfies all no-underflow bounds for
    `v53_phase_recenter_exact`. -/
theorem buildWindowPhaseQuadPlan_spec {cert : OSWindowCert} {tp : WindowThetaPlan}
    {qp : WindowPhaseQuadPlan}
    (hValid : cert.anchor.Valid) (hShift : cert.tShift ≤ 80) (hDuShift : cert.duShift ≤ 80)
    (hM1 : 1 ≤ cert.M) (hcIdx : cert.cIdx < cert.M) (hMLe : cert.M ≤ 65536)
    (htp : buildWindowThetaPlan cert = some tp)
    {h96 halfDu96 halfAlpha96 : Nat}
    (hh96 : h96 = Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
    (hhalfDu : halfDu96 = Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
    (hAlphaLe : halfAlpha96 ≤ 2 ^ 100)
    (hqp : buildWindowPhaseQuadPlan cert tp h96 halfDu96 halfAlpha96 = some qp) :
    qp.tc96 = tp.tc96 ∧
    BIAS_T ≤ qp.c0TBias ∧
    qp.c2T96 ≤ 2 ^ 100 ∧
    ∀ m < cert.M,
      let dNeg := Nat.blt m cert.cIdx
      let dAbs := if dNeg then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx
      let lin := Nat.mul qp.c1T96 dAbs
      let quad := Nat.mul qp.c2T96 (Nat.mul dAbs dAbs)
      let turns96 :=
        if dNeg then Nat.land (Nat.sub qp.c0TBias (Nat.add lin quad)) MASK96
        else Nat.land (Nat.sub (Nat.add qp.c0TBias lin) quad) MASK96
      let dInt : ℝ := (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ)
      let φEx : ℝ := riemannSiegelThetaApproximant 2 0 (gridPoint cert m) -
        (dInt * hR cert) * (duR cert / 2) - ((halfAlpha96 : ℝ) / Q96R) * dInt ^ 2
      Nat.add lin quad < BIAS_T ∧
      turns96 < 2 ^ 96 ∧
      ∃ k : ℤ, |2 * Real.pi * ((turns96 : ℝ) / Q96R) - (φEx - 2 * Real.pi * (k : ℝ))| ≤
        (qp.phaseErr48 : ℝ) / Q48R := by
  unfold buildWindowPhaseQuadPlan at hqp
  dsimp only at hqp
  obtain ⟨hb1, hqp⟩ := if_none_eq_some_v53 hqp
  obtain ⟨hb2, hqp⟩ := if_none_eq_some_v53 hqp
  obtain ⟨hb3, hqp⟩ := if_none_eq_some_v53 hqp
  simp only [Bool.not_eq_false'] at hb1 hb2 hb3
  have hLt1 : halfDu96 < Nat.sub (Nat.shiftRight tp.logUc96 2) (Nat.shiftRight logPi96N 1) := Nat.blt_eq.mp hb1
  have hLe2 : Nat.div (Nat.shiftLeft (Nat.shiftRight (Nat.mul h96 h96) 96) cert.tShift)
      (Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) 2) ≤ halfAlpha96 := Nat.le_of_ble_eq_true hb2
  have hMaxShift : Nat.add (Nat.mul (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul (Nat.sub (Nat.sub (Nat.shiftRight tp.logUc96 2) (Nat.shiftRight logPi96N 1)) halfDu96) h96) 96) invTwoPi96N) 96)
        (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)))
      (Nat.mul (Nat.shiftRight (Nat.mul (Nat.sub halfAlpha96 (Nat.div (Nat.shiftLeft (Nat.shiftRight (Nat.mul h96 h96) 96) cert.tShift) (Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) 2))) invTwoPi96N) 96)
        (Nat.mul (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)) (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)))) < BIAS_T :=
    Nat.blt_eq.mp hb3
  have hEq := Option.some.inj hqp
  have hTc : qp.tc96 = tp.tc96 := congrArg WindowPhaseQuadPlan.tc96 hEq.symm
  set tcNum := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
  set t0Int := Nat.shiftRight cert.t0Num cert.tShift
  set maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
  set maxDeltaInt := Nat.add (Nat.shiftRight (Nat.mul maxDeltaIdx cert.hNum) cert.tShift) 1
  set mainPos0 := Nat.shiftRight (Nat.mul (Nat.shiftRight tp.tc96 2) tp.logUc96) 96
  set subLin0 := Nat.shiftRight (Nat.mul (Nat.shiftRight tp.tc96 1) onePlusLogPi96N) 96
  set theta0 := Nat.sub (Nat.sub mainPos0 subLin0) tp.tailMag96
  set c0Red96 := Nat.mod theta0 twoPi96N
  set thetaPrime96 := Nat.sub (Nat.shiftRight tp.logUc96 2) (Nat.shiftRight logPi96N 1)
  set c1_96 := Nat.shiftRight (Nat.mul (Nat.sub thetaPrime96 halfDu96) h96) 96
  set h2_96 := Nat.shiftRight (Nat.mul h96 h96) 96
  set thetaQuad96 := Nat.div (Nat.shiftLeft h2_96 cert.tShift) (Nat.shiftLeft tcNum 2)
  set c2_96 := Nat.sub halfAlpha96 thetaQuad96
  set c0T96 := Nat.land (Nat.shiftRight (Nat.mul c0Red96 invTwoPi96N) 96) MASK96
  set c1T96 := Nat.shiftRight (Nat.mul c1_96 invTwoPi96N) 96
  set c2T96 := Nat.shiftRight (Nat.mul c2_96 invTwoPi96N) 96
  have hc0Eq : qp.c0TBias = Nat.add c0T96 BIAS_T := congrArg WindowPhaseQuadPlan.c0TBias hEq.symm
  have hc1Eq : qp.c1T96 = c1T96 := congrArg WindowPhaseQuadPlan.c1T96 hEq.symm
  have hc2Eq : qp.c2T96 = c2T96 := congrArg WindowPhaseQuadPlan.c2T96 hEq.symm
  have herrEq : qp.phaseErr48 = Nat.add tp.thetaErr48 (Nat.add (Nat.div (Nat.shiftLeft (Nat.mul (Nat.mul maxDeltaInt maxDeltaInt) maxDeltaInt) 48) (Nat.mul 12 (Nat.mul t0Int t0Int))) 64) :=
    congrArg WindowPhaseQuadPlan.phaseErr48 hEq.symm
  have ⟨htheta0Le, hc1Le, hCoeff⟩ :=
    buildWindowPhaseQuadPlan_coeff_bounds hValid hShift hDuShift hM1 hcIdx hMLe htp hh96 hhalfDu hLt1 hLe2
  have hc2TLe : c2T96 ≤ 2 ^ 100 := by
    dsimp only [c2T96]; rw [nat_shiftRight_div, nat_mul_eq]
    have hinv : invTwoPi96N ≤ 2 ^ 96 := by unfold invTwoPi96N; decide
    have hc2Le : c2_96 ≤ 2 ^ 100 := (Nat.sub_le _ _).trans hAlphaLe
    calc c2_96 * invTwoPi96N / 2 ^ 96 ≤ 2 ^ 100 * 2 ^ 96 / 2 ^ 96 := Nat.div_le_div_right (Nat.mul_le_mul hc2Le hinv)
      _ = 2 ^ 100 := Nat.mul_div_cancel _ (by positivity)
  refine ⟨hTc, by rw [hc0Eq, nat_add_eq]; exact Nat.le_add_left _ _, hc2Eq ▸ hc2TLe, fun m hm => ?_⟩
  intro dNeg dAbs lin quad turns96 dInt φEx
  have hdAbsLeMax : dAbs ≤ maxDeltaIdx := by
    dsimp only [dAbs, dNeg, maxDeltaIdx]; split_ifs with hlt
    · exact (Nat.sub_le _ _).trans (Nat.le_max_left _ _)
    · have : cert.cIdx ≤ m := Nat.le_of_not_lt (fun h => hlt (Nat.blt_eq.mpr h))
      exact (by rw [nat_sub_eq]; omega : Nat.sub m cert.cIdx ≤ cert.M - 1 - cert.cIdx).trans (Nat.le_max_right _ _)
  have hShiftLt : Nat.add lin quad < BIAS_T := by
    dsimp only [lin, quad]; rw [hc1Eq, hc2Eq]
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ hdAbsLeMax)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul hdAbsLeMax hdAbsLeMax))) hMaxShift
  have hturnsLt : turns96 < 2 ^ 96 := by
    have hm : MASK96 = 2 ^ 96 - 1 := by decide
    dsimp only [turns96]; split_ifs <;> (rw [hm, nat_land_mask]; exact Nat.mod_lt _ (by positivity))
  refine ⟨hShiftLt, hturnsLt, ?_⟩
  -- Express `turns96` mod `2^96` as `c0T96 + c1T96 * dInt - c2T96 * dInt^2 - k1 * 2^96`
  have hdIntEq : (dInt : ℝ) = if dNeg then -(dAbs : ℝ) else (dAbs : ℝ) := by
    dsimp only [dInt, dAbs, dNeg]
    by_cases hlt : m < cert.cIdx
    · simp only [Nat.blt_eq.mpr hlt, ite_true, nat_sub_eq, Nat.cast_sub hlt.le, Int.cast_sub, Int.cast_natCast]; ring
    · have hb : Nat.blt m cert.cIdx = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
      simp only [hb, Bool.false_eq_true, ite_false, nat_sub_eq, Nat.cast_sub (Nat.le_of_not_lt hlt), Int.cast_sub, Int.cast_natCast]
  have hdIntZ : (m : ℤ) - (cert.cIdx : ℤ) = if dNeg then -(dAbs : ℤ) else (dAbs : ℤ) := by
    dsimp only [dAbs, dNeg]
    by_cases hlt : m < cert.cIdx
    · simp only [Nat.blt_eq.mpr hlt, ite_true, nat_sub_eq, Int.ofNat_sub hlt.le]; ring
    · have hb : Nat.blt m cert.cIdx = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
      simp only [hb, Bool.false_eq_true, ite_false, nat_sub_eq, Int.ofNat_sub (Nat.le_of_not_lt hlt)]
  have hModTurns : ∃ k1 : ℤ, (turns96 : ℝ) / Q96R =
      (c0T96 : ℝ) / Q96R + ((c1T96 : ℝ) / Q96R) * dInt - ((c2T96 : ℝ) / Q96R) * dInt ^ 2 - (k1 : ℝ) := by
    have hm : MASK96 = 2 ^ 96 - 1 := by decide
    have hBiasMod : (BIAS_T : ℤ) = (2 ^ 32 : ℤ) * (2 ^ 96 : ℤ) := by unfold BIAS_T; decide
    have hCong : ∃ k1 : ℤ, (turns96 : ℤ) = (c0T96 : ℤ) + (c1T96 : ℤ) * ((m : ℤ) - (cert.cIdx : ℤ)) -
        (c2T96 : ℤ) * ((m : ℤ) - (cert.cIdx : ℤ)) ^ 2 - k1 * (2 ^ 96 : ℤ) := by
      have hdiv : ∀ n : Nat, (Nat.land n MASK96 : ℤ) = (n : ℤ) - ((n / 2 ^ 96 : Nat) : ℤ) * (2 ^ 96 : ℤ) := fun n => by
        rw [hm, nat_land_mask]
        have h := Nat.div_add_mod n (2 ^ 96)
        have hI : (2 ^ 96 : ℤ) * ((n / 2 ^ 96 : Nat) : ℤ) + ((n % 2 ^ 96 : Nat) : ℤ) = (n : ℤ) := by exact_mod_cast h
        linarith
      dsimp only [turns96, lin, quad]
      rw [hc0Eq, hc1Eq, hc2Eq, hdIntZ]
      cases hdn : dNeg
      · simp only [Bool.false_eq_true, ite_false]
        have hle : Nat.mul c2T96 (Nat.mul dAbs dAbs) ≤ Nat.add (Nat.add c0T96 BIAS_T) (Nat.mul c1T96 dAbs) := by
          have := hShiftLt; dsimp only [lin, quad] at this; rw [hc1Eq, hc2Eq] at this
          simp only [nat_add_eq, nat_mul_eq] at this ⊢; omega
        set n := Nat.sub (Nat.add (Nat.add c0T96 BIAS_T) (Nat.mul c1T96 dAbs)) (Nat.mul c2T96 (Nat.mul dAbs dAbs))
        refine ⟨((n / 2 ^ 96 : Nat) : ℤ) - 2 ^ 32, ?_⟩
        rw [hdiv n]
        have hn : (n : ℤ) = (c0T96 : ℤ) + (BIAS_T : ℤ) + (c1T96 : ℤ) * (dAbs : ℤ) - (c2T96 : ℤ) * ((dAbs : ℤ) * (dAbs : ℤ)) := by
          dsimp only [n]; rw [nat_sub_eq, Int.ofNat_sub hle]
          simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul]
        rw [hn, hBiasMod]; ring
      · simp only [ite_true]
        have hle : Nat.add (Nat.mul c1T96 dAbs) (Nat.mul c2T96 (Nat.mul dAbs dAbs)) ≤ Nat.add c0T96 BIAS_T := by
          have := hShiftLt; dsimp only [lin, quad] at this; rw [hc1Eq, hc2Eq] at this
          simp only [nat_add_eq, nat_mul_eq] at this ⊢; omega
        set n := Nat.sub (Nat.add c0T96 BIAS_T) (Nat.add (Nat.mul c1T96 dAbs) (Nat.mul c2T96 (Nat.mul dAbs dAbs)))
        refine ⟨((n / 2 ^ 96 : Nat) : ℤ) - 2 ^ 32, ?_⟩
        rw [hdiv n]
        have hn : (n : ℤ) = (c0T96 : ℤ) + (BIAS_T : ℤ) - ((c1T96 : ℤ) * (dAbs : ℤ) + (c2T96 : ℤ) * ((dAbs : ℤ) * (dAbs : ℤ))) := by
          dsimp only [n]; rw [nat_sub_eq, Int.ofNat_sub hle]
          simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul]
        rw [hn, hBiasMod]; ring
    obtain ⟨k1, hk1⟩ := hCong
    refine ⟨k1, ?_⟩
    have hR : (turns96 : ℝ) = (c0T96 : ℝ) + (c1T96 : ℝ) * dInt - (c2T96 : ℝ) * dInt ^ 2 - (k1 : ℝ) * Q96R := by
      have h := congrArg (Int.cast (R := ℝ)) hk1
      dsimp only [dInt]
      push_cast at h ⊢
      rw [show (2 : ℝ) ^ 96 = (79228162514264337593543950336 : ℝ) by norm_num]
      exact h
    rw [hR]; field_simp [Q96R_pos.ne']
  obtain ⟨k1, hk1⟩ := hModTurns
  set k0 : Nat := theta0 / twoPi96N
  refine ⟨(k0 : ℤ) + k1, ?_⟩
  have hpiLt : Real.pi < 3.15 := Real.pi_lt_d2
  have h2piPos : 0 < 2 * Real.pi := by positivity
  -- Bound `2π * c0T96/Q96R - (theta0/Q96R - 2π k0)`, `2π * c1T96/Q96R - c1_96/Q96R`, `2π * c2T96/Q96R - c2_96/Q96R`:
  have hc0RedErr : |(c0Red96 : ℝ) / Q96R - ((theta0 : ℝ) / Q96R - 2 * Real.pi * (k0 : ℝ))| ≤ 1 / Q48R := by
    have hdm : theta0 = twoPi96N * k0 + c0Red96 := (Nat.div_add_mod theta0 twoPi96N).symm
    have hcast : (c0Red96 : ℝ) / Q96R - ((theta0 : ℝ) / Q96R - 2 * Real.pi * (k0 : ℝ)) =
        -((k0 : ℝ) * ((twoPi96N : ℝ) / Q96R - 2 * Real.pi)) := by
      have hR : (theta0 : ℝ) = (twoPi96N : ℝ) * (k0 : ℝ) + (c0Red96 : ℝ) := by exact_mod_cast hdm
      rw [hR]; ring
    rw [hcast, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg k0)]
    have hk0Le : k0 ≤ 2 ^ 40 := by
      dsimp only [k0]
      have h2pi : 6 * 2 ^ 96 ≤ twoPi96N := by unfold twoPi96N; decide
      calc theta0 / twoPi96N ≤ 2 ^ 137 / (6 * 2 ^ 96) := Nat.div_le_div htheta0Le h2pi (by decide)
        _ ≤ 2 ^ 40 := by decide
    calc (k0 : ℝ) * |(twoPi96N : ℝ) / Q96R - 2 * Real.pi|
        ≤ (2 : ℝ) ^ 40 * (1 / Q96R) := mul_le_mul (by exact_mod_cast hk0Le) verifiedQ96Consts.twoPi (abs_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ 40 / Q96R := by ring
      _ ≤ 1 / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
  have hc0TErr : |2 * Real.pi * ((c0T96 : ℝ) / Q96R) - (c0Red96 : ℝ) / Q96R| ≤ 1 / Q48R := by
    have hlt96 : Nat.shiftRight (Nat.mul c0Red96 invTwoPi96N) 96 < 2 ^ 96 := by
      rw [nat_shiftRight_div, nat_mul_eq]
      have hredLt : c0Red96 < twoPi96N := Nat.mod_lt _ (by unfold twoPi96N; decide)
      have hprod : twoPi96N * invTwoPi96N < 2 ^ 192 := by unfold twoPi96N invTwoPi96N; decide
      exact Nat.div_lt_of_lt_mul ((Nat.mul_lt_mul_of_pos_right hredLt (by unfold invTwoPi96N; decide)).trans (hprod.trans_eq (by decide)))
    have hc0Eq' : c0T96 = Nat.shiftRight (Nat.mul c0Red96 invTwoPi96N) 96 := by
      dsimp only [c0T96]; rw [show MASK96 = 2 ^ 96 - 1 by decide, nat_land_mask, Nat.mod_eq_of_lt hlt96]
    have hs := abs_nat_shiftRight_sub_le (Nat.mul c0Red96 invTwoPi96N) 96
    rw [show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl] at hs
    have hA : |(c0T96 : ℝ) / Q96R - ((c0Red96 : ℝ) / Q96R) * ((invTwoPi96N : ℝ) / Q96R)| ≤ 1 / Q96R := by
      rw [hc0Eq']
      have heq : ((Nat.shiftRight (Nat.mul c0Red96 invTwoPi96N) 96 : Nat) : ℝ) / Q96R - ((c0Red96 : ℝ) / Q96R) * ((invTwoPi96N : ℝ) / Q96R) =
          (((Nat.shiftRight (Nat.mul c0Red96 invTwoPi96N) 96 : Nat) : ℝ) - ((Nat.mul c0Red96 invTwoPi96N : Nat) : ℝ) / Q96R) / Q96R := by
        rw [nat_mul_eq, Nat.cast_mul]; ring
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs Q96R_pos.le
    have hredLe7 : (c0Red96 : ℝ) / Q96R ≤ 7 := by
      have h1 : c0Red96 ≤ 7 * 2 ^ 96 := (Nat.mod_lt _ (by unfold twoPi96N; decide)).le.trans (by unfold twoPi96N; decide)
      rw [div_le_iff₀ Q96R_pos]; unfold Q96R; exact_mod_cast h1
    have hB : |((c0Red96 : ℝ) / Q96R) * ((invTwoPi96N : ℝ) / Q96R) - ((c0Red96 : ℝ) / Q96R) * (2 * Real.pi)⁻¹| ≤ 7 / Q96R := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le)]
      calc _ ≤ 7 * (1 / Q96R) := mul_le_mul hredLe7 verifiedQ96Consts.invTwoPi (abs_nonneg _) (by norm_num)
        _ = 7 / Q96R := by ring
    have hAB : |(c0T96 : ℝ) / Q96R - ((c0Red96 : ℝ) / Q96R) * (2 * Real.pi)⁻¹| ≤ 8 / Q96R :=
      (abs_sub_le ((c0T96 : ℝ) / Q96R) (((c0Red96 : ℝ) / Q96R) * ((invTwoPi96N : ℝ) / Q96R)) (((c0Red96 : ℝ) / Q96R) * (2 * Real.pi)⁻¹)).trans (by linarith only [hA, hB])
    have heq : 2 * Real.pi * ((c0T96 : ℝ) / Q96R) - (c0Red96 : ℝ) / Q96R =
        (2 * Real.pi) * ((c0T96 : ℝ) / Q96R - ((c0Red96 : ℝ) / Q96R) * (2 * Real.pi)⁻¹) := by field_simp [h2piPos.ne']
    rw [heq, abs_mul, abs_of_pos h2piPos]
    calc _ ≤ (2 * 3.15) * (8 / Q96R) := mul_le_mul (by linarith only [hpiLt]) hAB (abs_nonneg _) (by norm_num)
      _ = (2 * 3.15 * 8) / Q96R := by ring
      _ ≤ 1 / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
  have hc1TErr : |(2 * Real.pi * ((c1T96 : ℝ) / Q96R) - (c1_96 : ℝ) / Q96R) * dInt| ≤ 2 / Q48R := by
    have hs := abs_nat_shiftRight_sub_le (Nat.mul c1_96 invTwoPi96N) 96
    rw [show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl] at hs
    have hA : |(c1T96 : ℝ) / Q96R - ((c1_96 : ℝ) / Q96R) * ((invTwoPi96N : ℝ) / Q96R)| ≤ 1 / Q96R := by
      have heq : (c1T96 : ℝ) / Q96R - ((c1_96 : ℝ) / Q96R) * ((invTwoPi96N : ℝ) / Q96R) =
          ((c1T96 : ℝ) - ((Nat.mul c1_96 invTwoPi96N : Nat) : ℝ) / Q96R) / Q96R := by rw [nat_mul_eq, Nat.cast_mul]; ring
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs Q96R_pos.le
    have hTP := buildWindowThetaPlan_spec hValid hShift hM1 hcIdx htp
    have hh96R : (h96 : ℝ) / Q96R = hR cert := by
      rw [hh96]; unfold hR Q96R; rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : ((2 ^ 96 : Nat) : ℝ) = ((2 ^ cert.tShift : Nat) : ℝ) * (2 : ℝ) ^ (96 - cert.tShift) := by
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, show cert.tShift + (96 - cert.tShift) = 96 by clear * - hShift; omega]
      rw [hpow, mul_div_mul_right _ _ (by positivity)]
    have hdAbs65k : |dInt| ≤ 65536 := by
      have h1 : |dInt| = (dAbs : ℝ) := by rw [hdIntEq]; split_ifs <;> simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) dAbs)]
      rw [h1]; exact_mod_cast hdAbsLeMax.trans (show maxDeltaIdx ≤ 65536 by dsimp only [maxDeltaIdx]; rw [nat_sub_eq, nat_sub_eq]; omega)
    have hδLe : |dInt| * ((c1_96 : ℝ) / Q96R) ≤ 30 * 40000000000 := by
      have hc1R : (c1_96 : ℝ) / Q96R ≤ 30 * hR cert := by
        rw [← hh96R]
        have h1 : (c1_96 : ℝ) ≤ ((30 * h96 : Nat) : ℝ) := Nat.cast_le.mpr hc1Le
        rw [Nat.cast_mul, show ((30 : Nat) : ℝ) = 30 from Nat.cast_ofNat] at h1
        exact (div_le_div_of_nonneg_right h1 Q96R_pos.le).trans_eq (mul_div_assoc _ _ _)
      have hdh : |dInt| * hR cert ≤ 40000000000 := by
        have hhNonneg : 0 ≤ hR cert := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have h1 : |gridPoint cert m - tCenter cert| = |dInt| * hR cert := by
          rw [gridPoint_eq_tCenter_add cert m, add_sub_cancel_left, abs_mul, abs_of_nonneg hhNonneg]
        rw [← h1]
        have h0 := hTP.ht0Ge100
        have hm0 : gridPoint cert 0 ≤ gridPoint cert m := gridPoint_mono cert (Nat.zero_le m)
        have hc0 : gridPoint cert 0 ≤ tCenter cert := gridPoint_mono cert (Nat.zero_le cert.cIdx)
        have hmE : gridPoint cert m ≤ 40000000000 := (gridPoint_mono cert (Nat.le_sub_one_of_lt hm)).trans hTP.htEndLe
        have hcE : tCenter cert ≤ 40000000000 := (gridPoint_mono cert (Nat.le_sub_one_of_lt hcIdx)).trans hTP.htEndLe
        rw [abs_le]; constructor <;> linarith only [h0, hm0, hc0, hmE, hcE]
      calc |dInt| * ((c1_96 : ℝ) / Q96R) ≤ |dInt| * (30 * hR cert) := mul_le_mul_of_nonneg_left hc1R (abs_nonneg _)
        _ = 30 * (|dInt| * hR cert) := by ring
        _ ≤ 30 * 40000000000 := by linarith only [hdh]
    have heq : (2 * Real.pi * ((c1T96 : ℝ) / Q96R) - (c1_96 : ℝ) / Q96R) * dInt =
        (2 * Real.pi) * (((c1T96 : ℝ) / Q96R - ((c1_96 : ℝ) / Q96R) * ((invTwoPi96N : ℝ) / Q96R)) * dInt +
          (((invTwoPi96N : ℝ) / Q96R - (2 * Real.pi)⁻¹) * (((c1_96 : ℝ) / Q96R) * dInt))) := by field_simp [h2piPos.ne']; ring
    rw [heq, abs_mul, abs_of_pos h2piPos]
    have h1 : |((c1T96 : ℝ) / Q96R - ((c1_96 : ℝ) / Q96R) * ((invTwoPi96N : ℝ) / Q96R)) * dInt| ≤ 65536 / Q96R := by
      rw [abs_mul]; calc _ ≤ (1 / Q96R) * 65536 := mul_le_mul hA hdAbs65k (abs_nonneg _) (div_nonneg zero_le_one Q96R_pos.le)
        _ = 65536 / Q96R := by ring
    have h2 : |((invTwoPi96N : ℝ) / Q96R - (2 * Real.pi)⁻¹) * (((c1_96 : ℝ) / Q96R) * dInt)| ≤ (30 * 40000000000) / Q96R := by
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le), mul_comm ((c1_96 : ℝ) / Q96R)]
      calc _ ≤ (1 / Q96R) * (30 * 40000000000) := mul_le_mul verifiedQ96Consts.invTwoPi hδLe
            (mul_nonneg (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le)) (div_nonneg zero_le_one Q96R_pos.le)
        _ = (30 * 40000000000) / Q96R := by ring
    calc _ ≤ (2 * 3.15) * (65536 / Q96R + (30 * 40000000000) / Q96R) :=
          mul_le_mul (by linarith only [hpiLt]) ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _) (by norm_num)
      _ = (2 * 3.15 * (65536 + 30 * 40000000000)) / Q96R := by ring
      _ ≤ 2 / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
  have hc2TErr : |(2 * Real.pi * ((c2T96 : ℝ) / Q96R) - (c2_96 : ℝ) / Q96R) * dInt ^ 2| ≤ 2 / Q48R := by
    have hs := abs_nat_shiftRight_sub_le (Nat.mul c2_96 invTwoPi96N) 96
    rw [show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl] at hs
    have hA : |(c2T96 : ℝ) / Q96R - ((c2_96 : ℝ) / Q96R) * ((invTwoPi96N : ℝ) / Q96R)| ≤ 1 / Q96R := by
      have heq : (c2T96 : ℝ) / Q96R - ((c2_96 : ℝ) / Q96R) * ((invTwoPi96N : ℝ) / Q96R) =
          ((c2T96 : ℝ) - ((Nat.mul c2_96 invTwoPi96N : Nat) : ℝ) / Q96R) / Q96R := by rw [nat_mul_eq, Nat.cast_mul]; ring
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs Q96R_pos.le
    have hdSq65k : dInt ^ 2 ≤ 65536 ^ 2 := by
      have h1 : |dInt| = (dAbs : ℝ) := by rw [hdIntEq]; split_ifs <;> simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) dAbs)]
      rw [← sq_abs, h1]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdAbsLeMax.trans (show maxDeltaIdx ≤ 65536 by dsimp only [maxDeltaIdx]; rw [nat_sub_eq, nat_sub_eq]; omega)) 2
    have hc2Le16 : (c2_96 : ℝ) / Q96R ≤ 16 := by
      have hc2Le : c2_96 ≤ 2 ^ 100 := (Nat.sub_le _ _).trans hAlphaLe
      rw [div_le_iff₀ Q96R_pos, Q96R_eq_pow96]
      calc (c2_96 : ℝ) ≤ ((2 ^ 100 : Nat) : ℝ) := Nat.cast_le.mpr hc2Le
        _ = 16 * (2 : ℝ) ^ 96 := by rw [Nat.cast_pow, Nat.cast_ofNat]; norm_num
    have heq : (2 * Real.pi * ((c2T96 : ℝ) / Q96R) - (c2_96 : ℝ) / Q96R) * dInt ^ 2 =
        (2 * Real.pi) * (((c2T96 : ℝ) / Q96R - ((c2_96 : ℝ) / Q96R) * ((invTwoPi96N : ℝ) / Q96R)) * dInt ^ 2 +
          (((invTwoPi96N : ℝ) / Q96R - (2 * Real.pi)⁻¹) * (((c2_96 : ℝ) / Q96R) * dInt ^ 2))) := by field_simp [h2piPos.ne']; ring
    rw [heq, abs_mul, abs_of_pos h2piPos]
    have h1 : |((c2T96 : ℝ) / Q96R - ((c2_96 : ℝ) / Q96R) * ((invTwoPi96N : ℝ) / Q96R)) * dInt ^ 2| ≤ 65536 ^ 2 / Q96R := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg dInt)]
      calc _ ≤ (1 / Q96R) * 65536 ^ 2 := mul_le_mul hA hdSq65k (sq_nonneg _) (div_nonneg zero_le_one Q96R_pos.le)
        _ = 65536 ^ 2 / Q96R := by ring
    have h2 : |((invTwoPi96N : ℝ) / Q96R - (2 * Real.pi)⁻¹) * (((c2_96 : ℝ) / Q96R) * dInt ^ 2)| ≤ (16 * 65536 ^ 2) / Q96R := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le) (sq_nonneg _))]
      calc _ ≤ (1 / Q96R) * (16 * 65536 ^ 2) := mul_le_mul verifiedQ96Consts.invTwoPi
            (mul_le_mul hc2Le16 hdSq65k (sq_nonneg _) (by norm_num))
            (mul_nonneg (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le) (sq_nonneg _)) (div_nonneg zero_le_one Q96R_pos.le)
        _ = (16 * 65536 ^ 2) / Q96R := by ring
    calc _ ≤ (2 * 3.15) * (65536 ^ 2 / Q96R + (16 * 65536 ^ 2) / Q96R) :=
          mul_le_mul (by linarith only [hpiLt]) ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _) (by norm_num)
      _ = (2 * 3.15 * 17 * 65536 ^ 2) / Q96R := by ring
      _ ≤ 2 / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
  -- Final assembly!
  have hFinalSp : 2 * Real.pi * ((turns96 : ℝ) / Q96R) - (φEx - 2 * Real.pi * (((k0 : ℤ) + k1 : ℤ) : ℝ)) =
      (2 * Real.pi * ((c0T96 : ℝ) / Q96R) - (c0Red96 : ℝ) / Q96R) +
      ((c0Red96 : ℝ) / Q96R - ((theta0 : ℝ) / Q96R - 2 * Real.pi * (k0 : ℝ))) +
      ((2 * Real.pi * ((c1T96 : ℝ) / Q96R) - (c1_96 : ℝ) / Q96R) * dInt) -
      ((2 * Real.pi * ((c2T96 : ℝ) / Q96R) - (c2_96 : ℝ) / Q96R) * dInt ^ 2) +
      (((theta0 : ℝ) / Q96R + ((c1_96 : ℝ) / Q96R) * dInt - ((c2_96 : ℝ) / Q96R) * dInt ^ 2) - φEx) := by
    rw [hk1]; push_cast; ring
  rw [hFinalSp, herrEq]
  have hErrSplit : ((Nat.add tp.thetaErr48 (Nat.add (Nat.div (Nat.shiftLeft (Nat.mul (Nat.mul maxDeltaInt maxDeltaInt) maxDeltaInt) 48) (Nat.mul 12 (Nat.mul t0Int t0Int))) 64) : Nat) : ℝ) / Q48R =
      (tp.thetaErr48 : ℝ) / Q48R + ((Nat.div (Nat.shiftLeft (Nat.mul (Nat.mul maxDeltaInt maxDeltaInt) maxDeltaInt) 48) (Nat.mul 12 (Nat.mul t0Int t0Int)) : Nat) : ℝ) / Q48R + 64 / Q48R := by
    simp only [nat_add_eq, Nat.cast_add, add_div, show ((64 : Nat) : ℝ) = 64 from Nat.cast_ofNat]; ring
  rw [hErrSplit]
  have hCm := hCoeff m hm
  dsimp only at hCm
  change |((theta0 : ℝ) / Q96R + ((c1_96 : ℝ) / Q96R) * dInt - ((c2_96 : ℝ) / Q96R) * dInt ^ 2) - φEx| ≤
      (tp.thetaErr48 : ℝ) / Q48R +
      ((Nat.div (Nat.shiftLeft (Nat.mul (Nat.mul maxDeltaInt maxDeltaInt) maxDeltaInt) 48) (Nat.mul 12 (Nat.mul t0Int t0Int)) : Nat) : ℝ) / Q48R +
      16 / Q48R at hCm
  refine ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)).trans ?_
  have hq42 : (1 : ℝ) / Q48R + 1 / Q48R + 2 / Q48R + 2 / Q48R + 16 / Q48R ≤ 64 / Q48R := by
    rw [← add_div, ← add_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
  linarith only [hc0TErr, hc0RedErr, hc1TErr, hc2TErr, hCm, hq42]

/-! ### 4. Packed `256`-Slot MegaLeaf Vector Engine (`decodeOrder256_132`, `combineDecoded7_132`, `foldLinear256`, `buildRawPack256`) -/

/-- Extract the `j`-th `W`-bit slot `(v / 2^(W*j)) % 2^W` of a bit-packed `Nat` vector. -/
private def getSlot (W j v : Nat) : Nat :=
  (v / 2 ^ (W * j)) % 2 ^ W

private theorem getSlot_lt (W j v : Nat) : getSlot W j v < 2 ^ W :=
  Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))

private theorem testBit_getSlot (W j v k : Nat) :
    (getSlot W j v).testBit k = (decide (k < W) && v.testBit (W * j + k)) := by
  unfold getSlot
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]

private theorem getSlot_eq_zero_of_lt {W j v : Nat} (h : v < 2 ^ (W * j)) : getSlot W j v = 0 := by
  unfold getSlot; rw [Nat.div_eq_of_lt h, Nat.zero_mod]

private theorem mod_pow_slot_succ (W k v : Nat) :
    v % 2 ^ (W * (k + 1)) = v % 2 ^ (W * k) + getSlot W k v * 2 ^ (W * k) := by
  unfold getSlot
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mod_mul, Nat.mul_comm (2 ^ (W * k))]

private theorem getSlot_add_mod_lt {W a b : Nat} (h : ∀ j, getSlot W j a + getSlot W j b < 2 ^ W) :
    ∀ k, a % 2 ^ (W * k) + b % 2 ^ (W * k) < 2 ^ (W * k)
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    have ih := getSlot_add_mod_lt h k
    have hk := h k
    rw [mod_pow_slot_succ, mod_pow_slot_succ]
    have hpow : 2 ^ (W * (k + 1)) = 2 ^ W * 2 ^ (W * k) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    have hpos : 0 < 2 ^ (W * k) := Nat.pow_pos (by decide)
    have h1 : getSlot W k a + getSlot W k b + 1 ≤ 2 ^ W := hk
    have h2 : (getSlot W k a + getSlot W k b + 1) * 2 ^ (W * k) ≤ 2 ^ (W * (k + 1)) := by
      rw [hpow]; exact Nat.mul_le_mul_right _ h1
    have h3 : (a % 2 ^ (W * k) + getSlot W k a * 2 ^ (W * k)) +
        (b % 2 ^ (W * k) + getSlot W k b * 2 ^ (W * k)) =
        (a % 2 ^ (W * k) + b % 2 ^ (W * k)) + (getSlot W k a + getSlot W k b) * 2 ^ (W * k) := by ring
    rw [h3]
    calc (a % 2 ^ (W * k) + b % 2 ^ (W * k)) + (getSlot W k a + getSlot W k b) * 2 ^ (W * k)
        < 2 ^ (W * k) + (getSlot W k a + getSlot W k b) * 2 ^ (W * k) := Nat.add_lt_add_right ih _
      _ = (getSlot W k a + getSlot W k b + 1) * 2 ^ (W * k) := by ring
      _ ≤ 2 ^ (W * (k + 1)) := h2

private theorem getSlot_add {W a b : Nat} (h : ∀ j, getSlot W j a + getSlot W j b < 2 ^ W) (j : Nat) :
    getSlot W j (Nat.add a b) = getSlot W j a + getSlot W j b := by
  have hlt := getSlot_add_mod_lt h j
  set P := 2 ^ (W * j)
  have hP : 0 < P := Nat.pow_pos (by decide)
  have hdiv : (a + b) / P = a / P + b / P := by
    have h1 : a + b = (a % P + b % P) + (a / P + b / P) * P := by
      have ha := Nat.div_add_mod a P; have hb := Nat.div_add_mod b P
      calc a + b = (P * (a / P) + a % P) + (P * (b / P) + b % P) := by rw [ha, hb]
        _ = (a % P + b % P) + (a / P + b / P) * P := by ring
    conv_lhs => rw [h1]
    rw [Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hlt, Nat.zero_add]
  unfold getSlot; rw [nat_add_eq]
  change ((a + b) / P) % 2 ^ W = (a / P) % 2 ^ W + (b / P) % 2 ^ W
  rw [hdiv, Nat.add_mod]; exact Nat.mod_eq_of_lt (h j)

private theorem getSlot_sub_mod_le {W a b : Nat} (h : ∀ j, getSlot W j b ≤ getSlot W j a) :
    ∀ k, b % 2 ^ (W * k) ≤ a % 2 ^ (W * k)
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    have ih := getSlot_sub_mod_le h k
    rw [mod_pow_slot_succ, mod_pow_slot_succ]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ (h k))

private theorem getSlot_sub_le {W a b : Nat} (hW : 0 < W) (h : ∀ j, getSlot W j b ≤ getSlot W j a) :
    b ≤ a := by
  set k := a + b + 1
  have hk : k ≤ W * k := Nat.le_mul_of_pos_left k hW
  have ha : a < 2 ^ (W * k) := lt_of_lt_of_le (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.pow_le_pow_right (by decide) hk)
  have hb : b < 2 ^ (W * k) := lt_of_lt_of_le (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.pow_le_pow_right (by decide) hk)
  have hle := getSlot_sub_mod_le h k
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hle

private theorem getSlot_sub {W a b : Nat} (hW : 0 < W) (h : ∀ j, getSlot W j b ≤ getSlot W j a) (j : Nat) :
    getSlot W j (Nat.sub a b) = getSlot W j a - getSlot W j b := by
  have hba : b ≤ a := getSlot_sub_le hW h
  have hmodLe := getSlot_sub_mod_le h j
  set P := 2 ^ (W * j)
  have hP : 0 < P := Nat.pow_pos (by decide)
  have hdiv : (a - b) / P = a / P - b / P := by
    have ha := Nat.div_add_mod a P; have hb := Nat.div_add_mod b P
    rw [Nat.mul_comm P] at ha hb
    have hbd : b / P ≤ a / P := Nat.div_le_div_right hba
    have hremLt : a % P - b % P < P := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt a hP)
    have h1 : a - b = (a % P - b % P) + (a / P - b / P) * P := by
      have hmul : (a / P - b / P) * P = a / P * P - b / P * P := Nat.sub_mul _ _ _
      have hle2 : b / P * P ≤ a / P * P := Nat.mul_le_mul_right P hbd
      omega
    conv_lhs => rw [h1]
    rw [Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hremLt, Nat.zero_add]
  unfold getSlot; rw [nat_sub_eq]
  change ((a - b) / P) % 2 ^ W = (a / P) % 2 ^ W - (b / P) % 2 ^ W
  rw [hdiv]
  have hbd : b / P ≤ a / P := Nat.div_le_div_right hba
  have hj : (b / P) % 2 ^ W ≤ (a / P) % 2 ^ W := h j
  have hQ : 0 < 2 ^ W := Nat.pow_pos (by decide)
  have h1 := Nat.div_add_mod (a / P) (2 ^ W)
  have h2 := Nat.div_add_mod (b / P) (2 ^ W)
  have hlt1 : (a / P) % 2 ^ W < 2 ^ W := Nat.mod_lt _ hQ
  have hqLe : (b / P) / 2 ^ W ≤ (a / P) / 2 ^ W := Nat.div_le_div_right hbd
  have hsubEq : a / P - b / P = 2 ^ W * ((a / P) / 2 ^ W - (b / P) / 2 ^ W) + ((a / P) % 2 ^ W - (b / P) % 2 ^ W) := by
    have hm : 2 ^ W * ((a / P) / 2 ^ W - (b / P) / 2 ^ W) = 2 ^ W * ((a / P) / 2 ^ W) - 2 ^ W * ((b / P) / 2 ^ W) :=
      Nat.mul_sub _ _ _
    have hmle : 2 ^ W * ((b / P) / 2 ^ W) ≤ 2 ^ W * ((a / P) / 2 ^ W) := Nat.mul_le_mul_left _ hqLe
    omega
  rw [hsubEq, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hlt1)]

private theorem getSlot_mul_mod_lt {W a c : Nat} (h : ∀ j, getSlot W j a * c < 2 ^ W) :
    ∀ k, (a % 2 ^ (W * k)) * c < 2 ^ (W * k)
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    have ih := getSlot_mul_mod_lt h k
    have hk := h k
    rw [mod_pow_slot_succ, Nat.add_mul]
    have hpow : 2 ^ (W * (k + 1)) = 2 ^ W * 2 ^ (W * k) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    have h1 : getSlot W k a * c + 1 ≤ 2 ^ W := hk
    have h2 : (getSlot W k a * c + 1) * 2 ^ (W * k) ≤ 2 ^ (W * (k + 1)) := by
      rw [hpow]; exact Nat.mul_le_mul_right _ h1
    have h3 : getSlot W k a * 2 ^ (W * k) * c = (getSlot W k a * c) * 2 ^ (W * k) := by ring
    rw [h3]
    calc (a % 2 ^ (W * k)) * c + (getSlot W k a * c) * 2 ^ (W * k)
        < 2 ^ (W * k) + (getSlot W k a * c) * 2 ^ (W * k) := Nat.add_lt_add_right ih _
      _ = (getSlot W k a * c + 1) * 2 ^ (W * k) := by ring
      _ ≤ 2 ^ (W * (k + 1)) := h2

private theorem getSlot_mul_const {W a c : Nat} (h : ∀ j, getSlot W j a * c < 2 ^ W) (j : Nat) :
    getSlot W j (Nat.mul a c) = getSlot W j a * c := by
  have hlt := getSlot_mul_mod_lt h j
  set P := 2 ^ (W * j)
  have hP : 0 < P := Nat.pow_pos (by decide)
  have hdiv : (a * c) / P = (a / P) * c := by
    have ha := Nat.div_add_mod a P
    have h1 : a * c = (a % P) * c + (a / P * c) * P := by
      calc a * c = (P * (a / P) + a % P) * c := by rw [ha]
        _ = (a % P) * c + (a / P * c) * P := by ring
    conv_lhs => rw [h1]
    rw [Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hlt, Nat.zero_add]
  unfold getSlot; rw [nat_mul_eq]
  change ((a * c) / P) % 2 ^ W = (a / P) % 2 ^ W * c
  rw [hdiv]
  have hmod : (a / P * c) % 2 ^ W = ((a / P) % 2 ^ W * c) % 2 ^ W := by
    conv_lhs => rw [Nat.mul_mod]
    conv_rhs => rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (dvd_refl _)]
  rw [hmod]; exact Nat.mod_eq_of_lt (h j)

private theorem getSlot_shiftLeft {W a s : Nat} (h : ∀ j, getSlot W j a * 2 ^ s < 2 ^ W) (j : Nat) :
    getSlot W j (Nat.shiftLeft a s) = getSlot W j a * 2 ^ s := by
  rw [nat_shiftLeft_mul]; exact getSlot_mul_const h j

private theorem getSlot_land (W j a b : Nat) :
    getSlot W j (Nat.land a b) = Nat.land (getSlot W j a) (getSlot W j b) := by
  apply Nat.eq_of_testBit_eq; intro k
  change (getSlot W j (a &&& b)).testBit k = ((getSlot W j a) &&& (getSlot W j b)).testBit k
  rw [Nat.testBit_and, testBit_getSlot, testBit_getSlot, testBit_getSlot, Nat.testBit_and]
  cases decide (k < W) <;> simp

private theorem getSlot_shiftRight_land_mask {W k m N v mask : Nat} (hkm : k + m ≤ W)
    (hmask : ∀ j, getSlot W j mask = if j < N then 2 ^ m - 1 else 0) (j : Nat) :
    getSlot W j (Nat.land (Nat.shiftRight v k) mask) =
      if j < N then (getSlot W j v / 2 ^ k) % 2 ^ m else 0 := by
  rw [getSlot_land, hmask j]
  split_ifs with hj
  · apply Nat.eq_of_testBit_eq; intro t
    change ((getSlot W j (v >>> k)) &&& (2 ^ m - 1)).testBit t = ((getSlot W j v / 2 ^ k) % 2 ^ m).testBit t
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, testBit_getSlot, Nat.testBit_shiftRight,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, testBit_getSlot]
    by_cases ht : t < m
    · have h1 : t < W := by omega
      have h2 : t + k < W := by omega
      have h3 : k + (W * j + t) = W * j + (t + k) := by omega
      simp only [ht, h1, h2, h3, decide_true, Bool.true_and, Bool.and_true]
    · simp only [ht, decide_false, Bool.false_and, Bool.and_false]
  · change getSlot W j (v >>> k) &&& 0 = 0; simp

private theorem getSlot_nested {W P q r v : Nat} (hr : r < P) :
    getSlot W (P * q + r) v = getSlot W r (getSlot (P * W) q v) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_getSlot, testBit_getSlot, testBit_getSlot]
  by_cases hk : k < W
  · have hlt : W * r + k < P * W := by
      have : r + 1 ≤ P := hr
      calc W * r + k < W * r + W := Nat.add_lt_add_left hk _
        _ = (r + 1) * W := by ring
        _ ≤ P * W := Nat.mul_le_mul_right W this
    have heq : P * W * q + (W * r + k) = W * (P * q + r) + k := by ring
    simp [hk, hlt, heq]
  · simp [hk]

private theorem getSlot_264_to_132 (j v : Nat) :
    getSlot 132 (2 * j) v = getSlot 264 j v % 2 ^ 132 ∧
    getSlot 132 (2 * j + 1) v = getSlot 264 j v / 2 ^ 132 := by
  have h0 := getSlot_nested (W := 132) (P := 2) (q := j) (r := 0) (v := v) (by decide)
  have h1 := getSlot_nested (W := 132) (P := 2) (q := j) (r := 1) (v := v) (by decide)
  refine ⟨?_, ?_⟩
  · simpa [getSlot] using h0
  · have hlt : getSlot 264 j v / 2 ^ 132 < 2 ^ 132 :=
      Nat.div_lt_of_lt_mul ((getSlot_lt 264 j v).trans_eq (by decide : 2 ^ 264 = 2 ^ 132 * 2 ^ 132))
    rw [← Nat.mod_eq_of_lt hlt]
    simpa only [getSlot, Nat.mul_one, show 2 * 132 = 264 by decide] using h1

private theorem getSlot_geom_ones {W N : Nat} (hW : 0 < W) (j : Nat) :
    getSlot W j ((2 ^ (N * W) - 1) / (2 ^ W - 1)) = if j < N then 1 else 0 := by
  have hW2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hW
  have hpos : 0 < 2 ^ W - 1 := by omega
  have hsum : (2 ^ (N * W) - 1) / (2 ^ W - 1) = ∑ i ∈ range N, (2 ^ W) ^ i := by
    have htele : ∀ n, (2 ^ W - 1) * ∑ i ∈ range n, (2 ^ W) ^ i = (2 ^ W) ^ n - 1 := by
      intro n; induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_sub_right_distrib, one_mul, pow_succ']
        have h1 : 1 ≤ (2 ^ W) ^ k := Nat.one_le_pow k (2 ^ W) (by omega)
        have h2 : (2 ^ W) ^ k ≤ 2 ^ W * (2 ^ W) ^ k := Nat.le_mul_of_pos_left _ (by omega)
        omega
    have hpow : 2 ^ (N * W) = (2 ^ W) ^ N := by rw [mul_comm, pow_mul]
    rw [hpow, ← htele N, Nat.mul_div_cancel_left _ hpos]
  rw [hsum]
  have hrec : ∀ n k, getSlot W k (∑ i ∈ range n, (2 ^ W) ^ i) = if k < n then 1 else 0 := by
    intro n; induction n with
    | zero => intro k; simp [getSlot]
    | succ m ih =>
      intro k
      rw [Finset.sum_range_succ]
      have hterm : ∀ t, getSlot W t ((2 ^ W) ^ m) = if t = m then 1 else 0 := by
        intro t; unfold getSlot
        rw [← pow_mul]
        by_cases ht : t = m
        · subst ht; rw [Nat.div_self (Nat.pow_pos (by decide)), Nat.mod_eq_of_lt (by omega)]; simp
        · simp only [ht, ↓reduceIte]
          rcases lt_or_gt_of_ne ht with hlt | hgt
          · have hsplit : W * m = W * t + W * (m - t) := by rw [← Nat.mul_add]; congr 1; omega
            rw [hsplit, Nat.pow_add, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
            have hfac : W * (m - t) = W + W * (m - t - 1) := by
              have : 1 ≤ m - t := by omega
              calc W * (m - t) = W * (1 + (m - t - 1)) := by congr 1; omega
                _ = W + W * (m - t - 1) := by rw [Nat.mul_add, Nat.mul_one]
            rw [hfac, Nat.pow_add, Nat.mul_mod_right]
          · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left hgt hW)), Nat.zero_mod]
      have hadd := getSlot_add (W := W) (a := ∑ i ∈ range m, (2 ^ W) ^ i) (b := (2 ^ W) ^ m) (fun t => by
        rw [ih t, hterm t]; split_ifs <;> omega) k
      rw [nat_add_eq] at hadd; rw [hadd, ih k, hterm k]
      by_cases hk : k < m
      · have hne : k ≠ m := ne_of_lt hk
        have hk1 : k < m + 1 := by omega
        simp [hk, hne, hk1]
      · by_cases heq : k = m
        · subst heq; simp
        · have hk1 : ¬(k < m + 1) := by omega
          simp [hk, heq, hk1]
  exact hrec N j

private theorem getSlot_ONES256_264 (j : Nat) :
    getSlot 264 j ONES256_264 = if j < 256 then 1 else 0 := by
  unfold ONES256_264 POW256_264_M1
  have h1 : Nat.sub (Nat.shiftLeft 1 (Nat.mul 256 KRON_SLOT)) 1 = 2 ^ (256 * 264) - 1 := by
    rw [nat_sub_eq, nat_shiftLeft_mul, one_mul, nat_mul_eq]
  have h2 : KRON_MASK264 = 2 ^ 264 - 1 := by unfold KRON_MASK264; norm_num
  change getSlot 264 j (Nat.sub (Nat.shiftLeft 1 (Nat.mul 256 KRON_SLOT)) 1 / KRON_MASK264) = _
  rw [h1, h2]
  exact getSlot_geom_ones (W := 264) (N := 256) (by decide) j

private theorem getSlot_ONES512_132 (j : Nat) :
    getSlot 132 j ONES512_132 = if j < 512 then 1 else 0 := by
  unfold ONES512_132
  have h1 : Nat.sub (Nat.shiftLeft 1 (Nat.mul 512 132)) 1 = 2 ^ (512 * 132) - 1 := by
    rw [nat_sub_eq, nat_shiftLeft_mul, one_mul, nat_mul_eq]
  have h2 : Nat.sub (Nat.shiftLeft 1 132) 1 = 2 ^ 132 - 1 := by
    rw [nat_sub_eq, nat_shiftLeft_mul, one_mul]
  change getSlot 132 j (Nat.sub (Nat.shiftLeft 1 (Nat.mul 512 132)) 1 / Nat.sub (Nat.shiftLeft 1 132) 1) = _
  rw [h1, h2]
  exact getSlot_geom_ones (W := 132) (N := 512) (by decide) j

private theorem getSlot_constVec256 {c : Nat} (hc : c < 2 ^ 264) (j : Nat) :
    getSlot 264 j (Nat.mul ONES256_264 c) = if j < 256 then c else 0 := by
  rw [getSlot_mul_const (fun t => by
    rw [getSlot_ONES256_264]
    split_ifs
    · simpa only [one_mul] using hc
    · simp only [zero_mul]; exact Nat.pow_pos (by decide : 0 < 2)), getSlot_ONES256_264]
  split_ifs <;> simp

private theorem getSlot_constVec512 {c : Nat} (hc : c < 2 ^ 132) (j : Nat) :
    getSlot 132 j (Nat.mul ONES512_132 c) = if j < 512 then c else 0 := by
  rw [getSlot_mul_const (fun t => by
    rw [getSlot_ONES512_132]
    split_ifs
    · simpa only [one_mul] using hc
    · simp only [zero_mul]; exact Nat.pow_pos (by decide : 0 < 2)), getSlot_ONES512_132]
  split_ifs <;> simp

private theorem getSlot_MASK88_256 (j : Nat) :
    getSlot 264 j MASK88_256 = if j < 256 then 2 ^ 88 - 1 else 0 := by
  unfold MASK88_256
  rw [show KRON_MASK88 = 2 ^ 88 - 1 by unfold KRON_MASK88; norm_num]
  exact getSlot_constVec256 (by decide) j

private theorem getSlot_MASK84_132_256 (j : Nat) :
    getSlot 132 j MASK84_132_256 = if j < 512 then 2 ^ 84 - 1 else 0 := by
  unfold MASK84_132_256
  rw [show Nat.sub (Nat.shiftLeft 1 84) 1 = 2 ^ 84 - 1 by decide]
  exact getSlot_constVec512 (by decide) j

private theorem getSlot_BIAS4_132_256 (j : Nat) :
    getSlot 132 j BIAS4_132_256 = if j < 512 then 4 * BIAS_80 else 0 := by
  unfold BIAS4_132_256
  exact getSlot_constVec512 (by unfold BIAS_80; decide) j

private theorem getSlot_MASK64_264_256 (j : Nat) :
    getSlot 264 j MASK64_264_256 = if j < 256 then 2 ^ 64 - 1 else 0 := by
  unfold MASK64_264_256
  rw [show MASK64 = 2 ^ 64 - 1 by decide]
  exact getSlot_constVec256 (by decide) j

private theorem getSlot_MASK96_256 (j : Nat) :
    getSlot 264 j MASK96_256 = if j < 256 then 2 ^ 96 - 1 else 0 := by
  unfold MASK96_256
  rw [show MASK96 = 2 ^ 96 - 1 by decide]
  exact getSlot_constVec256 (by decide) j

private theorem getSlot_BIAS256_F0_VEC (j : Nat) :
    getSlot 264 j BIAS256_F0_VEC = if j < 256 then 256 * BIAS_F0 else 0 := by
  unfold BIAS256_F0_VEC
  exact getSlot_constVec256 (by unfold BIAS_F0; decide) j

private theorem getSlot_F0_TO_VB_VEC256 (j : Nat) :
    getSlot 264 j F0_TO_VB_VEC256 = if j < 256 then BIAS_F0 - VB else 0 := by
  unfold F0_TO_VB_VEC256
  exact getSlot_constVec256 (by unfold BIAS_F0 VB; decide) j

private theorem getSlot_closedBit_core {b X : Nat} (hb : b < 8)
    (hXlt : X < 2 ^ (2 ^ b * 264))
    (hXslot : ∀ r, r < 2 ^ b → getSlot 264 r X = X % 2 ^ 264) (j : Nat) :
    let step := Nat.shiftLeft 1 b
    let period := Nat.shiftLeft 1 (Nat.add b 1)
    let rep := Nat.div POW256_264_M1 (Nat.sub (Nat.shiftLeft 1 (Nat.mul period KRON_SLOT)) 1)
    getSlot 264 j (Nat.shiftLeft (Nat.mul rep X) (Nat.mul step KRON_SLOT)) =
      if j < 256 ∧ j.testBit b = true then X % 2 ^ 264 else 0 := by
  intro step period rep
  have hstep : step = 2 ^ b := by dsimp only [step]; rw [nat_shiftLeft_mul, one_mul]
  have hper : period = 2 * 2 ^ b := by
    dsimp only [period]; rw [nat_shiftLeft_mul, one_mul, nat_add_eq, pow_succ, mul_comm]
  have hperPos : 0 < period := by rw [hper]; positivity
  set R := 2 ^ (7 - b)
  have hRmul : R * period = 256 := by
    dsimp only [R]; rw [hper, show 2 * 2 ^ b = 2 ^ (b + 1) by rw [pow_succ, mul_comm], ← pow_add,
      show 7 - b + (b + 1) = 8 by omega]; decide
  have hRep : ∀ q, getSlot (period * 264) q rep = if q < R then 1 else 0 := by
    intro q; dsimp only [rep]; unfold POW256_264_M1
    have h1 : Nat.sub (Nat.shiftLeft 1 (Nat.mul 256 KRON_SLOT)) 1 = 2 ^ (R * (period * 264)) - 1 := by
      rw [nat_sub_eq, nat_shiftLeft_mul, one_mul, nat_mul_eq, show KRON_SLOT = 264 from rfl, ← mul_assoc, hRmul]
    have h2 : Nat.sub (Nat.shiftLeft 1 (Nat.mul period KRON_SLOT)) 1 = 2 ^ (period * 264) - 1 := by
      rw [nat_sub_eq, nat_shiftLeft_mul, one_mul, nat_mul_eq]
    change getSlot (period * 264) q (Nat.sub (Nat.shiftLeft 1 (Nat.mul 256 KRON_SLOT)) 1 /
      Nat.sub (Nat.shiftLeft 1 (Nat.mul period KRON_SLOT)) 1) = _
    rw [h1, h2]
    exact getSlot_geom_ones (W := period * 264) (N := R) (Nat.mul_pos hperPos (by decide)) q
  have hpowPer : 2 ^ (period * 264) = 2 ^ (2 ^ b * 264) * 2 ^ (2 ^ b * 264) := by
    rw [hper, two_mul, Nat.add_mul, pow_add]
  have hXltPer : X < 2 ^ (period * 264) := lt_of_lt_of_le hXlt (by rw [hpowPer]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2)))
  have hMul : ∀ q, getSlot (period * 264) q (Nat.mul rep X) = if q < R then X else 0 := by
    intro q
    rw [getSlot_mul_const (fun t => by
      rw [hRep]
      split_ifs
      · simpa only [one_mul] using hXltPer
      · simp only [zero_mul]; exact Nat.pow_pos (by decide : 0 < 2)), hRep]
    split_ifs <;> simp
  have hSh : ∀ q, getSlot (period * 264) q (Nat.shiftLeft (Nat.mul rep X) (Nat.mul step KRON_SLOT)) =
      if q < R then X * 2 ^ (2 ^ b * 264) else 0 := by
    intro q
    have hst : Nat.mul step KRON_SLOT = 2 ^ b * 264 := by rw [nat_mul_eq, hstep]
    rw [hst]
    rw [getSlot_shiftLeft (fun t => by
      rw [hMul]; split_ifs
      · rw [hpowPer]; exact Nat.mul_lt_mul_of_pos_right hXlt (Nat.pow_pos (by decide : 0 < 2))
      · simp), hMul]
    split_ifs <;> simp
  set q := j / period
  set r := j % period
  have hrLt : r < period := Nat.mod_lt j hperPos
  have hjEq : j = period * q + r := (Nat.div_add_mod j period).symm
  conv_lhs => rw [hjEq]
  rw [getSlot_nested (W := 264) (P := period) hrLt, hSh q]
  have hqIff : q < R ↔ j < 256 := by
    dsimp only [q]; rw [Nat.div_lt_iff_lt_mul hperPos, hRmul]
  have hbitIff : 2 ^ b ≤ r ↔ j.testBit b = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
    have hd : j / 2 ^ b = 2 * q + r / 2 ^ b := by
      have h1 : j = 2 ^ b * (2 * q) + r := by rw [hjEq, hper]; ring
      conv_lhs => rw [h1]
      rw [Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2))]
    rw [hd, Nat.mul_add_mod]
    have hr2 : r < 2 * 2 ^ b := by rw [← hper]; exact hrLt
    have hdivLt : r / 2 ^ b < 2 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    rw [Nat.mod_eq_of_lt hdivLt]
    constructor
    · intro hge
      have h1 : 1 ≤ r / 2 ^ b := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr (by simpa using hge)
      omega
    · intro heq
      have h1 : 1 * 2 ^ b ≤ r := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mp (by omega)
      simpa using h1
  by_cases hq : q < R
  · simp only [hq, ↓reduceIte]
    have hj256 : j < 256 := hqIff.mp hq
    by_cases hge : 2 ^ b ≤ r
    · have htb : j.testBit b = true := hbitIff.mp hge
      simp only [hj256, htb, and_self, ↓reduceIte]
      have hrm : r - 2 ^ b < 2 ^ b := by rw [hper] at hrLt; omega
      have heqS : getSlot 264 r (X * 2 ^ (2 ^ b * 264)) = getSlot 264 (r - 2 ^ b) X := by
        unfold getSlot
        have hpow : 264 * r = 2 ^ b * 264 + 264 * (r - 2 ^ b) := by
          rw [mul_comm (2 ^ b) 264, ← Nat.mul_add]; congr 1; omega
        rw [hpow, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]
      rw [heqS, hXslot (r - 2 ^ b) hrm]
    · have htb : j.testBit b = false := Bool.eq_false_iff.mpr fun h => hge (hbitIff.mpr h)
      simp only [hj256, htb, Bool.false_eq_true, and_false, ↓reduceIte]
      unfold getSlot
      have hdiv0 : X * 2 ^ (2 ^ b * 264) / 2 ^ (264 * r) = X * 2 ^ (264 * (2 ^ b - r)) := by
        have hpow : 2 ^ b * 264 = 264 * r + 264 * (2 ^ b - r) := by
          rw [mul_comm (2 ^ b) 264, ← Nat.mul_add]; congr 1; omega
        rw [hpow, pow_add, ← mul_assoc, mul_comm X, mul_assoc, Nat.mul_div_cancel_left _ (by positivity), mul_comm]
      have h264 : 264 * (2 ^ b - r) = 264 + 264 * (2 ^ b - r - 1) := by
        have : 1 ≤ 2 ^ b - r := by omega
        calc 264 * (2 ^ b - r) = 264 * (1 + (2 ^ b - r - 1)) := by congr 1; omega
          _ = 264 + 264 * (2 ^ b - r - 1) := by rw [Nat.mul_add, Nat.mul_one]
      rw [hdiv0, h264, pow_add, ← mul_assoc, mul_comm X, mul_assoc, Nat.mul_mod_right]
  · have hj256 : ¬(j < 256) := fun h => hq (hqIff.mpr h)
    simp [hq, hj256, getSlot]

private theorem getSlot_closedBMask256 {b : Nat} (hb : b < 8) (j : Nat) :
    getSlot 264 j (closedBMask256 b) = if j < 256 ∧ j.testBit b = true then 2 ^ 264 - 1 else 0 := by
  unfold closedBMask256; dsimp only
  set X := Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.shiftLeft 1 b) KRON_SLOT)) 1
  have hXeq : X = 2 ^ (2 ^ b * 264) - 1 := by
    dsimp only [X]; rw [nat_sub_eq, nat_shiftLeft_mul, one_mul, nat_mul_eq, nat_shiftLeft_mul, one_mul]
  have hXlt : X < 2 ^ (2 ^ b * 264) := by rw [hXeq]; exact Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) (by decide)
  have hXmod : X % 2 ^ 264 = 2 ^ 264 - 1 := by
    rw [hXeq]
    have h1 : 2 ^ (2 ^ b * 264) = 2 ^ 264 * 2 ^ ((2 ^ b - 1) * 264) := by
      rw [← pow_add]; congr 1
      have hpos : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
      calc 2 ^ b * 264 = (1 + (2 ^ b - 1)) * 264 := by congr 1; omega
        _ = 264 + (2 ^ b - 1) * 264 := by ring
    have hpos2 : 0 < 2 ^ ((2 ^ b - 1) * 264) := Nat.pow_pos (by decide : 0 < 2)
    have h2 : 2 ^ (2 ^ b * 264) - 1 = 2 ^ 264 * (2 ^ ((2 ^ b - 1) * 264) - 1) + (2 ^ 264 - 1) := by
      rw [h1, Nat.mul_sub]; have : 2 ^ 264 ≤ 2 ^ 264 * 2 ^ ((2 ^ b - 1) * 264) := Nat.le_mul_of_pos_right _ hpos2
      have : 1 ≤ 2 ^ 264 := by decide
      omega
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide)]
  have hXslot : ∀ r, r < 2 ^ b → getSlot 264 r X = X % 2 ^ 264 := by
    intro r hr; rw [hXmod]; apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_getSlot, Nat.testBit_two_pow_sub_one, hXeq, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < 264
    · have hlt : 264 * r + k < 2 ^ b * 264 := by
        calc 264 * r + k < 264 * r + 264 := Nat.add_lt_add_left hk _
          _ = (r + 1) * 264 := by ring
          _ ≤ 2 ^ b * 264 := Nat.mul_le_mul_right 264 hr
      simp [hk, hlt]
    · simp [hk]
  have hcore := getSlot_closedBit_core hb hXlt hXslot j
  dsimp only at hcore
  rw [hXmod] at hcore
  exact hcore

private theorem getSlot_closedBOnes256 {b : Nat} (hb : b < 8) (j : Nat) :
    getSlot 264 j (closedBOnes256 b) = if j < 256 ∧ j.testBit b = true then 1 else 0 := by
  unfold closedBOnes256; dsimp only
  set X := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.shiftLeft 1 b) KRON_SLOT)) 1) KRON_MASK264
  have hXeq : X = (2 ^ (2 ^ b * 264) - 1) / (2 ^ 264 - 1) := by
    dsimp only [X]; rw [nat_sub_eq, nat_shiftLeft_mul, one_mul, nat_mul_eq, nat_shiftLeft_mul, one_mul,
      show KRON_SLOT = 264 from rfl, show KRON_MASK264 = 2 ^ 264 - 1 by unfold KRON_MASK264; norm_num]; rfl
  have hXslot0 : ∀ r, getSlot 264 r X = if r < 2 ^ b then 1 else 0 := fun r => by
    rw [hXeq]; exact getSlot_geom_ones (W := 264) (N := 2 ^ b) (by decide) r
  have hXlt : X < 2 ^ (2 ^ b * 264) := by
    rw [hXeq]
    calc (2 ^ (2 ^ b * 264) - 1) / (2 ^ 264 - 1) ≤ 2 ^ (2 ^ b * 264) - 1 := Nat.div_le_self _ _
      _ < 2 ^ (2 ^ b * 264) := Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) (by decide)
  have hXmod : X % 2 ^ 264 = 1 := by
    have h0 := hXslot0 0; simp [getSlot, Nat.pow_pos (by decide : 0 < 2)] at h0; exact h0
  have hcore := getSlot_closedBit_core hb hXlt (fun r hr => by rw [hXslot0 r]; simp only [hr, ↓reduceIte, hXmod]) j
  dsimp only at hcore
  rw [hXmod] at hcore
  exact hcore

private theorem getSlot_BIAS_D128_VEC256 (j : Nat) :
    getSlot 264 j BIAS_D128_VEC256 = if j < 256 then 128 + j else 0 := by
  have hb : ∀ b, b < 8 → ∀ t, getSlot 264 t (Nat.shiftLeft (closedBOnes256 b) b) =
      if t < 256 ∧ t.testBit b = true then 2 ^ b else 0 := by
    intro b hb t
    have hlt : ∀ u, getSlot 264 u (closedBOnes256 b) * 2 ^ b < 2 ^ 264 := fun u => by
      rw [getSlot_closedBOnes256 hb]; split_ifs
      · simp; exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hb.le) (by decide)
      · simp
    rw [getSlot_shiftLeft hlt, getSlot_closedBOnes256 hb]
    split_ifs <;> simp
  have hb0 : ∀ t, getSlot 264 t (closedBOnes256 0) = if t < 256 ∧ t.testBit 0 = true then 1 else 0 :=
    getSlot_closedBOnes256 (by decide)
  have h128 : ∀ t, getSlot 264 t (Nat.mul 128 ONES256_264) = if t < 256 then 128 else 0 := fun t => by
    rw [nat_mul_eq, mul_comm]; exact getSlot_constVec256 (by decide) t
  unfold BIAS_D128_VEC256
  have h01 : ∀ t, getSlot 264 t (Nat.add (closedBOnes256 0) (Nat.shiftLeft (closedBOnes256 1) 1)) =
      (if t < 256 ∧ t.testBit 0 = true then 1 else 0) + (if t < 256 ∧ t.testBit 1 = true then 2 else 0) := fun t => by
    rw [getSlot_add (fun u => by rw [hb0, hb 1 (by decide)]; split_ifs <;> decide), hb0, hb 1 (by decide)]; rfl
  have h23 : ∀ t, getSlot 264 t (Nat.add (Nat.shiftLeft (closedBOnes256 2) 2) (Nat.shiftLeft (closedBOnes256 3) 3)) =
      (if t < 256 ∧ t.testBit 2 = true then 4 else 0) + (if t < 256 ∧ t.testBit 3 = true then 8 else 0) := fun t => by
    rw [getSlot_add (fun u => by rw [hb 2 (by decide), hb 3 (by decide)]; split_ifs <;> decide), hb 2 (by decide), hb 3 (by decide)]; rfl
  have h45 : ∀ t, getSlot 264 t (Nat.add (Nat.shiftLeft (closedBOnes256 4) 4) (Nat.shiftLeft (closedBOnes256 5) 5)) =
      (if t < 256 ∧ t.testBit 4 = true then 16 else 0) + (if t < 256 ∧ t.testBit 5 = true then 32 else 0) := fun t => by
    rw [getSlot_add (fun u => by rw [hb 4 (by decide), hb 5 (by decide)]; split_ifs <;> decide), hb 4 (by decide), hb 5 (by decide)]; rfl
  have h67 : ∀ t, getSlot 264 t (Nat.add (Nat.shiftLeft (closedBOnes256 6) 6) (Nat.shiftLeft (closedBOnes256 7) 7)) =
      (if t < 256 ∧ t.testBit 6 = true then 64 else 0) + (if t < 256 ∧ t.testBit 7 = true then 128 else 0) := fun t => by
    rw [getSlot_add (fun u => by rw [hb 6 (by decide), hb 7 (by decide)]; split_ifs <;> decide), hb 6 (by decide), hb 7 (by decide)]; rfl
  have h03 : ∀ t, getSlot 264 t (Nat.add (Nat.add (closedBOnes256 0) (Nat.shiftLeft (closedBOnes256 1) 1))
      (Nat.add (Nat.shiftLeft (closedBOnes256 2) 2) (Nat.shiftLeft (closedBOnes256 3) 3))) =
      ((if t < 256 ∧ t.testBit 0 = true then 1 else 0) + (if t < 256 ∧ t.testBit 1 = true then 2 else 0)) +
      ((if t < 256 ∧ t.testBit 2 = true then 4 else 0) + (if t < 256 ∧ t.testBit 3 = true then 8 else 0)) := fun t => by
    rw [getSlot_add (fun u => by rw [h01, h23]; split_ifs <;> decide), h01, h23]
  have h47 : ∀ t, getSlot 264 t (Nat.add (Nat.add (Nat.shiftLeft (closedBOnes256 4) 4) (Nat.shiftLeft (closedBOnes256 5) 5))
      (Nat.add (Nat.shiftLeft (closedBOnes256 6) 6) (Nat.shiftLeft (closedBOnes256 7) 7))) =
      ((if t < 256 ∧ t.testBit 4 = true then 16 else 0) + (if t < 256 ∧ t.testBit 5 = true then 32 else 0)) +
      ((if t < 256 ∧ t.testBit 6 = true then 64 else 0) + (if t < 256 ∧ t.testBit 7 = true then 128 else 0)) := fun t => by
    rw [getSlot_add (fun u => by rw [h45, h67]; split_ifs <;> decide), h45, h67]
  have h07 : ∀ t, getSlot 264 t (Nat.add
      (Nat.add (Nat.add (closedBOnes256 0) (Nat.shiftLeft (closedBOnes256 1) 1))
               (Nat.add (Nat.shiftLeft (closedBOnes256 2) 2) (Nat.shiftLeft (closedBOnes256 3) 3)))
      (Nat.add (Nat.add (Nat.shiftLeft (closedBOnes256 4) 4) (Nat.shiftLeft (closedBOnes256 5) 5))
               (Nat.add (Nat.shiftLeft (closedBOnes256 6) 6) (Nat.shiftLeft (closedBOnes256 7) 7)))) =
      if t < 256 then t else 0 := fun t => by
    rw [getSlot_add (fun u => by rw [h03, h47]; split_ifs <;> decide), h03, h47]
    by_cases ht : t < 256
    · simp only [ht, true_and, ↓reduceIte]
      have htb : ∀ k, (if t.testBit k = true then 2 ^ k else 0) = ((t / 2 ^ k) % 2) * 2 ^ k := fun k => by
        simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
        split_ifs with h1
        · rw [h1, one_mul]
        · have hlt2 : (t / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
          have h0 : (t / 2 ^ k) % 2 = 0 := by omega
          rw [h0, zero_mul]
      have h0 : (if t.testBit 0 = true then 1 else 0) = t % 2 := by simpa using htb 0
      have h1 : (if t.testBit 1 = true then 2 else 0) = (t / 2) % 2 * 2 := by simpa using htb 1
      have h2 : (if t.testBit 2 = true then 4 else 0) = (t / 4) % 2 * 4 := by simpa using htb 2
      have h3 : (if t.testBit 3 = true then 8 else 0) = (t / 8) % 2 * 8 := by simpa using htb 3
      have h4 : (if t.testBit 4 = true then 16 else 0) = (t / 16) % 2 * 16 := by simpa using htb 4
      have h5 : (if t.testBit 5 = true then 32 else 0) = (t / 32) % 2 * 32 := by simpa using htb 5
      have h6 : (if t.testBit 6 = true then 64 else 0) = (t / 64) % 2 * 64 := by simpa using htb 6
      have h7 : (if t.testBit 7 = true then 128 else 0) = (t / 128) % 2 * 128 := by simpa using htb 7
      rw [h0, h1, h2, h3, h4, h5, h6, h7]; omega
    · simp [ht]
  rw [getSlot_add (fun u => by rw [h128, h07]; split_ifs <;> omega), h128, h07]
  split_ifs <;> simp

/-! ### 4b. `256`-Slot Vectorized Leaf Decode Soundness (`decodeOrder256_132`, valid + padding slots) -/

private theorem getSlot_264_eq_land_shiftRight (j v : Nat) :
    getSlot 264 j v = Nat.land (Nat.shiftRight v (j * KRON_SLOT)) KRON_MASK264 := by
  unfold getSlot KRON_SLOT
  rw [show KRON_MASK264 = 2 ^ 264 - 1 by unfold KRON_MASK264; norm_num, nat_land_mask, nat_shiftRight_div, mul_comm]

private theorem kron_slot_general {K M s : Nat} {aRe aIm cRe cIm : Nat → Nat}
    (hK : 1 ≤ K) (hKmax : K ≤ 65536) (hs : K - 1 ≤ s)
    (haR : ∀ k < K, aRe k ≤ KRON_BA2) (haI : ∀ k < K, aIm k ≤ KRON_BA2)
    (hcR : ∀ j < K + M - 1, cRe j ≤ KRON_BC2) (hcI : ∀ j < K + M - 1, cIm j ≤ KRON_BC2) :
    let L := K + M - 1
    let cReExt : Nat → Nat := fun j => if j < L then cRe j else 0
    let cImExt : Nat → Nat := fun j => if j < L then cIm j else 0
    let A := ∑ k ∈ range K, (aRe k + aIm k * 2 ^ 88) * (2 ^ 264) ^ k
    let C := ∑ j ∈ range L, (cRe j + cIm j * 2 ^ 88) * (2 ^ 264) ^ j
    let raw := getSlot 264 s (Nat.mul A C)
    (raw % 2 ^ 88 = ∑ k ∈ range K, aRe k * cReExt (s - k)) ∧
    ((raw / 2 ^ 88) % 2 ^ 88 = ∑ k ∈ range K, (aRe k * cImExt (s - k) + aIm k * cReExt (s - k))) ∧
    ((raw / 2 ^ 176) % 2 ^ 88 = ∑ k ∈ range K, aIm k * cImExt (s - k)) ∧
    raw % 2 ^ 88 ≤ 2 ^ 85 ∧ (raw / 2 ^ 88) % 2 ^ 88 ≤ 2 ^ 86 ∧ (raw / 2 ^ 176) % 2 ^ 88 ≤ 2 ^ 85 := by
  intro L cReExt cImExt A C raw
  set m' := s - (K - 1)
  set M' := max M (m' + 1)
  have hm' : m' < M' := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hLExt : L ≤ K + M' - 1 := by
    dsimp only [L, M']; have : M ≤ max M (m' + 1) := le_max_left _ _; omega
  have hCEq : C = ∑ j ∈ range (K + M' - 1), (cReExt j + cImExt j * 2 ^ 88) * (2 ^ 264) ^ j := by
    have h1 : ∑ j ∈ range L, (cReExt j + cImExt j * 2 ^ 88) * (2 ^ 264) ^ j =
        ∑ j ∈ range (K + M' - 1), (cReExt j + cImExt j * 2 ^ 88) * (2 ^ 264) ^ j :=
      Finset.sum_subset (Finset.range_mono hLExt) fun j _ hj => by
        have hge : ¬(j < L) := by simpa [Finset.mem_range] using hj
        dsimp only [cReExt, cImExt]; simp only [hge, ↓reduceIte, zero_mul, add_zero]
    refine (Finset.sum_congr rfl fun j hj => ?_).trans h1
    have hlt : j < L := Finset.mem_range.mp hj
    dsimp only [cReExt, cImExt]; simp only [hlt, ↓reduceIte]
  have hcRExt : ∀ j < K + M' - 1, cReExt j ≤ KRON_BC2 := fun j _ => by
    dsimp only [cReExt]; split_ifs with h; exact hcR j h; exact Nat.zero_le _
  have hcIExt : ∀ j < K + M' - 1, cImExt j ≤ KRON_BC2 := fun j _ => by
    dsimp only [cImExt]; split_ifs with h; exact hcI j h; exact Nat.zero_le _
  have h := kron_slot_extract (K := K) (M := M') (m := m') hK hKmax hm' haR haI hcRExt hcIExt
  dsimp only at h
  have hsEq : m' + K - 1 = s := by dsimp only [m']; omega
  have hrawEq : Nat.land (Nat.shiftRight (Nat.mul A (∑ j ∈ range (K + M' - 1), (cReExt j + cImExt j * 2 ^ 88) * (2 ^ 264) ^ j))
      ((m' + K - 1) * 264)) KRON_MASK264 = raw := by
    rw [← hCEq, hsEq]; exact (getSlot_264_eq_land_shiftRight s (Nat.mul A C)).symm
  have hm88 : KRON_MASK88 = 2 ^ 88 - 1 := by unfold KRON_MASK88; norm_num
  have hrr : raw % 2 ^ 88 = ∑ k ∈ range K, aRe k * cReExt (s - k) := by
    have h1 := h.1; rw [hrawEq, hsEq, hm88, nat_land_mask] at h1; exact h1
  have hri : (raw / 2 ^ 88) % 2 ^ 88 = ∑ k ∈ range K, (aRe k * cImExt (s - k) + aIm k * cReExt (s - k)) := by
    have h1 := h.2.1; rw [hrawEq, hsEq, hm88, nat_land_mask, nat_shiftRight_div] at h1; exact h1
  have hii0 : raw / 2 ^ 176 = ∑ k ∈ range K, aIm k * cImExt (s - k) := by
    have h1 := h.2.2; rw [hrawEq, hsEq, nat_shiftRight_div] at h1; exact h1
  have hrrB : raw % 2 ^ 88 ≤ 2 ^ 85 := by
    rw [hrr]
    calc ∑ k ∈ range K, aRe k * cReExt (s - k)
        ≤ ∑ _k ∈ range K, KRON_BA2 * KRON_BC2 := Finset.sum_le_sum fun k hk =>
          Nat.mul_le_mul (haR k (Finset.mem_range.mp hk)) (hcRExt (s - k) (by omega))
      _ = K * (KRON_BA2 * KRON_BC2) := by simp
      _ ≤ 65536 * (KRON_BA2 * KRON_BC2) := Nat.mul_le_mul_right _ hKmax
      _ = 2 ^ 85 := by unfold KRON_BA2 KRON_BC2; decide
  have hriB : (raw / 2 ^ 88) % 2 ^ 88 ≤ 2 ^ 86 := by
    rw [hri]
    calc ∑ k ∈ range K, (aRe k * cImExt (s - k) + aIm k * cReExt (s - k))
        ≤ ∑ _k ∈ range K, (KRON_BA2 * KRON_BC2 + KRON_BA2 * KRON_BC2) := Finset.sum_le_sum fun k hk =>
          Nat.add_le_add (Nat.mul_le_mul (haR k (Finset.mem_range.mp hk)) (hcIExt (s - k) (by omega)))
            (Nat.mul_le_mul (haI k (Finset.mem_range.mp hk)) (hcRExt (s - k) (by omega)))
      _ = K * (KRON_BA2 * KRON_BC2 + KRON_BA2 * KRON_BC2) := by simp
      _ ≤ 65536 * (KRON_BA2 * KRON_BC2 + KRON_BA2 * KRON_BC2) := Nat.mul_le_mul_right _ hKmax
      _ = 2 ^ 86 := by unfold KRON_BA2 KRON_BC2; decide
  have hiiB0 : raw / 2 ^ 176 ≤ 2 ^ 85 := by
    rw [hii0]
    calc ∑ k ∈ range K, aIm k * cImExt (s - k)
        ≤ ∑ _k ∈ range K, KRON_BA2 * KRON_BC2 := Finset.sum_le_sum fun k hk =>
          Nat.mul_le_mul (haI k (Finset.mem_range.mp hk)) (hcIExt (s - k) (by omega))
      _ = K * (KRON_BA2 * KRON_BC2) := by simp
      _ ≤ 65536 * (KRON_BA2 * KRON_BC2) := Nat.mul_le_mul_right _ hKmax
      _ = 2 ^ 85 := by unfold KRON_BA2 KRON_BC2; decide
  have hiiMod : (raw / 2 ^ 176) % 2 ^ 88 = raw / 2 ^ 176 :=
    Nat.mod_eq_of_lt (lt_of_le_of_lt hiiB0 (by decide))
  exact ⟨hrr, hri, by rw [hiiMod, hii0], hrrB, hriB, by rw [hiiMod]; exact hiiB0⟩

private theorem kron_ones_general {K M s : Nat} {cRe cIm : Nat → Nat}
    (hK : 1 ≤ K) (hKmax : K ≤ 65536) (hs : K - 1 ≤ s)
    (hcR : ∀ j < K + M - 1, cRe j ≤ KRON_BC2) (hcI : ∀ j < K + M - 1, cIm j ≤ KRON_BC2) :
    let L := K + M - 1
    let cReExt : Nat → Nat := fun j => if j < L then cRe j else 0
    let cImExt : Nat → Nat := fun j => if j < L then cIm j else 0
    let onesK := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul K KRON_SLOT)) 1) KRON_MASK264
    let C := ∑ j ∈ range L, (cRe j + cIm j * 2 ^ 88) * (2 ^ 264) ^ j
    let wRaw := getSlot 264 s (Nat.mul onesK C)
    (wRaw % 2 ^ 88 = ∑ k ∈ range K, cReExt (s - k)) ∧
    ((wRaw / 2 ^ 88) % 2 ^ 88 = ∑ k ∈ range K, cImExt (s - k)) ∧
    wRaw % 2 ^ 88 ≤ 2 ^ 48 ∧ (wRaw / 2 ^ 88) % 2 ^ 88 ≤ 2 ^ 48 := by
  intro L cReExt cImExt onesK C wRaw
  set m' := s - (K - 1)
  set M' := max M (m' + 1)
  have hm' : m' < M' := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hLExt : L ≤ K + M' - 1 := by
    dsimp only [L, M']; have : M ≤ max M (m' + 1) := le_max_left _ _; omega
  have hCEq : C = ∑ j ∈ range (K + M' - 1), (cReExt j + cImExt j * 2 ^ 88) * (2 ^ 264) ^ j := by
    have h1 : ∑ j ∈ range L, (cReExt j + cImExt j * 2 ^ 88) * (2 ^ 264) ^ j =
        ∑ j ∈ range (K + M' - 1), (cReExt j + cImExt j * 2 ^ 88) * (2 ^ 264) ^ j :=
      Finset.sum_subset (Finset.range_mono hLExt) fun j _ hj => by
        have hge : ¬(j < L) := by simpa [Finset.mem_range] using hj
        dsimp only [cReExt, cImExt]; simp only [hge, ↓reduceIte, zero_mul, add_zero]
    refine (Finset.sum_congr rfl fun j hj => ?_).trans h1
    have hlt : j < L := Finset.mem_range.mp hj
    dsimp only [cReExt, cImExt]; simp only [hlt, ↓reduceIte]
  have hcRExt : ∀ j < K + M' - 1, cReExt j ≤ KRON_BC2 := fun j _ => by
    dsimp only [cReExt]; split_ifs with h; exact hcR j h; exact Nat.zero_le _
  have hcIExt : ∀ j < K + M' - 1, cImExt j ≤ KRON_BC2 := fun j _ => by
    dsimp only [cImExt]; split_ifs with h; exact hcI j h; exact Nat.zero_le _
  have h := kron_ones_extract (K := K) (M := M') (m := m') hK hKmax hm' hcRExt hcIExt
  dsimp only at h
  have hsEq : m' + K - 1 = s := by dsimp only [m']; omega
  have hwEq : Nat.land (Nat.shiftRight (Nat.mul onesK (∑ j ∈ range (K + M' - 1), (cReExt j + cImExt j * 2 ^ 88) * (2 ^ 264) ^ j))
      ((m' + K - 1) * 264)) KRON_MASK264 = wRaw := by
    rw [← hCEq, hsEq]; exact (getSlot_264_eq_land_shiftRight s (Nat.mul onesK C)).symm
  have hm88 : KRON_MASK88 = 2 ^ 88 - 1 := by unfold KRON_MASK88; norm_num
  have hwR : wRaw % 2 ^ 88 = ∑ k ∈ range K, cReExt (s - k) := by
    have h1 := h.1; rw [hwEq, hsEq, hm88, nat_land_mask] at h1; exact h1
  have hwI0 : wRaw / 2 ^ 88 = ∑ k ∈ range K, cImExt (s - k) := by
    have h1 := h.2; rw [hwEq, hsEq, nat_shiftRight_div] at h1; exact h1
  have hwRB : wRaw % 2 ^ 88 ≤ 2 ^ 48 := by
    rw [hwR]
    calc ∑ k ∈ range K, cReExt (s - k)
        ≤ ∑ _k ∈ range K, KRON_BC2 := Finset.sum_le_sum fun k hk => hcRExt (s - k) (by omega)
      _ = K * KRON_BC2 := by simp
      _ ≤ 65536 * KRON_BC2 := Nat.mul_le_mul_right _ hKmax
      _ = 2 ^ 48 := by unfold KRON_BC2; decide
  have hwIB0 : wRaw / 2 ^ 88 ≤ 2 ^ 48 := by
    rw [hwI0]
    calc ∑ k ∈ range K, cImExt (s - k)
        ≤ ∑ _k ∈ range K, KRON_BC2 := Finset.sum_le_sum fun k hk => hcIExt (s - k) (by omega)
      _ = K * KRON_BC2 := by simp
      _ ≤ 65536 * KRON_BC2 := Nat.mul_le_mul_right _ hKmax
      _ = 2 ^ 48 := by unfold KRON_BC2; decide
  have hwIMod : (wRaw / 2 ^ 88) % 2 ^ 88 = wRaw / 2 ^ 88 :=
    Nat.mod_eq_of_lt (lt_of_le_of_lt hwIB0 (by decide))
  exact ⟨hwR, by rw [hwIMod, hwI0], hwRB, by rw [hwIMod]; exact hwIB0⟩

private theorem kron_slot_any_bound {K M s : Nat} {aRe aIm cRe cIm : Nat → Nat}
    (hK : 1 ≤ K) (hKmax : K ≤ 65536)
    (haR : ∀ k < K, aRe k ≤ KRON_BA2) (haI : ∀ k < K, aIm k ≤ KRON_BA2)
    (hcR : ∀ j < K + M - 1, cRe j ≤ KRON_BC2) (hcI : ∀ j < K + M - 1, cIm j ≤ KRON_BC2) :
    let A := ∑ k ∈ range K, (aRe k + aIm k * 2 ^ 88) * (2 ^ 264) ^ k
    let C := ∑ j ∈ range (K + M - 1), (cRe j + cIm j * 2 ^ 88) * (2 ^ 264) ^ j
    let raw := getSlot 264 s (Nat.mul A C)
    raw % 2 ^ 88 ≤ 2 ^ 85 ∧ (raw / 2 ^ 88) % 2 ^ 88 ≤ 2 ^ 86 ∧ (raw / 2 ^ 176) % 2 ^ 88 ≤ 2 ^ 85 := by
  intro A C raw
  set L := K + M - 1
  let cRe' : Nat → Nat := fun j => if K - 1 ≤ j then cRe (j - (K - 1)) else 0
  let cIm' : Nat → Nat := fun j => if K - 1 ≤ j then cIm (j - (K - 1)) else 0
  have hC' : ∑ j ∈ range (K + (M + K - 1) - 1), (cRe' j + cIm' j * 2 ^ 88) * (2 ^ 264) ^ j =
      C * (2 ^ 264) ^ (K - 1) := by
    have hlen : K + (M + K - 1) - 1 = (K - 1) + L := by dsimp only [L]; omega
    rw [hlen, Finset.sum_range_add]
    have h0 : ∑ x ∈ range (K - 1), (cRe' x + cIm' x * 2 ^ 88) * (2 ^ 264) ^ x = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have hlt : ¬(K - 1 ≤ x) := Nat.not_le.mpr (Finset.mem_range.mp hx)
        simp only [cRe', cIm', hlt, ↓reduceIte, zero_mul, add_zero]
    rw [h0, zero_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hge : K - 1 ≤ K - 1 + j := Nat.le_add_right _ _
    simp only [cRe', cIm', hge, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [pow_add, mul_assoc, mul_comm ((2 ^ 264) ^ (K - 1)) ((2 ^ 264) ^ j), ← mul_assoc]
  have hgen := kron_slot_general (K := K) (M := M + K - 1) (s := s + (K - 1)) (cRe := cRe') (cIm := cIm') hK hKmax
    (Nat.le_add_left _ _) haR haI
    (fun j hj => by dsimp only [cRe']; split_ifs with h; exact hcR _ (by omega); exact Nat.zero_le _)
    (fun j hj => by dsimp only [cIm']; split_ifs with h; exact hcI _ (by omega); exact Nat.zero_le _)
  dsimp only at hgen
  have hslotEq : getSlot 264 (s + (K - 1))
      (Nat.mul A (∑ j ∈ range (K + (M + K - 1) - 1), (cRe' j + cIm' j * 2 ^ 88) * (2 ^ 264) ^ j)) = raw := by
    rw [hC', nat_mul_eq, ← mul_assoc]
    dsimp only [raw]; rw [nat_mul_eq]; unfold getSlot
    rw [← pow_mul, mul_add, pow_add, mul_comm (2 ^ (264 * s)),
      ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))]
  rw [hslotEq] at hgen
  exact ⟨hgen.2.2.2.1, hgen.2.2.2.2.1, hgen.2.2.2.2.2⟩

private theorem kron_ones_any_bound {K M s : Nat} {cRe cIm : Nat → Nat}
    (hK : 1 ≤ K) (hKmax : K ≤ 65536)
    (hcR : ∀ j < K + M - 1, cRe j ≤ KRON_BC2) (hcI : ∀ j < K + M - 1, cIm j ≤ KRON_BC2) :
    let onesK := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul K KRON_SLOT)) 1) KRON_MASK264
    let C := ∑ j ∈ range (K + M - 1), (cRe j + cIm j * 2 ^ 88) * (2 ^ 264) ^ j
    let wRaw := getSlot 264 s (Nat.mul onesK C)
    wRaw % 2 ^ 88 ≤ 2 ^ 48 ∧ (wRaw / 2 ^ 88) % 2 ^ 88 ≤ 2 ^ 48 := by
  intro onesK C wRaw
  set L := K + M - 1
  let cRe' : Nat → Nat := fun j => if K - 1 ≤ j then cRe (j - (K - 1)) else 0
  let cIm' : Nat → Nat := fun j => if K - 1 ≤ j then cIm (j - (K - 1)) else 0
  have hC' : ∑ j ∈ range (K + (M + K - 1) - 1), (cRe' j + cIm' j * 2 ^ 88) * (2 ^ 264) ^ j =
      C * (2 ^ 264) ^ (K - 1) := by
    have hlen : K + (M + K - 1) - 1 = (K - 1) + L := by dsimp only [L]; omega
    rw [hlen, Finset.sum_range_add]
    have h0 : ∑ x ∈ range (K - 1), (cRe' x + cIm' x * 2 ^ 88) * (2 ^ 264) ^ x = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have hlt : ¬(K - 1 ≤ x) := Nat.not_le.mpr (Finset.mem_range.mp hx)
        simp only [cRe', cIm', hlt, ↓reduceIte, zero_mul, add_zero]
    rw [h0, zero_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hge : K - 1 ≤ K - 1 + j := Nat.le_add_right _ _
    simp only [cRe', cIm', hge, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [pow_add, mul_assoc, mul_comm ((2 ^ 264) ^ (K - 1)) ((2 ^ 264) ^ j), ← mul_assoc]
  have hgen := kron_ones_general (K := K) (M := M + K - 1) (s := s + (K - 1)) (cRe := cRe') (cIm := cIm') hK hKmax
    (Nat.le_add_left _ _)
    (fun j hj => by dsimp only [cRe']; split_ifs with h; exact hcR _ (by omega); exact Nat.zero_le _)
    (fun j hj => by dsimp only [cIm']; split_ifs with h; exact hcI _ (by omega); exact Nat.zero_le _)
  dsimp only at hgen
  have hslotEq : getSlot 264 (s + (K - 1))
      (Nat.mul onesK (∑ j ∈ range (K + (M + K - 1) - 1), (cRe' j + cIm' j * 2 ^ 88) * (2 ^ 264) ^ j)) = wRaw := by
    rw [hC', nat_mul_eq, ← mul_assoc]
    dsimp only [wRaw]; rw [nat_mul_eq]; unfold getSlot
    rw [← pow_mul, mul_add, pow_add, mul_comm (2 ^ (264 * s)),
      ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))]
  rw [hslotEq] at hgen
  exact ⟨hgen.2.2.1, hgen.2.2.2⟩

private theorem decodeOrder256_132_slot_eq {wChunk ch kBaBc2 sumARe sumAIm : Nat}
    (hkBa : kBaBc2 ≤ 2 ^ 84) (hsR : sumARe ≤ 2 ^ 53) (hsI : sumAIm ≤ 2 ^ 53)
    (hwB : ∀ j < 256, getSlot 264 j wChunk % 2 ^ 88 ≤ 2 ^ 48 ∧ (getSlot 264 j wChunk / 2 ^ 88) % 2 ^ 88 ≤ 2 ^ 48)
    (hchB : ∀ j < 256, getSlot 264 j ch % 2 ^ 88 ≤ 2 ^ 85 ∧
      (getSlot 264 j ch / 2 ^ 88) % 2 ^ 88 ≤ 2 ^ 86 ∧ (getSlot 264 j ch / 2 ^ 176) % 2 ^ 88 ≤ 2 ^ 85) :
    let kB92_vec := Nat.mul ONES256_264 (Nat.add kBaBc2 BIAS_Q92)
    let wRe36V := Nat.shiftLeft (Nat.land wChunk MASK88_256) 36
    let wIm36V := Nat.shiftLeft (Nat.land (Nat.shiftRight wChunk KRON_SUB) MASK88_256) 36
    let wSum36V := Nat.add wRe36V wIm36V
    let ov := mkOrderDecVec256 sumARe sumAIm
    let res := decodeOrder256_132 kB92_vec wRe36V wIm36V wSum36V ch ov
    ∀ j,
      (j < 256 →
        let raw := getSlot 264 j ch
        let wRaw := getSlot 264 j wChunk
        let rr := raw % 2 ^ 88
        let ri := (raw / 2 ^ 88) % 2 ^ 88
        let ii := (raw / 2 ^ 176) % 2 ^ 88
        let wRe := wRaw % 2 ^ 88
        let wIm := (wRaw / 2 ^ 88) % 2 ^ 88
        let rePos := rr + wIm * 2 ^ 36 + (sumAIm * 2 ^ 31 + BIAS_Q92)
        let reNeg := ii + wRe * 2 ^ 36 + sumARe * 2 ^ 31
        let imPos := ri + (kBaBc2 + BIAS_Q92)
        let imNeg := (wRe * 2 ^ 36 + wIm * 2 ^ 36) + (sumARe * 2 ^ 31 + sumAIm * 2 ^ 31)
        reNeg ≤ rePos ∧ imNeg ≤ imPos ∧
        getSlot 132 (2 * j) res = (rePos - reNeg) / 2 ^ 12 ∧
        getSlot 132 (2 * j + 1) res = (imPos - imNeg) / 2 ^ 12 ∧
        2 ^ 80 - 2 ^ 75 ≤ getSlot 132 (2 * j) res ∧ getSlot 132 (2 * j) res ≤ 2 ^ 80 + 2 ^ 75 ∧
        2 ^ 80 - 2 ^ 75 ≤ getSlot 132 (2 * j + 1) res ∧ getSlot 132 (2 * j + 1) res ≤ 2 ^ 80 + 2 ^ 75) ∧
      (256 ≤ j → getSlot 132 (2 * j) res = 0 ∧ getSlot 132 (2 * j + 1) res = 0) := by
  intro kB92_vec wRe36V wIm36V wSum36V ov res
  have h1 : ∀ t, getSlot 264 t (Nat.land wChunk MASK88_256) = if t < 256 then getSlot 264 t wChunk % 2 ^ 88 else 0 := fun t => by
    rw [getSlot_land, getSlot_MASK88_256]; split_ifs
    · rw [nat_land_mask]
    · change getSlot 264 t wChunk &&& 0 = 0; simp
  have h2 : ∀ t, getSlot 264 t (Nat.land (Nat.shiftRight wChunk KRON_SUB) MASK88_256) =
      if t < 256 then (getSlot 264 t wChunk / 2 ^ 88) % 2 ^ 88 else 0 := fun t =>
    getSlot_shiftRight_land_mask (W := 264) (k := 88) (m := 88) (N := 256) (by decide) getSlot_MASK88_256 t
  have hwRe36 : ∀ t, getSlot 264 t wRe36V = if t < 256 then (getSlot 264 t wChunk % 2 ^ 88) * 2 ^ 36 else 0 := fun t => by
    dsimp only [wRe36V]
    rw [getSlot_shiftLeft (fun u => by rw [h1]; split_ifs with hu; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (hwB u hu).1) (by decide); simp), h1]
    split_ifs <;> simp
  have hwIm36 : ∀ t, getSlot 264 t wIm36V = if t < 256 then ((getSlot 264 t wChunk / 2 ^ 88) % 2 ^ 88) * 2 ^ 36 else 0 := fun t => by
    dsimp only [wIm36V]
    rw [getSlot_shiftLeft (fun u => by rw [h2]; split_ifs with hu; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (hwB u hu).2) (by decide); simp), h2]
    split_ifs <;> simp
  have hwSum36 : ∀ t, getSlot 264 t wSum36V =
      if t < 256 then (getSlot 264 t wChunk % 2 ^ 88) * 2 ^ 36 + ((getSlot 264 t wChunk / 2 ^ 88) % 2 ^ 88) * 2 ^ 36 else 0 := fun t => by
    dsimp only [wSum36V]
    rw [getSlot_add (fun u => by
      rw [hwRe36, hwIm36]; split_ifs with hu
      · have hA := Nat.mul_le_mul_right (2 ^ 36) (hwB u hu).1
        have hB := Nat.mul_le_mul_right (2 ^ 36) (hwB u hu).2
        omega
      · simp), hwRe36, hwIm36]
    split_ifs <;> simp
  have hBQ92 : BIAS_Q92 = 2 ^ 92 := by unfold BIAS_Q92; decide
  have hkB92 : ∀ t, getSlot 264 t kB92_vec = if t < 256 then kBaBc2 + BIAS_Q92 else 0 := fun t => by
    dsimp only [kB92_vec]; rw [nat_add_eq]
    exact getSlot_constVec256 (by rw [hBQ92]; omega) t
  have hsI92 : ∀ t, getSlot 264 t ov.sI_B92 = if t < 256 then sumAIm * 2 ^ 31 + BIAS_Q92 else 0 := fun t => by
    dsimp only [ov, mkOrderDecVec256]; rw [nat_add_eq, nat_shiftLeft_mul]
    exact getSlot_constVec256 (by rw [hBQ92]; omega) t
  have hsRvec : ∀ t, getSlot 264 t ov.sR_vec = if t < 256 then sumARe * 2 ^ 31 else 0 := fun t => by
    dsimp only [ov, mkOrderDecVec256]; rw [nat_shiftLeft_mul]
    exact getSlot_constVec256 (by omega) t
  have hsSum : ∀ t, getSlot 264 t ov.sSum_vec = if t < 256 then sumARe * 2 ^ 31 + sumAIm * 2 ^ 31 else 0 := fun t => by
    dsimp only [ov, mkOrderDecVec256]; rw [nat_add_eq, nat_shiftLeft_mul, nat_shiftLeft_mul]
    exact getSlot_constVec256 (by omega) t
  have hrr : ∀ t, getSlot 264 t (Nat.land ch MASK88_256) = if t < 256 then getSlot 264 t ch % 2 ^ 88 else 0 := fun t => by
    rw [getSlot_land, getSlot_MASK88_256]; split_ifs
    · rw [nat_land_mask]
    · change getSlot 264 t ch &&& 0 = 0; simp
  have hri : ∀ t, getSlot 264 t (Nat.land (Nat.shiftRight ch KRON_SUB) MASK88_256) =
      if t < 256 then (getSlot 264 t ch / 2 ^ 88) % 2 ^ 88 else 0 := fun t =>
    getSlot_shiftRight_land_mask (W := 264) (k := 88) (m := 88) (N := 256) (by decide) getSlot_MASK88_256 t
  have hii : ∀ t, getSlot 264 t (Nat.land (Nat.shiftRight ch 176) MASK88_256) =
      if t < 256 then (getSlot 264 t ch / 2 ^ 176) % 2 ^ 88 else 0 := fun t =>
    getSlot_shiftRight_land_mask (W := 264) (k := 176) (m := 88) (N := 256) (by decide) getSlot_MASK88_256 t
  set rrV := Nat.land ch MASK88_256
  set riV := Nat.land (Nat.shiftRight ch KRON_SUB) MASK88_256
  set iiV := Nat.land (Nat.shiftRight ch 176) MASK88_256
  set rePosV := Nat.add (Nat.add rrV wIm36V) ov.sI_B92
  set reNegV := Nat.add (Nat.add iiV wRe36V) ov.sR_vec
  set cReV := Nat.land (Nat.shiftRight (Nat.sub rePosV reNegV) 12) MASK88_256
  set imPosV := Nat.add riV kB92_vec
  set imNegV := Nat.add wSum36V ov.sSum_vec
  set cImV := Nat.land (Nat.shiftRight (Nat.sub imPosV imNegV) 12) MASK88_256
  have hrePos : ∀ t, getSlot 264 t rePosV =
      if t < 256 then getSlot 264 t ch % 2 ^ 88 + ((getSlot 264 t wChunk / 2 ^ 88) % 2 ^ 88) * 2 ^ 36 + (sumAIm * 2 ^ 31 + BIAS_Q92) else 0 := fun t => by
    have h12 : ∀ u, getSlot 264 u (Nat.add rrV wIm36V) =
        if u < 256 then getSlot 264 u ch % 2 ^ 88 + ((getSlot 264 u wChunk / 2 ^ 88) % 2 ^ 88) * 2 ^ 36 else 0 := fun u => by
      rw [getSlot_add (fun v => by
        rw [hrr, hwIm36]; split_ifs with hv
        · have := (hchB v hv).1; have := (hwB v hv).2; omega
        · simp), hrr, hwIm36]; split_ifs <;> simp
    dsimp only [rePosV]
    rw [getSlot_add (fun u => by
      rw [h12, hsI92]; split_ifs with hu
      · have := (hchB u hu).1; have := (hwB u hu).2; rw [hBQ92]; omega
      · simp), h12, hsI92]; split_ifs <;> simp
  have hreNeg : ∀ t, getSlot 264 t reNegV =
      if t < 256 then (getSlot 264 t ch / 2 ^ 176) % 2 ^ 88 + (getSlot 264 t wChunk % 2 ^ 88) * 2 ^ 36 + sumARe * 2 ^ 31 else 0 := fun t => by
    have h12 : ∀ u, getSlot 264 u (Nat.add iiV wRe36V) =
        if u < 256 then (getSlot 264 u ch / 2 ^ 176) % 2 ^ 88 + (getSlot 264 u wChunk % 2 ^ 88) * 2 ^ 36 else 0 := fun u => by
      rw [getSlot_add (fun v => by
        rw [hii, hwRe36]; split_ifs with hv
        · have := (hchB v hv).2.2; have := (hwB v hv).1; omega
        · simp), hii, hwRe36]; split_ifs <;> simp
    dsimp only [reNegV]
    rw [getSlot_add (fun u => by
      rw [h12, hsRvec]; split_ifs with hu
      · have := (hchB u hu).2.2; have := (hwB u hu).1; omega
      · simp), h12, hsRvec]; split_ifs <;> simp
  have hreLe : ∀ t, getSlot 264 t reNegV ≤ getSlot 264 t rePosV := fun t => by
    rw [hrePos, hreNeg]; split_ifs with ht
    · have := (hchB t ht).2.2; have := (hwB t ht).1; rw [hBQ92]; omega
    · exact le_rfl
  have himPos : ∀ t, getSlot 264 t imPosV =
      if t < 256 then (getSlot 264 t ch / 2 ^ 88) % 2 ^ 88 + (kBaBc2 + BIAS_Q92) else 0 := fun t => by
    dsimp only [imPosV]
    rw [getSlot_add (fun u => by
      rw [hri, hkB92]; split_ifs with hu
      · have := (hchB u hu).2.1; rw [hBQ92]; omega
      · simp), hri, hkB92]; split_ifs <;> simp
  have himNeg : ∀ t, getSlot 264 t imNegV =
      if t < 256 then ((getSlot 264 t wChunk % 2 ^ 88) * 2 ^ 36 + ((getSlot 264 t wChunk / 2 ^ 88) % 2 ^ 88) * 2 ^ 36) + (sumARe * 2 ^ 31 + sumAIm * 2 ^ 31) else 0 := fun t => by
    dsimp only [imNegV]
    rw [getSlot_add (fun u => by
      rw [hwSum36, hsSum]; split_ifs with hu
      · have := (hwB u hu).1; have := (hwB u hu).2; omega
      · simp), hwSum36, hsSum]; split_ifs <;> simp
  have himLe : ∀ t, getSlot 264 t imNegV ≤ getSlot 264 t imPosV := fun t => by
    rw [himPos, himNeg]; split_ifs with ht
    · have := (hwB t ht).1; have := (hwB t ht).2; rw [hBQ92]; omega
    · exact le_rfl
  have hcRe : ∀ t, getSlot 264 t cReV = if t < 256 then (getSlot 264 t rePosV - getSlot 264 t reNegV) / 2 ^ 12 else 0 := fun t => by
    dsimp only [cReV]
    rw [getSlot_shiftRight_land_mask (W := 264) (k := 12) (m := 88) (N := 256) (by decide) getSlot_MASK88_256]
    split_ifs with ht
    · rw [getSlot_sub (by decide) hreLe t]
      have hlt : (getSlot 264 t rePosV - getSlot 264 t reNegV) / 2 ^ 12 < 2 ^ 88 := by
        rw [hrePos]; simp only [ht, ↓reduceIte]; have := (hchB t ht).1; have := (hwB t ht).2; rw [hBQ92]; omega
      exact Nat.mod_eq_of_lt hlt
    · rfl
  have hcIm : ∀ t, getSlot 264 t cImV = if t < 256 then (getSlot 264 t imPosV - getSlot 264 t imNegV) / 2 ^ 12 else 0 := fun t => by
    dsimp only [cImV]
    rw [getSlot_shiftRight_land_mask (W := 264) (k := 12) (m := 88) (N := 256) (by decide) getSlot_MASK88_256]
    split_ifs with ht
    · rw [getSlot_sub (by decide) himLe t]
      have hlt : (getSlot 264 t imPosV - getSlot 264 t imNegV) / 2 ^ 12 < 2 ^ 88 := by
        rw [himPos]; simp only [ht, ↓reduceIte]; have := (hchB t ht).2.1; rw [hBQ92]; omega
      exact Nat.mod_eq_of_lt hlt
    · rfl
  have hcReLt88 : ∀ t, getSlot 264 t cReV < 2 ^ 88 := fun t => by
    rw [hcRe]; split_ifs with ht
    · rw [hrePos]; simp only [ht, ↓reduceIte]; have := (hchB t ht).1; have := (hwB t ht).2; rw [hBQ92]; omega
    · decide
  have hcImLt88 : ∀ t, getSlot 264 t cImV < 2 ^ 88 := fun t => by
    rw [hcIm]; split_ifs with ht
    · rw [himPos]; simp only [ht, ↓reduceIte]; have := (hchB t ht).2.1; rw [hBQ92]; omega
    · decide
  have hresSlot : ∀ t, getSlot 264 t res = getSlot 264 t cReV + getSlot 264 t cImV * 2 ^ 132 := fun t => by
    have hsh : ∀ u, getSlot 264 u (Nat.shiftLeft cImV 132) = getSlot 264 u cImV * 2 ^ 132 :=
      getSlot_shiftLeft fun u => lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (hcImLt88 u) (by decide : 0 < 2 ^ 132)) (by decide)
    change getSlot 264 t (Nat.add cReV (Nat.shiftLeft cImV 132)) = _
    rw [getSlot_add (fun u => by rw [hsh]; have := hcReLt88 u; have := hcImLt88 u; omega), hsh]
  intro j
  have h132 := getSlot_264_to_132 j res
  have hlo : getSlot 132 (2 * j) res = getSlot 264 j cReV := by
    rw [h132.1, hresSlot, mul_comm (getSlot 264 j cImV), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (hcReLt88 j) (by decide))]
  have hhi : getSlot 132 (2 * j + 1) res = getSlot 264 j cImV := by
    rw [h132.2, hresSlot, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 132),
      Nat.div_eq_of_lt (lt_of_lt_of_le (hcReLt88 j) (by decide)), Nat.zero_add]
  refine ⟨fun hj => ?_, fun hge => ?_⟩
  · have hlt256 : j < 256 := hj
    have hr := hreLe j; rw [hrePos, hreNeg] at hr; simp only [hlt256, ↓reduceIte] at hr
    have hi := himLe j; rw [himPos, himNeg] at hi; simp only [hlt256, ↓reduceIte] at hi
    have hloEq : getSlot 132 (2 * j) res = ((getSlot 264 j ch % 2 ^ 88 + ((getSlot 264 j wChunk / 2 ^ 88) % 2 ^ 88) * 2 ^ 36 + (sumAIm * 2 ^ 31 + BIAS_Q92)) -
        ((getSlot 264 j ch / 2 ^ 176) % 2 ^ 88 + (getSlot 264 j wChunk % 2 ^ 88) * 2 ^ 36 + sumARe * 2 ^ 31)) / 2 ^ 12 := by
      rw [hlo, hcRe]; simp only [hlt256, ↓reduceIte]; rw [hrePos, hreNeg]; simp only [hlt256, ↓reduceIte]
    have hhiEq : getSlot 132 (2 * j + 1) res = (((getSlot 264 j ch / 2 ^ 88) % 2 ^ 88 + (kBaBc2 + BIAS_Q92)) -
        (((getSlot 264 j wChunk % 2 ^ 88) * 2 ^ 36 + ((getSlot 264 j wChunk / 2 ^ 88) % 2 ^ 88) * 2 ^ 36) + (sumARe * 2 ^ 31 + sumAIm * 2 ^ 31))) / 2 ^ 12 := by
      rw [hhi, hcIm]; simp only [hlt256, ↓reduceIte]; rw [himPos, himNeg]; simp only [hlt256, ↓reduceIte]
    have hB1 := hchB j hlt256; have hB2 := hwB j hlt256
    refine ⟨hr, hi, hloEq, hhiEq, ?_, ?_, ?_, ?_⟩
    · rw [hloEq, hBQ92]; omega
    · rw [hloEq, hBQ92]; omega
    · rw [hhiEq, hBQ92]; omega
    · rw [hhiEq, hBQ92]; omega
  · have hnot : ¬(j < 256) := Nat.not_lt.mpr hge
    rw [hlo, hhi, hcRe, hcIm]; simp only [hnot, ↓reduceIte, and_self]

/-- On any slot `j < 256` where `decodeSlotCN48` has no underflow, `decodeOrder256_132` equals
    `decodeSlotCN48 + (BIAS_80 - B48)` bit-for-bit in both coordinates! -/
private theorem decodeOrder256_132_eq_decodeSlotCN48 {raw wRaw kBaBc2 sumARe sumAIm : Nat}
    (hiiLt : raw / 2 ^ 176 < 2 ^ 88) (hwImLt : wRaw / 2 ^ 88 < 2 ^ 88)
    (hreOld : raw / 2 ^ 176 + KRON_BC * sumARe + KRON_BA * (wRaw % 2 ^ 88) ≤
      raw % 2 ^ 88 + KRON_BC * sumAIm + KRON_BA * (wRaw / 2 ^ 88) + B48_Q60)
    (himOld : KRON_BC * (sumARe + sumAIm) + KRON_BA * (wRaw % 2 ^ 88 + wRaw / 2 ^ 88) ≤
      (raw / 2 ^ 88) % 2 ^ 88 + kBaBc2 + B48_Q60) :
    let rr := raw % 2 ^ 88
    let ri := (raw / 2 ^ 88) % 2 ^ 88
    let ii := (raw / 2 ^ 176) % 2 ^ 88
    let wRe := wRaw % 2 ^ 88
    let wIm := (wRaw / 2 ^ 88) % 2 ^ 88
    let rePos := rr + wIm * 2 ^ 36 + (sumAIm * 2 ^ 31 + BIAS_Q92)
    let reNeg := ii + wRe * 2 ^ 36 + sumARe * 2 ^ 31
    let imPos := ri + (kBaBc2 + BIAS_Q92)
    let imNeg := (wRe * 2 ^ 36 + wIm * 2 ^ 36) + (sumARe * 2 ^ 31 + sumAIm * 2 ^ 31)
    let dec := decodeSlotCN48 kBaBc2 sumARe sumAIm wRe wIm raw
    (rePos - reNeg) / 2 ^ 12 = dec.re + (BIAS_80 - B48) ∧
    (imPos - imNeg) / 2 ^ 12 = dec.im + (BIAS_80 - B48) := by
  intro rr ri ii wRe wIm rePos reNeg imPos imNeg dec
  have hm88 : KRON_MASK88 = 2 ^ 88 - 1 := by unfold KRON_MASK88; norm_num
  have hba : KRON_BA = 2 ^ 36 := by unfold KRON_BA; decide
  have hbc : KRON_BC = 2 ^ 31 := by unfold KRON_BC; decide
  have hbq : BIAS_Q92 = B48_Q60 + (BIAS_80 - B48) * 2 ^ 12 := by
    unfold BIAS_Q92 B48_Q60 BIAS_80 B48; decide
  have hiiEq : ii = raw / 2 ^ 176 := Nat.mod_eq_of_lt hiiLt
  have hwImEq : wIm = wRaw / 2 ^ 88 := Nat.mod_eq_of_lt hwImLt
  have hdecRe : dec.re = ((rr + KRON_BC * sumAIm + KRON_BA * wIm + B48_Q60) -
      (raw / 2 ^ 176 + KRON_BC * sumARe + KRON_BA * wRe)) / 2 ^ 12 := by
    dsimp only [dec, decodeSlotCN48, rr, wRe, wIm]
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_shiftRight_div, hm88, nat_land_mask]
  have hdecIm : dec.im = ((ri + kBaBc2 + B48_Q60) -
      (KRON_BC * (sumARe + sumAIm) + KRON_BA * (wRe + wIm))) / 2 ^ 12 := by
    dsimp only [dec, decodeSlotCN48, ri, wRe, wIm]
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_shiftRight_div, hm88, nat_land_mask]
  rw [hdecRe, hdecIm]
  have hreEq : rePos - reNeg =
      ((rr + KRON_BC * sumAIm + KRON_BA * wIm + B48_Q60) -
        (raw / 2 ^ 176 + KRON_BC * sumARe + KRON_BA * wRe)) + (BIAS_80 - B48) * 2 ^ 12 := by
    dsimp only [rePos, reNeg]; rw [hiiEq, hbq, hba, hbc]
    rw [hba, hbc] at hreOld
    have h1 : rr + wIm * 2 ^ 36 + (sumAIm * 2 ^ 31 + (B48_Q60 + (BIAS_80 - B48) * 2 ^ 12)) =
        (rr + 2 ^ 31 * sumAIm + 2 ^ 36 * wIm + B48_Q60) + (BIAS_80 - B48) * 2 ^ 12 := by ring
    have h2 : raw / 2 ^ 176 + wRe * 2 ^ 36 + sumARe * 2 ^ 31 =
        raw / 2 ^ 176 + 2 ^ 31 * sumARe + 2 ^ 36 * wRe := by ring
    rw [h1, h2]
    rw [← hwImEq] at hreOld
    omega
  have himEq : imPos - imNeg =
      ((ri + kBaBc2 + B48_Q60) -
        (KRON_BC * (sumARe + sumAIm) + KRON_BA * (wRe + wIm))) + (BIAS_80 - B48) * 2 ^ 12 := by
    dsimp only [imPos, imNeg]; rw [hbq, hba, hbc]
    rw [hba, hbc] at himOld
    have h1 : ri + (kBaBc2 + (B48_Q60 + (BIAS_80 - B48) * 2 ^ 12)) =
        (ri + kBaBc2 + B48_Q60) + (BIAS_80 - B48) * 2 ^ 12 := by ring
    have h2 : (wRe * 2 ^ 36 + wIm * 2 ^ 36) + (sumARe * 2 ^ 31 + sumAIm * 2 ^ 31) =
        2 ^ 31 * (sumARe + sumAIm) + 2 ^ 36 * (wRe + wIm) := by ring
    rw [h1, h2]
    have hle : 2 ^ 31 * (sumARe + sumAIm) + 2 ^ 36 * (wRe + wIm) ≤ ri + kBaBc2 + B48_Q60 := by
      simpa only [← hwImEq] using himOld
    exact Nat.sub_add_comm hle
  exact ⟨by rw [hreEq, Nat.add_mul_div_right _ (BIAS_80 - B48) (by decide : 0 < 2 ^ 12)],
         by rw [himEq, Nat.add_mul_div_right _ (BIAS_80 - B48) (by decide : 0 < 2 ^ 12)]⟩

/-- Exact complex approximation of `decodeOrder256_132` at EVERY slot `s ≥ K - 1` (valid AND padding!),
    using `cRealOf 0 0 = -2 - 2i` for missing slots `s - k ≥ K + M - 1`. -/
private theorem decodeOrder256_132_complex_approx {K : Nat} {aRe aIm cRe cIm : Nat → Nat}
    {rr ri ii wRe wIm : Nat}
    (hrr : rr = ∑ k ∈ range K, aRe k * cRe k)
    (hri : ri = ∑ k ∈ range K, (aRe k * cIm k + aIm k * cRe k))
    (hii : ii = ∑ k ∈ range K, aIm k * cIm k)
    (hwR : wRe = ∑ k ∈ range K, cRe k)
    (hwI : wIm = ∑ k ∈ range K, cIm k)
    (hreLe : ii + wRe * 2 ^ 36 + (∑ k ∈ range K, aRe k) * 2 ^ 31 ≤
      rr + wIm * 2 ^ 36 + ((∑ k ∈ range K, aIm k) * 2 ^ 31 + BIAS_Q92))
    (himLe : (wRe * 2 ^ 36 + wIm * 2 ^ 36) + ((∑ k ∈ range K, aRe k) * 2 ^ 31 + (∑ k ∈ range K, aIm k) * 2 ^ 31) ≤
      ri + (Nat.mul (Nat.mul (Nat.mul 2 K) KRON_BA) KRON_BC + BIAS_Q92)) :
    let sumARe := ∑ k ∈ range K, aRe k
    let sumAIm := ∑ k ∈ range K, aIm k
    let kBaBc2 := Nat.mul (Nat.mul (Nat.mul 2 K) KRON_BA) KRON_BC
    let cRe80 : Nat := ((rr + wIm * 2 ^ 36 + (sumAIm * 2 ^ 31 + BIAS_Q92)) - (ii + wRe * 2 ^ 36 + sumARe * 2 ^ 31)) / 2 ^ 12
    let cIm80 : Nat := ((ri + (kBaBc2 + BIAS_Q92)) - ((wRe * 2 ^ 36 + wIm * 2 ^ 36) + (sumARe * 2 ^ 31 + sumAIm * 2 ^ 31))) / 2 ^ 12
    let exactC : ℂ := ∑ k ∈ range K, aRealOf (aRe k) (aIm k) * cRealOf (cRe k) (cIm k)
    |(((cRe80 : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R - exactC.re| ≤ 1 / Q48R ∧
    |(((cIm80 : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R - exactC.im| ≤ 1 / Q48R := by
  intro sumARe sumAIm kBaBc2 cRe80 cIm80 exactC
  have hQ60 : Q60R = Q30R * Q30R := by unfold Q60R Q30R; norm_num
  have hQ48_12 : Q48R * ((2 ^ 12 : Nat) : ℝ) = Q60R := by unfold Q48R Q48 Q60R; norm_num
  have hBQ : (BIAS_Q92 : ℝ) = (BIAS_80 : ℝ) * ((2 ^ 12 : Nat) : ℝ) := by unfold BIAS_Q92 BIAS_80; norm_num
  have hba : ((2 ^ 36 : Nat) : ℝ) = (KRON_BA : ℝ) := by unfold KRON_BA; norm_num
  have hbc : ((2 ^ 31 : Nat) : ℝ) = (KRON_BC : ℝ) := by unfold KRON_BC; norm_num
  have hreId : (((rr + wIm * 2 ^ 36 + (sumAIm * 2 ^ 31 + BIAS_Q92) : Nat) : ℝ) -
      ((ii + wRe * 2 ^ 36 + sumARe * 2 ^ 31 : Nat) : ℝ)) = (BIAS_Q92 : ℝ) + exactC.re * Q60R := by
    have hmul : exactC.re * Q60R = ∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) * ((cRe k : ℝ) - (KRON_BC : ℝ)) -
        ((aIm k : ℝ) - (KRON_BA : ℝ)) * ((cIm k : ℝ) - (KRON_BC : ℝ))) := by
      dsimp only [exactC]; rw [Complex.re_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [aRealOf, cRealOf]; rw [Complex.mul_re, hQ60]; field_simp [Q30R_pos.ne']
    rw [hmul, hrr, hii, hwR, hwI]
    simp only [sumARe, sumAIm, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, hba, hbc, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    have h1 : ∑ k ∈ range K, ((aRe k : ℝ) * (cRe k : ℝ) + (cIm k : ℝ) * (KRON_BA : ℝ) + (aIm k : ℝ) * (KRON_BC : ℝ) -
        ((aIm k : ℝ) * (cIm k : ℝ) + (cRe k : ℝ) * (KRON_BA : ℝ) + (aRe k : ℝ) * (KRON_BC : ℝ))) =
        ∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) * ((cRe k : ℝ) - (KRON_BC : ℝ)) -
          ((aIm k : ℝ) - (KRON_BA : ℝ)) * ((cIm k : ℝ) - (KRON_BC : ℝ))) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [← h1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have himId : (((ri + (kBaBc2 + BIAS_Q92) : Nat) : ℝ) -
      (((wRe * 2 ^ 36 + wIm * 2 ^ 36) + (sumARe * 2 ^ 31 + sumAIm * 2 ^ 31) : Nat) : ℝ)) =
      (BIAS_Q92 : ℝ) + exactC.im * Q60R := by
    have hmul : exactC.im * Q60R = ∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) * ((cIm k : ℝ) - (KRON_BC : ℝ)) +
        ((aIm k : ℝ) - (KRON_BA : ℝ)) * ((cRe k : ℝ) - (KRON_BC : ℝ))) := by
      dsimp only [exactC]; rw [Complex.im_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [aRealOf, cRealOf]; rw [Complex.mul_im, hQ60]; field_simp [Q30R_pos.ne']
    have hk2 : (kBaBc2 : ℝ) = ∑ _k ∈ range K, 2 * (KRON_BA : ℝ) * (KRON_BC : ℝ) := by
      dsimp only [kBaBc2]; simp only [nat_mul_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    rw [hmul, hri, hwR, hwI]
    simp only [sumARe, sumAIm, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, hba, hbc, hk2, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    have h1 : ∑ k ∈ range K, ((aRe k : ℝ) * (cIm k : ℝ) + (aIm k : ℝ) * (cRe k : ℝ) + 2 * (KRON_BA : ℝ) * (KRON_BC : ℝ) -
        ((cRe k : ℝ) * (KRON_BA : ℝ) + (cIm k : ℝ) * (KRON_BA : ℝ) + ((aRe k : ℝ) * (KRON_BC : ℝ) + (aIm k : ℝ) * (KRON_BC : ℝ)))) =
        ∑ k ∈ range K, (((aRe k : ℝ) - (KRON_BA : ℝ)) * ((cIm k : ℝ) - (KRON_BC : ℝ)) +
          ((aIm k : ℝ) - (KRON_BA : ℝ)) * ((cRe k : ℝ) - (KRON_BC : ℝ))) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [← h1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  constructor
  · set diffR := (rr + wIm * 2 ^ 36 + (sumAIm * 2 ^ 31 + BIAS_Q92)) - (ii + wRe * 2 ^ 36 + sumARe * 2 ^ 31)
    have hd := abs_nat_div_sub_le diffR (2 ^ 12) (by decide)
    have hdiffR : (diffR : ℝ) = (BIAS_Q92 : ℝ) + exactC.re * Q60R := by
      rw [Nat.cast_sub hreLe]; exact hreId
    have hval : (((cRe80 : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R - exactC.re =
        ((cRe80 : ℝ) - (diffR : ℝ) / ((2 ^ 12 : Nat) : ℝ)) / Q48R := by
      push_cast; rw [hdiffR, hBQ, ← hQ48_12]; field_simp [Q48R_pos.ne']; ring
    rw [hval, abs_div, abs_of_pos Q48R_pos]
    exact div_le_div_of_nonneg_right hd Q48R_pos.le
  · set diffI := (ri + (kBaBc2 + BIAS_Q92)) - ((wRe * 2 ^ 36 + wIm * 2 ^ 36) + (sumARe * 2 ^ 31 + sumAIm * 2 ^ 31))
    have hd := abs_nat_div_sub_le diffI (2 ^ 12) (by decide)
    have hdiffI : (diffI : ℝ) = (BIAS_Q92 : ℝ) + exactC.im * Q60R := by
      rw [Nat.cast_sub himLe]; exact himId
    have hval : (((cIm80 : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R - exactC.im =
        ((cIm80 : ℝ) - (diffI : ℝ) / ((2 ^ 12 : Nat) : ℝ)) / Q48R := by
      push_cast; rw [hdiffI, hBQ, ← hQ48_12]; field_simp [Q48R_pos.ne']; ring
    rw [hval, abs_div, abs_of_pos Q48R_pos]
    exact div_le_div_of_nonneg_right hd Q48R_pos.le

/-! ### 4c. Shared `6`-Order Taylor Scalars & `combineDecoded7_132` Soundness -/

/-- Exact magnitude and real-approximation bounds for the 6 Taylor scalars `s1..s6` shared by
    `combineDecoded7_132` and `buildRawPack256`, for ANY `z48 ≤ 5 * 2^45` (`z ≤ 5/8`). -/
private theorem taylorScalars6_spec {z48 : Nat} (hzLe : z48 ≤ 5 * 2 ^ 45) :
    let s1 := z48
    let s2 := Nat.shiftRight (Nat.mul s1 z48) 49
    let s3 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul s2 z48) 48) inv3_48N) 48
    let s4 := Nat.shiftRight (Nat.mul s3 z48) 50
    let s5 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul s4 z48) 48) inv5_48N) 48
    let s6 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul s5 z48) 48) inv6_48N) 48
    let z : ℝ := (z48 : ℝ) / Q48R
    (s1 ≤ 5 * 2 ^ 45 ∧ s2 ≤ 2 ^ 46 ∧ s3 ≤ 2 ^ 44 ∧ s4 ≤ 2 ^ 42 ∧ s5 ≤ 2 ^ 40 ∧ s6 ≤ 2 ^ 38) ∧
    |(s1 : ℝ) / Q48R - z| = 0 ∧
    |(s2 : ℝ) / Q48R - z ^ 2 / 2| ≤ 1 / Q48R ∧
    |(s3 : ℝ) / Q48R - z ^ 3 / 6| ≤ 2 / Q48R ∧
    |(s4 : ℝ) / Q48R - z ^ 4 / 24| ≤ 2 / Q48R ∧
    |(s5 : ℝ) / Q48R - z ^ 5 / 120| ≤ 2 / Q48R ∧
    |(s6 : ℝ) / Q48R - z ^ 6 / 720| ≤ 2 / Q48R := by
  intro s1 s2 s3 s4 s5 s6 z
  have hQ48Eq : ((2 ^ 48 : Nat) : ℝ) = Q48R := by unfold Q48R Q48; norm_num
  have hQ49Eq : ((2 ^ 49 : Nat) : ℝ) = 2 * Q48R := by unfold Q48R Q48; norm_num
  have hQ50Eq : ((2 ^ 50 : Nat) : ℝ) = 4 * Q48R := by unfold Q48R Q48; norm_num
  have hz0 : 0 ≤ z := by dsimp only [z]; positivity
  have hzR : z ≤ 5 / 8 := by
    dsimp only [z]; rw [div_le_iff₀ Q48R_pos]
    have h1 : (z48 : ℝ) ≤ ((5 * 2 ^ 45 : Nat) : ℝ) := by exact_mod_cast hzLe
    unfold Q48R Q48; push_cast at h1 ⊢; linarith
  have hs1B : s1 ≤ 5 * 2 ^ 45 := hzLe
  have hs2B : s2 ≤ 2 ^ 46 := by
    dsimp only [s2]; rw [nat_shiftRight_div, nat_mul_eq]
    calc s1 * z48 / 2 ^ 49 ≤ (5 * 2 ^ 45) * (5 * 2 ^ 45) / 2 ^ 49 :=
          Nat.div_le_div_right (Nat.mul_le_mul hs1B hzLe)
      _ ≤ 2 ^ 46 := by decide
  have hs3B : s3 ≤ 2 ^ 44 := by
    dsimp only [s3]; simp only [nat_shiftRight_div, nat_mul_eq]
    have h1 : s2 * z48 / 2 ^ 48 ≤ 2 ^ 46 * (5 * 2 ^ 45) / 2 ^ 48 :=
      Nat.div_le_div_right (Nat.mul_le_mul hs2B hzLe)
    calc (s2 * z48 / 2 ^ 48) * inv3_48N / 2 ^ 48 ≤ (2 ^ 46 * (5 * 2 ^ 45) / 2 ^ 48) * inv3_48N / 2 ^ 48 :=
          Nat.div_le_div_right (Nat.mul_le_mul_right _ h1)
      _ ≤ 2 ^ 44 := by unfold inv3_48N; decide
  have hs4B : s4 ≤ 2 ^ 42 := by
    dsimp only [s4]; rw [nat_shiftRight_div, nat_mul_eq]
    calc s3 * z48 / 2 ^ 50 ≤ 2 ^ 44 * (5 * 2 ^ 45) / 2 ^ 50 :=
          Nat.div_le_div_right (Nat.mul_le_mul hs3B hzLe)
      _ ≤ 2 ^ 42 := by decide
  have hs5B : s5 ≤ 2 ^ 40 := by
    dsimp only [s5]; simp only [nat_shiftRight_div, nat_mul_eq]
    have h1 : s4 * z48 / 2 ^ 48 ≤ 2 ^ 42 * (5 * 2 ^ 45) / 2 ^ 48 :=
      Nat.div_le_div_right (Nat.mul_le_mul hs4B hzLe)
    calc (s4 * z48 / 2 ^ 48) * inv5_48N / 2 ^ 48 ≤ (2 ^ 42 * (5 * 2 ^ 45) / 2 ^ 48) * inv5_48N / 2 ^ 48 :=
          Nat.div_le_div_right (Nat.mul_le_mul_right _ h1)
      _ ≤ 2 ^ 40 := by unfold inv5_48N; decide
  have hs6B : s6 ≤ 2 ^ 38 := by
    dsimp only [s6]; simp only [nat_shiftRight_div, nat_mul_eq]
    have h1 : s5 * z48 / 2 ^ 48 ≤ 2 ^ 40 * (5 * 2 ^ 45) / 2 ^ 48 :=
      Nat.div_le_div_right (Nat.mul_le_mul hs5B hzLe)
    calc (s5 * z48 / 2 ^ 48) * inv6_48N / 2 ^ 48 ≤ (2 ^ 40 * (5 * 2 ^ 45) / 2 ^ 48) * inv6_48N / 2 ^ 48 :=
          Nat.div_le_div_right (Nat.mul_le_mul_right _ h1)
      _ ≤ 2 ^ 38 := by unfold inv6_48N; decide
  -- Helper for `a * z48 >>> 48`:
  have hmul48 : ∀ (a : Nat), |(Nat.shiftRight (Nat.mul a z48) 48 : ℝ) / Q48R - ((a : ℝ) / Q48R) * z| ≤ 1 / Q48R := by
    intro a
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul a z48) 48
    rw [hQ48Eq, nat_mul_eq, Nat.cast_mul] at hsh
    have heq : (Nat.shiftRight (Nat.mul a z48) 48 : ℝ) / Q48R - ((a : ℝ) / Q48R) * z =
        ((Nat.shiftRight (Nat.mul a z48) 48 : ℝ) - (a : ℝ) * (z48 : ℝ) / Q48R) / Q48R := by dsimp only [z]; ring
    rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hsh Q48R_pos.le
  have hmulInv : ∀ (a invN : Nat) (d : ℝ), 0 < d → (a : ℝ) / Q48R ≤ 1 / 4 →
      |(invN : ℝ) / Q48R - 1 / d| ≤ 1 / Q48R →
      |(Nat.shiftRight (Nat.mul a invN) 48 : ℝ) / Q48R - ((a : ℝ) / Q48R) / d| ≤ 1.25 / Q48R := by
    intro a invN d hd ha hinv
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul a invN) 48
    rw [hQ48Eq, nat_mul_eq, Nat.cast_mul] at hsh
    have hA : |(Nat.shiftRight (Nat.mul a invN) 48 : ℝ) / Q48R - ((a : ℝ) / Q48R) * ((invN : ℝ) / Q48R)| ≤ 1 / Q48R := by
      have heq : (Nat.shiftRight (Nat.mul a invN) 48 : ℝ) / Q48R - ((a : ℝ) / Q48R) * ((invN : ℝ) / Q48R) =
          ((Nat.shiftRight (Nat.mul a invN) 48 : ℝ) - (a : ℝ) * (invN : ℝ) / Q48R) / Q48R := by ring
      rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hsh Q48R_pos.le
    have hB : |((a : ℝ) / Q48R) * ((invN : ℝ) / Q48R) - ((a : ℝ) / Q48R) / d| ≤ 0.25 / Q48R := by
      have heq : ((a : ℝ) / Q48R) * ((invN : ℝ) / Q48R) - ((a : ℝ) / Q48R) / d =
          ((a : ℝ) / Q48R) * ((invN : ℝ) / Q48R - 1 / d) := by ring
      rw [heq, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)]
      calc _ ≤ (1 / 4) * (1 / Q48R) := mul_le_mul ha hinv (abs_nonneg _) (by norm_num)
        _ = 0.25 / Q48R := by ring
    exact (abs_sub_le ((Nat.shiftRight (Nat.mul a invN) 48 : ℝ) / Q48R)
      (((a : ℝ) / Q48R) * ((invN : ℝ) / Q48R)) (((a : ℝ) / Q48R) / d)).trans (by
      have hnum : (1 : ℝ) / Q48R + 0.25 / Q48R = 1.25 / Q48R := by ring
      linarith only [hA, hB, hnum])
  have he2 : |(s2 : ℝ) / Q48R - z ^ 2 / 2| ≤ 1 / Q48R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul s1 z48) 49
    rw [hQ49Eq, nat_mul_eq, Nat.cast_mul] at hsh
    have heq : (s2 : ℝ) / Q48R - z ^ 2 / 2 = ((s2 : ℝ) - (s1 : ℝ) * (z48 : ℝ) / (2 * Q48R)) / Q48R := by
      dsimp only [s1, z]; field_simp [Q48R_pos.ne']
    rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hsh Q48R_pos.le
  have he3 : |(s3 : ℝ) / Q48R - z ^ 3 / 6| ≤ 2 / Q48R := by
    set p := Nat.shiftRight (Nat.mul s2 z48) 48
    have hpLe : (p : ℝ) / Q48R ≤ 1 / 4 := by
      have h1 : p ≤ 2 ^ 46 * (5 * 2 ^ 45) / 2 ^ 48 := by
        dsimp only [p]; rw [nat_shiftRight_div, nat_mul_eq]; exact Nat.div_le_div_right (Nat.mul_le_mul hs2B hzLe)
      have h2 : p ≤ 2 ^ 46 := h1.trans (by decide)
      rw [div_le_iff₀ Q48R_pos]; unfold Q48R Q48; have : (p : ℝ) ≤ (2 ^ 46 : Nat) := by exact_mod_cast h2
      push_cast at this ⊢; linarith
    have hinv3 : |(inv3_48N : ℝ) / Q48R - 1 / 3| ≤ 1 / Q48R := by unfold inv3_48N Q48R Q48; norm_num
    have hA := hmulInv p inv3_48N 3 (by norm_num) hpLe hinv3
    have hB : |(p : ℝ) / Q48R - z ^ 3 / 2| ≤ (1 + 5 / 8) / Q48R := by
      have h1 := hmul48 s2
      have h2 : |((s2 : ℝ) / Q48R) * z - z ^ 3 / 2| ≤ (5 / 8) / Q48R := by
        rw [show ((s2 : ℝ) / Q48R) * z - z ^ 3 / 2 = ((s2 : ℝ) / Q48R - z ^ 2 / 2) * z by ring,
          abs_mul, abs_of_nonneg hz0]
        calc _ ≤ (1 / Q48R) * (5 / 8) := mul_le_mul he2 hzR hz0 (div_nonneg zero_le_one Q48R_pos.le)
          _ = (5 / 8) / Q48R := by ring
      exact (abs_sub_le ((p : ℝ) / Q48R) (((s2 : ℝ) / Q48R) * z) (z ^ 3 / 2)).trans (by
        rw [add_div]; linarith only [h1, h2])
    have hC : |((p : ℝ) / Q48R) / 3 - z ^ 3 / 6| ≤ (1 + 5 / 8) / 3 / Q48R := by
      rw [show ((p : ℝ) / Q48R) / 3 - z ^ 3 / 6 = ((p : ℝ) / Q48R - z ^ 3 / 2) / 3 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc _ ≤ ((1 + 5 / 8) / Q48R) / 3 := div_le_div_of_nonneg_right hB (by norm_num)
        _ = (1 + 5 / 8) / 3 / Q48R := by ring
    exact (abs_sub_le ((s3 : ℝ) / Q48R) (((p : ℝ) / Q48R) / 3) (z ^ 3 / 6)).trans (by
      have hnum : (1.25 : ℝ) / Q48R + (1 + 5 / 8) / 3 / Q48R ≤ 2 / Q48R := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
      linarith only [hA, hC, hnum])
  have he4 : |(s4 : ℝ) / Q48R - z ^ 4 / 24| ≤ 2 / Q48R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul s3 z48) 50
    rw [hQ50Eq, nat_mul_eq, Nat.cast_mul] at hsh
    have hA : |(s4 : ℝ) / Q48R - ((s3 : ℝ) / Q48R) * z / 4| ≤ 1 / Q48R := by
      have heq : (s4 : ℝ) / Q48R - ((s3 : ℝ) / Q48R) * z / 4 =
          ((s4 : ℝ) - (s3 : ℝ) * (z48 : ℝ) / (4 * Q48R)) / Q48R := by dsimp only [z]; field_simp [Q48R_pos.ne']
      rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hsh Q48R_pos.le
    have hB : |((s3 : ℝ) / Q48R) * z / 4 - z ^ 4 / 24| ≤ (5 / 16) / Q48R := by
      rw [show ((s3 : ℝ) / Q48R) * z / 4 - z ^ 4 / 24 = ((s3 : ℝ) / Q48R - z ^ 3 / 6) * (z / 4) by ring,
        abs_mul, abs_of_nonneg (div_nonneg hz0 (by norm_num : (0 : ℝ) ≤ 4))]
      calc |(s3 : ℝ) / Q48R - z ^ 3 / 6| * (z / 4)
          ≤ (2 / Q48R) * (5 / 32) := mul_le_mul he3 (by linarith only [hzR])
            (div_nonneg hz0 (by norm_num : (0 : ℝ) ≤ 4)) (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) Q48R_pos.le)
        _ = (5 / 16) / Q48R := by ring
    exact (abs_sub_le ((s4 : ℝ) / Q48R) (((s3 : ℝ) / Q48R) * z / 4) (z ^ 4 / 24)).trans (by
      have hnum : (1 : ℝ) / Q48R + (5 / 16) / Q48R ≤ 2 / Q48R := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
      linarith only [hA, hB, hnum])
  have he5 : |(s5 : ℝ) / Q48R - z ^ 5 / 120| ≤ 2 / Q48R := by
    set p := Nat.shiftRight (Nat.mul s4 z48) 48
    have hpLe : (p : ℝ) / Q48R ≤ 1 / 4 := by
      have h1 : p ≤ 2 ^ 42 * (5 * 2 ^ 45) / 2 ^ 48 := by
        dsimp only [p]; rw [nat_shiftRight_div, nat_mul_eq]; exact Nat.div_le_div_right (Nat.mul_le_mul hs4B hzLe)
      have h2 : p ≤ 2 ^ 46 := h1.trans (by decide)
      rw [div_le_iff₀ Q48R_pos]; unfold Q48R Q48; have : (p : ℝ) ≤ (2 ^ 46 : Nat) := by exact_mod_cast h2
      push_cast at this ⊢; linarith
    have hinv5 : |(inv5_48N : ℝ) / Q48R - 1 / 5| ≤ 1 / Q48R := by unfold inv5_48N Q48R Q48; norm_num
    have hA := hmulInv p inv5_48N 5 (by norm_num) hpLe hinv5
    have hB : |(p : ℝ) / Q48R - z ^ 5 / 24| ≤ (1 + 5 / 4) / Q48R := by
      have h1 := hmul48 s4
      have h2 : |((s4 : ℝ) / Q48R) * z - z ^ 5 / 24| ≤ (5 / 4) / Q48R := by
        rw [show ((s4 : ℝ) / Q48R) * z - z ^ 5 / 24 = ((s4 : ℝ) / Q48R - z ^ 4 / 24) * z by ring,
          abs_mul, abs_of_nonneg hz0]
        calc _ ≤ (2 / Q48R) * (5 / 8) := mul_le_mul he4 hzR hz0 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) Q48R_pos.le)
          _ = (5 / 4) / Q48R := by ring
      exact (abs_sub_le ((p : ℝ) / Q48R) (((s4 : ℝ) / Q48R) * z) (z ^ 5 / 24)).trans (by
        rw [add_div]; linarith only [h1, h2])
    have hC : |((p : ℝ) / Q48R) / 5 - z ^ 5 / 120| ≤ (1 + 5 / 4) / 5 / Q48R := by
      rw [show ((p : ℝ) / Q48R) / 5 - z ^ 5 / 120 = ((p : ℝ) / Q48R - z ^ 5 / 24) / 5 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      calc _ ≤ ((1 + 5 / 4) / Q48R) / 5 := div_le_div_of_nonneg_right hB (by norm_num)
        _ = (1 + 5 / 4) / 5 / Q48R := by ring
    exact (abs_sub_le ((s5 : ℝ) / Q48R) (((p : ℝ) / Q48R) / 5) (z ^ 5 / 120)).trans (by
      have hnum : (1.25 : ℝ) / Q48R + (1 + 5 / 4) / 5 / Q48R ≤ 2 / Q48R := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
      linarith only [hA, hC, hnum])
  have he6 : |(s6 : ℝ) / Q48R - z ^ 6 / 720| ≤ 2 / Q48R := by
    set p := Nat.shiftRight (Nat.mul s5 z48) 48
    have hpLe : (p : ℝ) / Q48R ≤ 1 / 4 := by
      have h1 : p ≤ 2 ^ 40 * (5 * 2 ^ 45) / 2 ^ 48 := by
        dsimp only [p]; rw [nat_shiftRight_div, nat_mul_eq]; exact Nat.div_le_div_right (Nat.mul_le_mul hs5B hzLe)
      have h2 : p ≤ 2 ^ 46 := h1.trans (by decide)
      rw [div_le_iff₀ Q48R_pos]; unfold Q48R Q48; have : (p : ℝ) ≤ (2 ^ 46 : Nat) := by exact_mod_cast h2
      push_cast at this ⊢; linarith
    have hinv6 : |(inv6_48N : ℝ) / Q48R - 1 / 6| ≤ 1 / Q48R := by unfold inv6_48N Q48R Q48; norm_num
    have hA := hmulInv p inv6_48N 6 (by norm_num) hpLe hinv6
    have hB : |(p : ℝ) / Q48R - z ^ 6 / 120| ≤ (1 + 5 / 4) / Q48R := by
      have h1 := hmul48 s5
      have h2 : |((s5 : ℝ) / Q48R) * z - z ^ 6 / 120| ≤ (5 / 4) / Q48R := by
        rw [show ((s5 : ℝ) / Q48R) * z - z ^ 6 / 120 = ((s5 : ℝ) / Q48R - z ^ 5 / 120) * z by ring,
          abs_mul, abs_of_nonneg hz0]
        calc _ ≤ (2 / Q48R) * (5 / 8) := mul_le_mul he5 hzR hz0 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) Q48R_pos.le)
          _ = (5 / 4) / Q48R := by ring
      exact (abs_sub_le ((p : ℝ) / Q48R) (((s5 : ℝ) / Q48R) * z) (z ^ 6 / 120)).trans (by
        rw [add_div]; linarith only [h1, h2])
    have hC : |((p : ℝ) / Q48R) / 6 - z ^ 6 / 720| ≤ (1 + 5 / 4) / 6 / Q48R := by
      rw [show ((p : ℝ) / Q48R) / 6 - z ^ 6 / 720 = ((p : ℝ) / Q48R - z ^ 6 / 120) / 6 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      calc _ ≤ ((1 + 5 / 4) / Q48R) / 6 := div_le_div_of_nonneg_right hB (by norm_num)
        _ = (1 + 5 / 4) / 6 / Q48R := by ring
    exact (abs_sub_le ((s6 : ℝ) / Q48R) (((p : ℝ) / Q48R) / 6) (z ^ 6 / 720)).trans (by
      have hnum : (1.25 : ℝ) / Q48R + (1 + 5 / 4) / 6 / Q48R ≤ 2 / Q48R := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
      linarith only [hA, hC, hnum])
  exact ⟨⟨hs1B, hs2B, hs3B, hs4B, hs5B, hs6B⟩, by simp [s1, z], he2, he3, he4, he5, he6⟩

/-- Exact bias-cancellation rounding bound for `(val * s / 2^48)` when `val` is biased by `Bmul * 2^48`
    (instantiated with `Bmul = 2^10` for `VB = 2^58` and `Bmul = 2^32` for `BIAS_80 = 2^80`). -/
private theorem scaled_bias_err (val s Bmul : Nat) :
    |((val * s / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s * Bmul : Nat) : ℝ) / Q48R -
      (((val : ℝ) - ((Bmul * 2 ^ 48 : Nat) : ℝ)) / Q48R) * ((s : ℝ) / Q48R)| ≤ 1 / Q48R := by
  have hdiv := abs_nat_div_sub_le (val * s) (2 ^ 48) (by decide)
  have hQ : ((2 ^ 48 : Nat) : ℝ) = Q48R := by unfold Q48R Q48; norm_num
  rw [hQ] at hdiv
  have heq : ((val * s / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s * Bmul : Nat) : ℝ) / Q48R -
      (((val : ℝ) - ((Bmul * 2 ^ 48 : Nat) : ℝ)) / Q48R) * ((s : ℝ) / Q48R) =
      (((val * s / 2 ^ 48 : Nat) : ℝ) - ((val * s : Nat) : ℝ) / Q48R) / Q48R := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hQ]; field_simp [Q48R_pos.ne']; ring
  rw [heq, abs_div, abs_of_pos Q48R_pos]
  exact div_le_div_of_nonneg_right hdiv Q48R_pos.le

private theorem getSlot_MASK80_2 (j : Nat) :
    getSlot 128 j MASK80_2 = if j < 2 then 2 ^ 80 - 1 else 0 := by
  have hM : MASK80_2 = (2 ^ 80 - 1) + (2 ^ 80 - 1) * 2 ^ 128 := by
    unfold MASK80_2 ONES2 onesLanes MASK80; decide
  rw [hM]; unfold getSlot
  match j with
  | 0 =>
    simp only [Nat.mul_zero, pow_zero, Nat.div_one, show (0 : Nat) < 2 by decide, ↓reduceIte,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by decide : 2 ^ 80 - 1 < 2 ^ 128)]
  | 1 =>
    simp only [Nat.mul_one, show (1 : Nat) < 2 by decide, ↓reduceIte]
    rw [Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 128), Nat.div_eq_of_lt (by decide : 2 ^ 80 - 1 < 2 ^ 128),
      Nat.zero_add, Nat.mod_eq_of_lt (by decide : 2 ^ 80 - 1 < 2 ^ 128)]
  | k + 2 =>
    have hnot : ¬(k + 2 < 2) := by omega
    simp only [hnot, ↓reduceIte]
    have hlt : (2 ^ 80 - 1) + (2 ^ 80 - 1) * 2 ^ 128 < 2 ^ (128 * (k + 2)) :=
      lt_of_lt_of_le (by decide : (2 ^ 80 - 1) + (2 ^ 80 - 1) * 2 ^ 128 < 2 ^ (128 * 2))
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

private theorem getSlot_BIAS4_2 (j : Nat) :
    getSlot 128 j BIAS4_2 = if j < 2 then 4 * VB else 0 := by
  have hB : BIAS4_2 = 4 * VB + 4 * VB * 2 ^ 128 := by
    unfold BIAS4_2 ONES2 onesLanes VB; decide
  rw [hB]; unfold getSlot
  match j with
  | 0 =>
    simp only [Nat.mul_zero, pow_zero, Nat.div_one, show (0 : Nat) < 2 by decide, ↓reduceIte,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by unfold VB; decide : 4 * VB < 2 ^ 128)]
  | 1 =>
    simp only [Nat.mul_one, show (1 : Nat) < 2 by decide, ↓reduceIte]
    rw [Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 128), Nat.div_eq_of_lt (by unfold VB; decide : 4 * VB < 2 ^ 128),
      Nat.zero_add, Nat.mod_eq_of_lt (by unfold VB; decide : 4 * VB < 2 ^ 128)]
  | k + 2 =>
    have hnot : ¬(k + 2 < 2) := by omega
    simp only [hnot, ↓reduceIte]
    have hlt : 4 * VB + 4 * VB * 2 ^ 128 < 2 ^ (128 * (k + 2)) :=
      lt_of_lt_of_le (by unfold VB; decide : 4 * VB + 4 * VB * 2 ^ 128 < 2 ^ (128 * 2))
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

private theorem twoLane_scale_eq {r im s : Nat} (hr : r < 2 ^ 60) (him : im < 2 ^ 60) (hs : s < 2 ^ 48) :
    let v := Nat.add r (Nat.shiftLeft im 128)
    let q := Nat.land (Nat.shiftRight (Nat.mul v s) 48) MASK80_2
    ∀ j, getSlot 128 j q = if j = 0 then r * s / 2 ^ 48 else if j = 1 then im * s / 2 ^ 48 else 0 := by
  intro v q
  have hv : ∀ t, getSlot 128 t v = if t = 0 then r else if t = 1 then im else 0 := by
    intro t; dsimp only [v]; rw [nat_add_eq, nat_shiftLeft_mul]; unfold getSlot
    match t with
    | 0 =>
      simp only [Nat.mul_zero, pow_zero, Nat.div_one, ↓reduceIte,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le hr (by decide : 2 ^ 60 ≤ 2 ^ 128))]
    | 1 =>
      simp only [Nat.mul_one, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      rw [Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 128),
        Nat.div_eq_of_lt (lt_of_lt_of_le hr (by decide : 2 ^ 60 ≤ 2 ^ 128)),
        Nat.zero_add, Nat.mod_eq_of_lt (lt_of_lt_of_le him (by decide : 2 ^ 60 ≤ 2 ^ 128))]
    | k + 2 =>
      simp only [show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ↓reduceIte]
      have hlt : r + im * 2 ^ 128 < 2 ^ (128 * (k + 2)) := by
        have h1 : r + im * 2 ^ 128 < 2 ^ 256 := by omega
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
  have hmul : ∀ t, getSlot 128 t (Nat.mul v s) = if t = 0 then r * s else if t = 1 then im * s else 0 := fun t => by
    rw [getSlot_mul_const (fun u => by
      rw [hv]; split_ifs
      · exact lt_of_lt_of_le (Nat.mul_lt_mul'' hr hs) (by decide)
      · exact lt_of_lt_of_le (Nat.mul_lt_mul'' him hs) (by decide)
      · simp), hv]; split_ifs <;> simp
  intro j; dsimp only [q]
  rw [getSlot_shiftRight_land_mask (W := 128) (k := 48) (m := 80) (N := 2) (by decide) getSlot_MASK80_2 j, hmul j]
  match j with
  | 0 =>
    simp only [show (0 : Nat) < 2 by decide, ↓reduceIte]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (lt_of_lt_of_le (Nat.mul_lt_mul'' hr hs) (by decide)))
  | 1 =>
    simp only [show (1 : Nat) < 2 by decide, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (lt_of_lt_of_le (Nat.mul_lt_mul'' him hs) (by decide)))
  | k + 2 => simp [show ¬(k + 2 < 2) by omega]

private def chunks7Get (dec : Chunks7) : Nat → Nat
  | 0 => dec.b0
  | 1 => dec.b1
  | 2 => dec.b2
  | 3 => dec.b3
  | 4 => dec.b4
  | 5 => dec.b5
  | _ => dec.b6

/-- Helper: extract the `r`-th `VB`-biased coordinate from `dec` in `combineDecoded7_132`. -/
private theorem combineDecoded7_get2_eq {b d : Nat} {c : ℂ} (hnorm : ‖c‖ ≤ 1011)
    (hre : c.re = (((getSlot 132 (2 * d) b : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R)
    (him : c.im = (((getSlot 132 (2 * d + 1) b : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R) :
    let slot := Nat.land (Nat.shiftRight b (Nat.mul d KRON_SLOT)) MASK264
    let r := Nat.sub (Nat.land slot MASK132) (Nat.sub BIAS_80 VB)
    let im := Nat.sub (Nat.shiftRight slot 132) (Nat.sub BIAS_80 VB)
    r < 2 ^ 59 ∧ im < 2 ^ 59 ∧
    ((r : ℝ) - (VB : ℝ)) / Q48R = c.re ∧ ((im : ℝ) - (VB : ℝ)) / Q48R = c.im := by
  intro slot r im
  have hslot : slot = getSlot 264 d b := by
    dsimp only [slot, MASK264]; rw [nat_mul_eq]; exact (getSlot_264_eq_land_shiftRight d b).symm
  have h132 := getSlot_264_to_132 d b
  have hlo : Nat.land slot MASK132 = getSlot 132 (2 * d) b := by
    rw [hslot, show MASK132 = 2 ^ 132 - 1 by unfold MASK132; rw [nat_sub_eq, nat_shiftLeft_mul, one_mul],
      nat_land_mask, h132.1]
  have hhi : Nat.shiftRight slot 132 = getSlot 132 (2 * d + 1) b := by
    rw [hslot, nat_shiftRight_div, h132.2]
  have hreAbs : |c.re| ≤ 1011 := (Complex.abs_re_le_norm c).trans hnorm
  have himAbs : |c.im| ≤ 1011 := (Complex.abs_im_le_norm c).trans hnorm
  have hcoord : ∀ (v : Nat) (x : ℝ), x = (((v : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R → |x| ≤ 1011 →
      Nat.sub v (Nat.sub BIAS_80 VB) < 2 ^ 59 ∧
      ((Nat.sub v (Nat.sub BIAS_80 VB) : ℝ) - (VB : ℝ)) / Q48R = x := by
    intro v x hx habs
    have hdiff : |(v : ℝ) - (BIAS_80 : ℝ)| ≤ 1011 * Q48R := by
      have h1 : |x| * Q48R ≤ 1011 * Q48R := mul_le_mul_of_nonneg_right habs Q48R_pos.le
      rw [hx, abs_div, abs_of_pos Q48R_pos, div_mul_cancel₀ _ Q48R_pos.ne'] at h1
      simpa using h1
    have hloR : (BIAS_80 : ℝ) - (VB : ℝ) ≤ (v : ℝ) := by
      have h1 := (abs_le.mp hdiff).1
      have hVB : 1011 * Q48R ≤ (VB : ℝ) := by unfold Q48R Q48 VB; norm_num
      linarith
    have hhiR : (v : ℝ) < ((BIAS_80 - VB : Nat) : ℝ) + (2 ^ 59 : ℝ) := by
      have h1 := (abs_le.mp hdiff).2
      have hge : VB ≤ BIAS_80 := by unfold VB BIAS_80; decide
      rw [Nat.cast_sub hge]
      have hVB : 1011 * Q48R + (VB : ℝ) < (2 ^ 59 : ℝ) := by unfold Q48R Q48 VB; norm_num
      linarith
    have hge : VB ≤ BIAS_80 := by unfold VB BIAS_80; decide
    have hleN : BIAS_80 - VB ≤ v := by
      have hR : ((BIAS_80 - VB : Nat) : ℝ) ≤ (v : ℝ) := by rw [Nat.cast_sub hge]; exact hloR
      exact_mod_cast hR
    have hltN : v - (BIAS_80 - VB) < 2 ^ 59 := by
      have hR : ((v - (BIAS_80 - VB) : Nat) : ℝ) < ((2 ^ 59 : Nat) : ℝ) := by
        rw [Nat.cast_sub hleN]; push_cast; linarith
      exact_mod_cast hR
    refine ⟨by simpa [nat_sub_eq] using hltN, ?_⟩
    rw [nat_sub_eq, nat_sub_eq, Nat.cast_sub hleN, Nat.cast_sub hge, hx]
    push_cast; ring
  have hR := hcoord (getSlot 132 (2 * d) b) c.re hre hreAbs
  have hI := hcoord (getSlot 132 (2 * d + 1) b) c.im him himAbs
  dsimp only [r, im]; rw [hlo, hhi]
  exact ⟨hR.1, hI.1, hR.2, hI.2⟩

/-- Soundness of `combineDecoded7_132` (used in `checkOneSampleFallback` and `checkLeafScalar132`):
    approximates `∑_{r=0}^6 (-i zR)^r / r! * c r` within `30000 / Q48R`. -/
private theorem combineDecoded7_132_spec {d zMag48 : Nat} {dNeg : Bool} {zR : ℝ}
    {dec : Chunks7} {c : Nat → ℂ}
    (hzSign : zR = if dNeg then -|zR| else |zR|)
    (hzLe : |zR| ≤ 1 / 2)
    (hzMagErr : abs ((zMag48 : ℝ) / Q48R - |zR|) ≤ 1 / Q48R)
    (hzMagLe : zMag48 ≤ Q48 / 2)
    (hcNorm : ∀ r < 7, ‖c r‖ ≤ 1011)
    (hcEq : ∀ r < 7,
      (c r).re = (((getSlot 132 (2 * d) (chunks7Get dec r) : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R ∧
      (c r).im = (((getSlot 132 (2 * d + 1) (chunks7Get dec r) : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R) :
    ‖cn48Val (combineDecoded7_132 (Nat.mul d KRON_SLOT) dNeg zMag48 dec) -
      ∑ r ∈ range 7, ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c r‖ ≤ 30000 / Q48R := by
  have hz58 : zMag48 ≤ 5 * 2 ^ 45 := hzMagLe.trans (by unfold Q48; decide)
  set s1 := zMag48
  set s2 := Nat.shiftRight (Nat.mul s1 zMag48) 49
  set s3 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul s2 zMag48) 48) inv3_48N) 48
  set s4 := Nat.shiftRight (Nat.mul s3 zMag48) 50
  set s5 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul s4 zMag48) 48) inv5_48N) 48
  set s6 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul s5 zMag48) 48) inv6_48N) 48
  have hS := taylorScalars6_spec hz58
  obtain ⟨⟨hs1B, hs2B, hs3B, hs4B, hs5B, hs6B⟩, hs1E, hs2E, hs3E, hs4E, hs5E, hs6E⟩ := hS
  change s1 ≤ 5 * 2 ^ 45 at hs1B; change s2 ≤ 2 ^ 46 at hs2B; change s3 ≤ 2 ^ 44 at hs3B
  change s4 ≤ 2 ^ 42 at hs4B; change s5 ≤ 2 ^ 40 at hs5B; change s6 ≤ 2 ^ 38 at hs6B
  -- Extract the 7 `VB`-biased pairs `(r_k, i_k)` via `combineDecoded7_get2_eq`:
  let getR (k : Nat) : Nat :=
    Nat.sub (Nat.land (Nat.land (Nat.shiftRight (chunks7Get dec k) (Nat.mul d KRON_SLOT)) MASK264) MASK132) (Nat.sub BIAS_80 VB)
  let getI (k : Nat) : Nat :=
    Nat.sub (Nat.shiftRight (Nat.land (Nat.shiftRight (chunks7Get dec k) (Nat.mul d KRON_SLOT)) MASK264) 132) (Nat.sub BIAS_80 VB)
  have hG : ∀ k < 7, getR k < 2 ^ 59 ∧ getI k < 2 ^ 59 ∧
      ((getR k : ℝ) - (VB : ℝ)) / Q48R = (c k).re ∧ ((getI k : ℝ) - (VB : ℝ)) / Q48R = (c k).im := fun k hk =>
    combineDecoded7_get2_eq (hcNorm k hk) (hcEq k hk).1 (hcEq k hk).2
  have hRlt : ∀ k < 7, getR k < 2 ^ 60 := fun k hk => (hG k hk).1.trans (by decide)
  have hIlt : ∀ k < 7, getI k < 2 ^ 60 := fun k hk => (hG k hk).2.1.trans (by decide)
  -- Express `combineDecoded7_132` explicitly in terms of `getR, getI, s1..s6`:
  set v0 := Nat.add (getR 0) (Nat.shiftLeft (getI 0) 128)
  set v1 := Nat.add (getR 1) (Nat.shiftLeft (getI 1) 128)
  set v2 := Nat.add (getR 2) (Nat.shiftLeft (getI 2) 128)
  set v3 := Nat.add (getR 3) (Nat.shiftLeft (getI 3) 128)
  set v4 := Nat.add (getR 4) (Nat.shiftLeft (getI 4) 128)
  set v5 := Nat.add (getR 5) (Nat.shiftLeft (getI 5) 128)
  set v6 := Nat.add (getR 6) (Nat.shiftLeft (getI 6) 128)
  set q1 := Nat.land (Nat.shiftRight (Nat.mul v1 s1) 48) MASK80_2
  set q2 := Nat.land (Nat.shiftRight (Nat.mul v2 s2) 48) MASK80_2
  set q3 := Nat.land (Nat.shiftRight (Nat.mul v3 s3) 48) MASK80_2
  set q4 := Nat.land (Nat.shiftRight (Nat.mul v4 s4) 48) MASK80_2
  set q5 := Nat.land (Nat.shiftRight (Nat.mul v5 s5) 48) MASK80_2
  set q6 := Nat.land (Nat.shiftRight (Nat.mul v6 s6) 48) MASK80_2
  have hq1 := twoLane_scale_eq (hRlt 1 (by decide)) (hIlt 1 (by decide)) (hs1B.trans_lt (by decide))
  have hq2 := twoLane_scale_eq (hRlt 2 (by decide)) (hIlt 2 (by decide)) (hs2B.trans_lt (by decide))
  have hq3 := twoLane_scale_eq (hRlt 3 (by decide)) (hIlt 3 (by decide)) (hs3B.trans_lt (by decide))
  have hq4 := twoLane_scale_eq (hRlt 4 (by decide)) (hIlt 4 (by decide)) (hs4B.trans_lt (by decide))
  have hq5 := twoLane_scale_eq (hRlt 5 (by decide)) (hIlt 5 (by decide)) (hs5B.trans_lt (by decide))
  have hq6 := twoLane_scale_eq (hRlt 6 (by decide)) (hIlt 6 (by decide)) (hs6B.trans_lt (by decide))
  have hv0 : ∀ j, getSlot 128 j v0 = if j = 0 then getR 0 else if j = 1 then getI 0 else 0 := by
    intro j; dsimp only [v0]; rw [nat_add_eq, nat_shiftLeft_mul]; unfold getSlot
    match j with
    | 0 =>
      simp only [Nat.mul_zero, pow_zero, Nat.div_one, ↓reduceIte,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ((hRlt 0 (by decide)).trans (by decide : 2 ^ 60 < 2 ^ 128))]
    | 1 =>
      simp only [Nat.mul_one, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      rw [Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 128),
        Nat.div_eq_of_lt ((hRlt 0 (by decide)).trans (by decide : 2 ^ 60 < 2 ^ 128)),
        Nat.zero_add, Nat.mod_eq_of_lt ((hIlt 0 (by decide)).trans (by decide : 2 ^ 60 < 2 ^ 128))]
    | k + 2 =>
      simp only [show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ↓reduceIte]
      have hlt : getR 0 + getI 0 * 2 ^ 128 < 2 ^ (128 * (k + 2)) := by
        have h1 := hRlt 0 (by decide); have h2 := hIlt 0 (by decide)
        exact lt_of_lt_of_le (by omega : getR 0 + getI 0 * 2 ^ 128 < 2 ^ 256) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
  -- Lane bounds for `evenV` and `oddV`:
  have hVB : VB = 2 ^ 58 := by unfold VB; decide
  have hqB : ∀ (a s : Nat), a < 2 ^ 59 → s ≤ 2 ^ 47 → a * s / 2 ^ 48 < 2 ^ 58 := fun a s ha hs =>
    Nat.div_lt_of_lt_mul (calc a * s ≤ (2 ^ 59 - 1) * 2 ^ 47 := Nat.mul_le_mul (by omega) hs
      _ < 2 ^ 58 * 2 ^ 48 := by decide)
  have hq2B0 : getR 2 * s2 / 2 ^ 48 < VB := by rw [hVB]; exact hqB _ _ (hG 2 (by decide)).1 (hs2B.trans (by decide))
  have hq2B1 : getI 2 * s2 / 2 ^ 48 < VB := by rw [hVB]; exact hqB _ _ (hG 2 (by decide)).2.1 (hs2B.trans (by decide))
  have hq3B0 : getR 3 * s3 / 2 ^ 48 < VB := by rw [hVB]; exact hqB _ _ (hG 3 (by decide)).1 (hs3B.trans (by decide))
  have hq3B1 : getI 3 * s3 / 2 ^ 48 < VB := by rw [hVB]; exact hqB _ _ (hG 3 (by decide)).2.1 (hs3B.trans (by decide))
  have hq6B0 : getR 6 * s6 / 2 ^ 48 < VB := by rw [hVB]; exact hqB _ _ (hG 6 (by decide)).1 (hs6B.trans (by decide))
  have hq6B1 : getI 6 * s6 / 2 ^ 48 < VB := by rw [hVB]; exact hqB _ _ (hG 6 (by decide)).2.1 (hs6B.trans (by decide))
  have hq1B0 : getR 1 * s1 / 2 ^ 48 < 2 ^ 59 :=
    Nat.div_lt_of_lt_mul (calc getR 1 * s1 ≤ (2 ^ 59 - 1) * (5 * 2 ^ 45) := Nat.mul_le_mul (by have := (hG 1 (by decide)).1; omega) hs1B
      _ < 2 ^ 59 * 2 ^ 48 := by decide)
  have hq1B1 : getI 1 * s1 / 2 ^ 48 < 2 ^ 59 :=
    Nat.div_lt_of_lt_mul (calc getI 1 * s1 ≤ (2 ^ 59 - 1) * (5 * 2 ^ 45) := Nat.mul_le_mul (by have := (hG 1 (by decide)).2.1; omega) hs1B
      _ < 2 ^ 59 * 2 ^ 48 := by decide)
  have hq4B0 : getR 4 * s4 / 2 ^ 48 < VB := by rw [hVB]; exact hqB _ _ (hG 4 (by decide)).1 (hs4B.trans (by decide))
  have hq4B1 : getI 4 * s4 / 2 ^ 48 < VB := by rw [hVB]; exact hqB _ _ (hG 4 (by decide)).2.1 (hs4B.trans (by decide))
  have hq5B0 : getR 5 * s5 / 2 ^ 48 < VB := by rw [hVB]; exact hqB _ _ (hG 5 (by decide)).1 (hs5B.trans (by decide))
  have hq5B1 : getI 5 * s5 / 2 ^ 48 < VB := by rw [hVB]; exact hqB _ _ (hG 5 (by decide)).2.1 (hs5B.trans (by decide))
  set evenV := Nat.sub (Nat.add (Nat.add v0 q4) BIAS4_2) (Nat.add q2 q6)
  set oddV := Nat.sub (Nat.add (Nat.add q1 q5) BIAS4_2) q3
  set eBias := Nat.sub (Nat.add FIVE_VB (Nat.shiftLeft s4 10)) (Nat.shiftLeft (Nat.add s2 s6) 10)
  set oBias := Nat.sub (Nat.add FOUR_VB (Nat.shiftLeft (Nat.add s1 s5) 10)) (Nat.shiftLeft s3 10)
  have hevenSlot : ∀ j, getSlot 128 j evenV =
      if j = 0 then (getR 0 + getR 4 * s4 / 2 ^ 48 + 4 * VB) - (getR 2 * s2 / 2 ^ 48 + getR 6 * s6 / 2 ^ 48)
      else if j = 1 then (getI 0 + getI 4 * s4 / 2 ^ 48 + 4 * VB) - (getI 2 * s2 / 2 ^ 48 + getI 6 * s6 / 2 ^ 48)
      else 0 := by
    have hL1 : ∀ j, getSlot 128 j (Nat.add v0 q4) =
        if j = 0 then getR 0 + getR 4 * s4 / 2 ^ 48 else if j = 1 then getI 0 + getI 4 * s4 / 2 ^ 48 else 0 := fun j => by
      rw [getSlot_add (fun t => by rw [hv0, hq4]; split_ifs <;> (have := hRlt 0 (by decide); have := hIlt 0 (by decide); rw [hVB] at hq4B0 hq4B1; omega)), hv0, hq4]
      split_ifs <;> simp
    have hL : ∀ j, getSlot 128 j (Nat.add (Nat.add v0 q4) BIAS4_2) =
        if j = 0 then getR 0 + getR 4 * s4 / 2 ^ 48 + 4 * VB else if j = 1 then getI 0 + getI 4 * s4 / 2 ^ 48 + 4 * VB else 0 := fun j => by
      rw [getSlot_add (fun t => by
        rw [hL1, getSlot_BIAS4_2]; match t with
        | 0 => simp; have := hRlt 0 (by decide); rw [hVB] at hq4B0 ⊢; omega
        | 1 => simp; have := hIlt 0 (by decide); rw [hVB] at hq4B1 ⊢; omega
        | k + 2 => simp [show ¬(k + 2 < 2) by omega]), hL1, getSlot_BIAS4_2]
      match j with | 0 => simp | 1 => simp | k + 2 => simp [show ¬(k + 2 < 2) by omega]
    have hR : ∀ j, getSlot 128 j (Nat.add q2 q6) =
        if j = 0 then getR 2 * s2 / 2 ^ 48 + getR 6 * s6 / 2 ^ 48 else if j = 1 then getI 2 * s2 / 2 ^ 48 + getI 6 * s6 / 2 ^ 48 else 0 := fun j => by
      rw [getSlot_add (fun t => by rw [hq2, hq6]; split_ifs <;> (rw [hVB] at hq2B0 hq2B1 hq6B0 hq6B1; omega)), hq2, hq6]
      split_ifs <;> simp
    intro j; dsimp only [evenV]
    rw [getSlot_sub (by decide) (fun t => by rw [hL, hR]; split_ifs <;> omega), hL, hR]
    split_ifs <;> simp
  have hoddSlot : ∀ j, getSlot 128 j oddV =
      if j = 0 then (getR 1 * s1 / 2 ^ 48 + getR 5 * s5 / 2 ^ 48 + 4 * VB) - getR 3 * s3 / 2 ^ 48
      else if j = 1 then (getI 1 * s1 / 2 ^ 48 + getI 5 * s5 / 2 ^ 48 + 4 * VB) - getI 3 * s3 / 2 ^ 48
      else 0 := by
    have hL1 : ∀ j, getSlot 128 j (Nat.add q1 q5) =
        if j = 0 then getR 1 * s1 / 2 ^ 48 + getR 5 * s5 / 2 ^ 48 else if j = 1 then getI 1 * s1 / 2 ^ 48 + getI 5 * s5 / 2 ^ 48 else 0 := fun j => by
      rw [getSlot_add (fun t => by rw [hq1, hq5]; split_ifs <;> (rw [hVB] at hq5B0 hq5B1; omega)), hq1, hq5]
      split_ifs <;> simp
    have hL : ∀ j, getSlot 128 j (Nat.add (Nat.add q1 q5) BIAS4_2) =
        if j = 0 then getR 1 * s1 / 2 ^ 48 + getR 5 * s5 / 2 ^ 48 + 4 * VB else if j = 1 then getI 1 * s1 / 2 ^ 48 + getI 5 * s5 / 2 ^ 48 + 4 * VB else 0 := fun j => by
      rw [getSlot_add (fun t => by
        rw [hL1, getSlot_BIAS4_2]; match t with
        | 0 => simp; rw [hVB] at hq5B0 ⊢; omega
        | 1 => simp; rw [hVB] at hq5B1 ⊢; omega
        | k + 2 => simp [show ¬(k + 2 < 2) by omega]), hL1, getSlot_BIAS4_2]
      match j with | 0 => simp | 1 => simp | k + 2 => simp [show ¬(k + 2 < 2) by omega]
    intro j; dsimp only [oddV]
    rw [getSlot_sub (by decide) (fun t => by rw [hL, hq3]; split_ifs <;> omega), hL, hq3]
    split_ifs <;> simp
  -- Show `evenV, oddV < 2^256`, so `eIm = getSlot 128 1 evenV`, `eRe = getSlot 128 0 evenV` (same for `oddV`):
  have hevLt : evenV < 2 ^ 256 := by
    have h1 : Nat.add (Nat.add v0 q4) BIAS4_2 < 2 ^ 256 := by
      have hv0L : v0 < 2 ^ 256 := by
        dsimp only [v0]; rw [nat_add_eq, nat_shiftLeft_mul]; have := hRlt 0 (by decide); have := hIlt 0 (by decide); omega
      have hq4L : q4 < 2 ^ 256 := by
        dsimp only [q4]; rw [show MASK80_2 = (2 ^ 80 - 1) + (2 ^ 80 - 1) * 2 ^ 128 by unfold MASK80_2 ONES2 onesLanes MASK80; decide]
        exact Nat.lt_of_le_of_lt (show _ &&& _ ≤ _ from Nat.and_le_right) (by decide)
      have hb4L : BIAS4_2 < 2 ^ 255 := by unfold BIAS4_2 ONES2 onesLanes VB; decide
      have hv0L' : v0 < 2 ^ 250 := by
        dsimp only [v0]; rw [nat_add_eq, nat_shiftLeft_mul]; have := hRlt 0 (by decide); have := hIlt 0 (by decide); omega
      have hq4L' : q4 < 2 ^ 250 := by
        dsimp only [q4]; rw [show MASK80_2 = (2 ^ 80 - 1) + (2 ^ 80 - 1) * 2 ^ 128 by unfold MASK80_2 ONES2 onesLanes MASK80; decide]
        exact Nat.lt_of_le_of_lt (show _ &&& _ ≤ _ from Nat.and_le_right) (by decide)
      simp only [nat_add_eq]; omega
    exact lt_of_le_of_lt (Nat.sub_le _ _) h1
  have hoddLt : oddV < 2 ^ 256 := by
    have h1 : Nat.add (Nat.add q1 q5) BIAS4_2 < 2 ^ 256 := by
      have hq1L : q1 < 2 ^ 250 := by
        dsimp only [q1]; rw [show MASK80_2 = (2 ^ 80 - 1) + (2 ^ 80 - 1) * 2 ^ 128 by unfold MASK80_2 ONES2 onesLanes MASK80; decide]
        exact Nat.lt_of_le_of_lt (show _ &&& _ ≤ _ from Nat.and_le_right) (by decide)
      have hq5L : q5 < 2 ^ 250 := by
        dsimp only [q5]; rw [show MASK80_2 = (2 ^ 80 - 1) + (2 ^ 80 - 1) * 2 ^ 128 by unfold MASK80_2 ONES2 onesLanes MASK80; decide]
        exact Nat.lt_of_le_of_lt (show _ &&& _ ≤ _ from Nat.and_le_right) (by decide)
      have hb4L : BIAS4_2 < 2 ^ 255 := by unfold BIAS4_2 ONES2 onesLanes VB; decide
      simp only [nat_add_eq]; omega
    exact lt_of_le_of_lt (Nat.sub_le _ _) h1
  set eIm := Nat.shiftRight evenV 128
  set eRe := Nat.sub evenV (Nat.shiftLeft eIm 128)
  set oIm := Nat.shiftRight oddV 128
  set oRe := Nat.sub oddV (Nat.shiftLeft oIm 128)
  have heReEq : eRe = (getR 0 + getR 4 * s4 / 2 ^ 48 + 4 * VB) - (getR 2 * s2 / 2 ^ 48 + getR 6 * s6 / 2 ^ 48) := by
    have h0 := hevenSlot 0; simp only [getSlot, Nat.mul_zero, pow_zero, Nat.div_one, ↓reduceIte] at h0
    rw [← h0]; dsimp only [eRe, eIm]; rw [nat_sub_eq, nat_shiftLeft_mul, nat_shiftRight_div]
    have hd := Nat.div_add_mod evenV (2 ^ 128); rw [mul_comm (2 ^ 128)] at hd; omega
  have heImEq : eIm = (getI 0 + getI 4 * s4 / 2 ^ 48 + 4 * VB) - (getI 2 * s2 / 2 ^ 48 + getI 6 * s6 / 2 ^ 48) := by
    have h1 := hevenSlot 1; simp only [getSlot, Nat.mul_one, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at h1
    rw [← h1]; dsimp only [eIm]; rw [nat_shiftRight_div]
    exact (Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (hevLt.trans_eq (by decide)))).symm
  have hoReEq : oRe = (getR 1 * s1 / 2 ^ 48 + getR 5 * s5 / 2 ^ 48 + 4 * VB) - getR 3 * s3 / 2 ^ 48 := by
    have h0 := hoddSlot 0; simp only [getSlot, Nat.mul_zero, pow_zero, Nat.div_one, ↓reduceIte] at h0
    rw [← h0]; dsimp only [oRe, oIm]; rw [nat_sub_eq, nat_shiftLeft_mul, nat_shiftRight_div]
    have hd := Nat.div_add_mod oddV (2 ^ 128); rw [mul_comm (2 ^ 128)] at hd; omega
  have hoImEq : oIm = (getI 1 * s1 / 2 ^ 48 + getI 5 * s5 / 2 ^ 48 + 4 * VB) - getI 3 * s3 / 2 ^ 48 := by
    have h1 := hoddSlot 1; simp only [getSlot, Nat.mul_one, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at h1
    rw [← h1]; dsimp only [oIm]; rw [nat_shiftRight_div]
    exact (Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (hoddLt.trans_eq (by decide)))).symm
  -- Real error of `(eRe - eBias)/Q48R`, `(eIm - eBias)/Q48R`, `(oRe - oBias)/Q48R`, `(oIm - oBias)/Q48R`:
  set z0 : ℝ := (zMag48 : ℝ) / Q48R
  have hz0_abs : abs (z0 - |zR|) ≤ 1 / Q48R := hzMagErr
  have hsrErr : ∀ (k : Nat) (sk : Nat) (ek : ℝ), k ≥ 1 → k ≤ 6 →
      |(sk : ℝ) / Q48R - z0 ^ k / (Nat.factorial k : ℝ)| ≤ ek / Q48R →
      |(sk : ℝ) / Q48R - |zR| ^ k / (Nat.factorial k : ℝ)| ≤ (ek + 1) / Q48R := by
    intro k sk ek hk1 hk6 hsk
    have hz0Le : z0 ≤ 1 / 2 := by
      dsimp only [z0]; rw [div_le_div_iff₀ Q48R_pos (by norm_num : (0 : ℝ) < 2), one_mul]
      have : zMag48 * 2 ≤ Q48 := by unfold Q48 at hzMagLe ⊢; omega
      unfold Q48R; exact_mod_cast this
    have hz0nn : 0 ≤ z0 := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
    have hpowDiff : |z0 ^ k - |zR| ^ k| ≤ (k : ℝ) * (1 / 2) ^ (k - 1) * abs (z0 - |zR|) := by
      have haux : ∀ n : Nat, |z0 ^ n - |zR| ^ n| ≤ (n : ℝ) * (1 / 2) ^ (n - 1) * abs (z0 - |zR|) := by
        intro n; induction n with
        | zero => simp
        | succ m ih =>
          cases m with
          | zero => simp
          | succ p =>
            have hsp : z0 ^ (p + 2) - |zR| ^ (p + 2) = z0 ^ (p + 1) * (z0 - |zR|) + |zR| * (z0 ^ (p + 1) - |zR| ^ (p + 1)) := by ring
            rw [hsp]
            have h1 : abs (z0 ^ (p + 1) * (z0 - |zR|)) ≤ (1 / 2) ^ (p + 1) * abs (z0 - |zR|) := by
              rw [abs_mul, abs_pow, abs_of_nonneg hz0nn]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz0nn hz0Le _) (abs_nonneg _)
            have h2 : abs (|zR| * (z0 ^ (p + 1) - |zR| ^ (p + 1))) ≤ ((p + 1 : Nat) : ℝ) * (1 / 2) ^ (p + 1) * abs (z0 - |zR|) := by
              rw [abs_mul, abs_abs]
              calc |zR| * |z0 ^ (p + 1) - |zR| ^ (p + 1)|
                  ≤ (1 / 2) * (((p + 1 : Nat) : ℝ) * (1 / 2) ^ p * abs (z0 - |zR|)) :=
                    mul_le_mul hzLe (by simpa using ih) (abs_nonneg _) (by norm_num)
                _ = ((p + 1 : Nat) : ℝ) * (1 / 2) ^ (p + 1) * abs (z0 - |zR|) := by rw [pow_succ']; ring
            calc |z0 ^ (p + 1) * (z0 - |zR|) + |zR| * (z0 ^ (p + 1) - |zR| ^ (p + 1))|
                ≤ abs (z0 ^ (p + 1) * (z0 - |zR|)) + abs (|zR| * (z0 ^ (p + 1) - |zR| ^ (p + 1))) := abs_add_le _ _
              _ ≤ (1 / 2) ^ (p + 1) * abs (z0 - |zR|) + ((p + 1 : Nat) : ℝ) * (1 / 2) ^ (p + 1) * abs (z0 - |zR|) := add_le_add h1 h2
              _ = ((p + 2 : Nat) : ℝ) * (1 / 2) ^ (p + 1) * abs (z0 - |zR|) := by push_cast; ring
      exact haux k
    have hfacRatio : (k : ℝ) * (1 / 2) ^ (k - 1) / (Nat.factorial k : ℝ) ≤ 1 := by
      have hkPos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
      rw [div_le_one hkPos]
      have h1 : (1 / 2 : ℝ) ^ (k - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : (k : ℝ) ≤ (Nat.factorial k : ℝ) := by
        exact_mod_cast (show k ≤ Nat.factorial k by
          cases k with | zero => omega | succ m => exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos m))
      calc (k : ℝ) * (1 / 2) ^ (k - 1) ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
        _ ≤ (Nat.factorial k : ℝ) := by linarith only [h2]
    have hB : |z0 ^ k / (Nat.factorial k : ℝ) - |zR| ^ k / (Nat.factorial k : ℝ)| ≤ 1 / Q48R := by
      rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < (Nat.factorial k : ℝ) by exact_mod_cast Nat.factorial_pos k)]
      calc |z0 ^ k - |zR| ^ k| / (Nat.factorial k : ℝ)
          ≤ ((k : ℝ) * (1 / 2) ^ (k - 1) * abs (z0 - |zR|)) / (Nat.factorial k : ℝ) :=
            div_le_div_of_nonneg_right hpowDiff (Nat.cast_nonneg _)
        _ = ((k : ℝ) * (1 / 2) ^ (k - 1) / (Nat.factorial k : ℝ)) * abs (z0 - |zR|) := by ring
        _ ≤ 1 * (1 / Q48R) := mul_le_mul hfacRatio hz0_abs (abs_nonneg _) (by norm_num)
        _ = 1 / Q48R := one_mul _
    exact (abs_sub_le ((sk : ℝ) / Q48R) (z0 ^ k / (Nat.factorial k : ℝ)) (|zR| ^ k / (Nat.factorial k : ℝ))).trans (by
      rw [add_div]; linarith only [hsk, hB])
  change |(s2 : ℝ) / Q48R - z0 ^ 2 / 2| ≤ 1 / Q48R at hs2E
  change |(s3 : ℝ) / Q48R - z0 ^ 3 / 6| ≤ 2 / Q48R at hs3E
  change |(s4 : ℝ) / Q48R - z0 ^ 4 / 24| ≤ 2 / Q48R at hs4E
  change |(s5 : ℝ) / Q48R - z0 ^ 5 / 120| ≤ 2 / Q48R at hs5E
  change |(s6 : ℝ) / Q48R - z0 ^ 6 / 720| ≤ 2 / Q48R at hs6E
  have hS1 : |(s1 : ℝ) / Q48R - |zR| ^ 1 / (Nat.factorial 1 : ℝ)| ≤ 1 / Q48R := by
    rw [show (Nat.factorial 1 : ℝ) = 1 by norm_num [Nat.factorial], pow_one, div_one]; exact hz0_abs
  have hS2 := hsrErr 2 s2 1 (by decide) (by decide) (by rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial]]; exact hs2E)
  have hS3 := hsrErr 3 s3 2 (by decide) (by decide) (by rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]]; exact hs3E)
  have hS4 := hsrErr 4 s4 2 (by decide) (by decide) (by rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]]; exact hs4E)
  have hS5 := hsrErr 5 s5 2 (by decide) (by decide) (by rw [show (Nat.factorial 5 : ℝ) = 120 by norm_num [Nat.factorial]]; exact hs5E)
  have hS6 := hsrErr 6 s6 2 (by decide) (by decide) (by rw [show (Nat.factorial 6 : ℝ) = 720 by norm_num [Nat.factorial]]; exact hs6E)
  -- Per-term error `|(v * s / 2^48 - s * 2^10)/Q48R - x * |zR|^k / k!|`:
  have hVBmul : ((2 ^ 10 * 2 ^ 48 : Nat) : ℝ) = (VB : ℝ) := by unfold VB; norm_num
  have hterm : ∀ (val sk k : Nat) (x ek : ℝ),
      ((val : ℝ) - (VB : ℝ)) / Q48R = x → |x| ≤ 1011 →
      |(sk : ℝ) / Q48R - |zR| ^ k / (Nat.factorial k : ℝ)| ≤ ek / Q48R →
      |((val * sk / 2 ^ 48 : Nat) : ℝ) / Q48R - ((sk * 2 ^ 10 : Nat) : ℝ) / Q48R -
        x * (|zR| ^ k / (Nat.factorial k : ℝ))| ≤ (1011 * ek + 1) / Q48R := by
    intro val sk k x ek hx hxB hsk
    have h1 := scaled_bias_err val sk (2 ^ 10)
    rw [hVBmul, hx] at h1
    have h2 : |x * ((sk : ℝ) / Q48R) - x * (|zR| ^ k / (Nat.factorial k : ℝ))| ≤ 1011 * ek / Q48R := by
      rw [← mul_sub, abs_mul]
      calc |x| * |(sk : ℝ) / Q48R - |zR| ^ k / (Nat.factorial k : ℝ)|
          ≤ 1011 * (ek / Q48R) := mul_le_mul hxB hsk (abs_nonneg _) (by norm_num)
        _ = 1011 * ek / Q48R := by ring
    have hsp : ((val * sk / 2 ^ 48 : Nat) : ℝ) / Q48R - ((sk * 2 ^ 10 : Nat) : ℝ) / Q48R -
        x * (|zR| ^ k / (Nat.factorial k : ℝ)) =
        (((val * sk / 2 ^ 48 : Nat) : ℝ) / Q48R - ((sk * 2 ^ 10 : Nat) : ℝ) / Q48R - x * ((sk : ℝ) / Q48R)) +
        (x * ((sk : ℝ) / Q48R) - x * (|zR| ^ k / (Nat.factorial k : ℝ))) := by ring
    rw [hsp, add_div]; exact (abs_add_le _ _).trans (by linarith)
  have hRE := fun k hk => (Complex.abs_re_le_norm (c k)).trans (hcNorm k hk)
  have hIM := fun k hk => (Complex.abs_im_le_norm (c k)).trans (hcNorm k hk)
  have htr1 := hterm (getR 1) s1 1 (c 1).re 1 (hG 1 (by decide)).2.2.1 (hRE 1 (by decide)) hS1
  have htr2 := hterm (getR 2) s2 2 (c 2).re 2 (hG 2 (by decide)).2.2.1 (hRE 2 (by decide)) (by norm_num at hS2 ⊢; exact hS2)
  have htr3 := hterm (getR 3) s3 3 (c 3).re 3 (hG 3 (by decide)).2.2.1 (hRE 3 (by decide)) (by norm_num at hS3 ⊢; exact hS3)
  have htr4 := hterm (getR 4) s4 4 (c 4).re 3 (hG 4 (by decide)).2.2.1 (hRE 4 (by decide)) (by norm_num at hS4 ⊢; exact hS4)
  have htr5 := hterm (getR 5) s5 5 (c 5).re 3 (hG 5 (by decide)).2.2.1 (hRE 5 (by decide)) (by norm_num at hS5 ⊢; exact hS5)
  have htr6 := hterm (getR 6) s6 6 (c 6).re 3 (hG 6 (by decide)).2.2.1 (hRE 6 (by decide)) (by norm_num at hS6 ⊢; exact hS6)
  have hti1 := hterm (getI 1) s1 1 (c 1).im 1 (hG 1 (by decide)).2.2.2 (hIM 1 (by decide)) hS1
  have hti2 := hterm (getI 2) s2 2 (c 2).im 2 (hG 2 (by decide)).2.2.2 (hIM 2 (by decide)) (by norm_num at hS2 ⊢; exact hS2)
  have hti3 := hterm (getI 3) s3 3 (c 3).im 3 (hG 3 (by decide)).2.2.2 (hIM 3 (by decide)) (by norm_num at hS3 ⊢; exact hS3)
  have hti4 := hterm (getI 4) s4 4 (c 4).im 3 (hG 4 (by decide)).2.2.2 (hIM 4 (by decide)) (by norm_num at hS4 ⊢; exact hS4)
  have hti5 := hterm (getI 5) s5 5 (c 5).im 3 (hG 5 (by decide)).2.2.2 (hIM 5 (by decide)) (by norm_num at hS5 ⊢; exact hS5)
  have hti6 := hterm (getI 6) s6 6 (c 6).im 3 (hG 6 (by decide)).2.2.2 (hIM 6 (by decide)) (by norm_num at hS6 ⊢; exact hS6)
  -- Cast `eBias, oBias, eRe, eIm, oRe, oIm` cleanly to `ℝ`:
  have heBiasR : (eBias : ℝ) = 5 * (VB : ℝ) + ((s4 * 2 ^ 10 : Nat) : ℝ) - ((s2 * 2 ^ 10 : Nat) : ℝ) - ((s6 * 2 ^ 10 : Nat) : ℝ) := by
    have hFIVE : FIVE_VB = 5 * 2 ^ 58 := by unfold FIVE_VB VB; decide
    have hle : Nat.shiftLeft (Nat.add s2 s6) 10 ≤ Nat.add FIVE_VB (Nat.shiftLeft s4 10) := by
      simp only [nat_shiftLeft_mul, nat_add_eq]; rw [hFIVE]; omega
    dsimp only [eBias]; rw [nat_sub_eq, Nat.cast_sub hle]; simp only [nat_add_eq, nat_shiftLeft_mul, Nat.cast_add, Nat.cast_mul]
    rw [show (FIVE_VB : ℝ) = 5 * (VB : ℝ) by unfold FIVE_VB; rw [nat_mul_eq, Nat.cast_mul]; norm_num]; push_cast; ring
  have hoBiasR : (oBias : ℝ) = 4 * (VB : ℝ) + ((s1 * 2 ^ 10 : Nat) : ℝ) + ((s5 * 2 ^ 10 : Nat) : ℝ) - ((s3 * 2 ^ 10 : Nat) : ℝ) := by
    have hFOUR : FOUR_VB = 4 * 2 ^ 58 := by unfold FOUR_VB VB; decide
    have hle : Nat.shiftLeft s3 10 ≤ Nat.add FOUR_VB (Nat.shiftLeft (Nat.add s1 s5) 10) := by
      simp only [nat_shiftLeft_mul, nat_add_eq]; rw [hFOUR]; omega
    dsimp only [oBias]; rw [nat_sub_eq, Nat.cast_sub hle]; simp only [nat_add_eq, nat_shiftLeft_mul, Nat.cast_add, Nat.cast_mul]
    rw [show (FOUR_VB : ℝ) = 4 * (VB : ℝ) by unfold FOUR_VB; rw [nat_mul_eq, Nat.cast_mul]; norm_num]; push_cast; ring
  have heReR : (eRe : ℝ) = (getR 0 : ℝ) + ((getR 4 * s4 / 2 ^ 48 : Nat) : ℝ) + 4 * (VB : ℝ) -
      ((getR 2 * s2 / 2 ^ 48 : Nat) : ℝ) - ((getR 6 * s6 / 2 ^ 48 : Nat) : ℝ) := by
    rw [heReEq, Nat.cast_sub (by omega)]; push_cast; ring
  have heImR : (eIm : ℝ) = (getI 0 : ℝ) + ((getI 4 * s4 / 2 ^ 48 : Nat) : ℝ) + 4 * (VB : ℝ) -
      ((getI 2 * s2 / 2 ^ 48 : Nat) : ℝ) - ((getI 6 * s6 / 2 ^ 48 : Nat) : ℝ) := by
    rw [heImEq, Nat.cast_sub (by omega)]; push_cast; ring
  have hoReR : (oRe : ℝ) = ((getR 1 * s1 / 2 ^ 48 : Nat) : ℝ) + ((getR 5 * s5 / 2 ^ 48 : Nat) : ℝ) + 4 * (VB : ℝ) -
      ((getR 3 * s3 / 2 ^ 48 : Nat) : ℝ) := by
    rw [hoReEq, Nat.cast_sub (by omega)]; push_cast; ring
  have hoImR : (oIm : ℝ) = ((getI 1 * s1 / 2 ^ 48 : Nat) : ℝ) + ((getI 5 * s5 / 2 ^ 48 : Nat) : ℝ) + 4 * (VB : ℝ) -
      ((getI 3 * s3 / 2 ^ 48 : Nat) : ℝ) := by
    rw [hoImEq, Nat.cast_sub (by omega)]; push_cast; ring
  set ER : ℝ := (c 0).re - (c 2).re * (|zR| ^ 2 / 2) + (c 4).re * (|zR| ^ 4 / 24) - (c 6).re * (|zR| ^ 6 / 720)
  set EI : ℝ := (c 0).im - (c 2).im * (|zR| ^ 2 / 2) + (c 4).im * (|zR| ^ 4 / 24) - (c 6).im * (|zR| ^ 6 / 720)
  set OR_ : ℝ := (c 1).re * |zR| - (c 3).re * (|zR| ^ 3 / 6) + (c 5).re * (|zR| ^ 5 / 120)
  set OI : ℝ := (c 1).im * |zR| - (c 3).im * (|zR| ^ 3 / 6) + (c 5).im * (|zR| ^ 5 / 120)
  have hERerr : |((eRe : ℝ) - (eBias : ℝ)) / Q48R - ER| ≤ 8100 / Q48R := by
    have hsp : ((eRe : ℝ) - (eBias : ℝ)) / Q48R - ER =
        (((getR 4 * s4 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s4 * 2 ^ 10 : Nat) : ℝ) / Q48R - (c 4).re * (|zR| ^ 4 / (Nat.factorial 4 : ℝ))) -
        (((getR 2 * s2 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s2 * 2 ^ 10 : Nat) : ℝ) / Q48R - (c 2).re * (|zR| ^ 2 / (Nat.factorial 2 : ℝ))) -
        (((getR 6 * s6 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s6 * 2 ^ 10 : Nat) : ℝ) / Q48R - (c 6).re * (|zR| ^ 6 / (Nat.factorial 6 : ℝ))) := by
      rw [heReR, heBiasR]; dsimp only [ER]; rw [← (hG 0 (by decide)).2.2.1,
        show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial],
        show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial],
        show (Nat.factorial 6 : ℝ) = 720 by norm_num [Nat.factorial]]; ring
    rw [hsp]
    refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
    have hnum : (1011 * 3 + 1 : ℝ) / Q48R + (1011 * 2 + 1) / Q48R + (1011 * 3 + 1) / Q48R ≤ 8100 / Q48R := by
      rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    linarith only [htr4, htr2, htr6, hnum]
  have hEIerr : |((eIm : ℝ) - (eBias : ℝ)) / Q48R - EI| ≤ 8100 / Q48R := by
    have hsp : ((eIm : ℝ) - (eBias : ℝ)) / Q48R - EI =
        (((getI 4 * s4 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s4 * 2 ^ 10 : Nat) : ℝ) / Q48R - (c 4).im * (|zR| ^ 4 / (Nat.factorial 4 : ℝ))) -
        (((getI 2 * s2 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s2 * 2 ^ 10 : Nat) : ℝ) / Q48R - (c 2).im * (|zR| ^ 2 / (Nat.factorial 2 : ℝ))) -
        (((getI 6 * s6 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s6 * 2 ^ 10 : Nat) : ℝ) / Q48R - (c 6).im * (|zR| ^ 6 / (Nat.factorial 6 : ℝ))) := by
      rw [heImR, heBiasR]; dsimp only [EI]; rw [← (hG 0 (by decide)).2.2.2,
        show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial],
        show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial],
        show (Nat.factorial 6 : ℝ) = 720 by norm_num [Nat.factorial]]; ring
    rw [hsp]
    refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
    have hnum : (1011 * 3 + 1 : ℝ) / Q48R + (1011 * 2 + 1) / Q48R + (1011 * 3 + 1) / Q48R ≤ 8100 / Q48R := by
      rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    linarith only [hti4, hti2, hti6, hnum]
  have hORerr : |((oRe : ℝ) - (oBias : ℝ)) / Q48R - OR_| ≤ 7100 / Q48R := by
    have hsp : ((oRe : ℝ) - (oBias : ℝ)) / Q48R - OR_ =
        (((getR 1 * s1 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s1 * 2 ^ 10 : Nat) : ℝ) / Q48R - (c 1).re * (|zR| ^ 1 / (Nat.factorial 1 : ℝ))) +
        (((getR 5 * s5 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s5 * 2 ^ 10 : Nat) : ℝ) / Q48R - (c 5).re * (|zR| ^ 5 / (Nat.factorial 5 : ℝ))) -
        (((getR 3 * s3 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s3 * 2 ^ 10 : Nat) : ℝ) / Q48R - (c 3).re * (|zR| ^ 3 / (Nat.factorial 3 : ℝ))) := by
      rw [hoReR, hoBiasR]; dsimp only [OR_]; rw [
        show (Nat.factorial 1 : ℝ) = 1 by norm_num [Nat.factorial],
        show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial],
        show (Nat.factorial 5 : ℝ) = 120 by norm_num [Nat.factorial]]; ring
    rw [hsp]
    refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    have hnum : (1011 * 1 + 1 : ℝ) / Q48R + (1011 * 3 + 1) / Q48R + (1011 * 3 + 1) / Q48R ≤ 7100 / Q48R := by
      rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    linarith only [htr1, htr5, htr3, hnum]
  have hOIerr : |((oIm : ℝ) - (oBias : ℝ)) / Q48R - OI| ≤ 7100 / Q48R := by
    have hsp : ((oIm : ℝ) - (oBias : ℝ)) / Q48R - OI =
        (((getI 1 * s1 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s1 * 2 ^ 10 : Nat) : ℝ) / Q48R - (c 1).im * (|zR| ^ 1 / (Nat.factorial 1 : ℝ))) +
        (((getI 5 * s5 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s5 * 2 ^ 10 : Nat) : ℝ) / Q48R - (c 5).im * (|zR| ^ 5 / (Nat.factorial 5 : ℝ))) -
        (((getI 3 * s3 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s3 * 2 ^ 10 : Nat) : ℝ) / Q48R - (c 3).im * (|zR| ^ 3 / (Nat.factorial 3 : ℝ))) := by
      rw [hoImR, hoBiasR]; dsimp only [OI]; rw [
        show (Nat.factorial 1 : ℝ) = 1 by norm_num [Nat.factorial],
        show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial],
        show (Nat.factorial 5 : ℝ) = 120 by norm_num [Nat.factorial]]; ring
    rw [hsp]
    refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    have hnum : (1011 * 1 + 1 : ℝ) / Q48R + (1011 * 3 + 1) / Q48R + (1011 * 3 + 1) / Q48R ≤ 7100 / Q48R := by
      rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    linarith only [hti1, hti5, hti3, hnum]
  -- Bound `|ER|, |EI|, |OR_|, |OI| ≤ 1200`, hence no underflow in `combineDecoded7_132`'s final `B48`-biased `Nat.sub`!
  have hEvenB : ∀ (a0 a2 a4 a6 : ℝ), |a0| ≤ 1011 → |a2| ≤ 1011 → |a4| ≤ 1011 → |a6| ≤ 1011 →
      |a0 - a2 * (|zR| ^ 2 / 2) + a4 * (|zR| ^ 4 / 24) - a6 * (|zR| ^ 6 / 720)| ≤ 1200 := by
    intro a0 a2 a4 a6 ha0 ha2 ha4 ha6
    have h2 : |a2 * (|zR| ^ 2 / 2)| ≤ 1011 * ((1 / 2) ^ 2 / 2) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg (abs_nonneg zR) 2) (by norm_num))]
      exact mul_le_mul ha2 (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg zR) hzLe 2) (by norm_num)) (by positivity) (by norm_num)
    have h4 : |a4 * (|zR| ^ 4 / 24)| ≤ 1011 * ((1 / 2) ^ 4 / 24) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg (abs_nonneg zR) 4) (by norm_num))]
      exact mul_le_mul ha4 (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg zR) hzLe 4) (by norm_num)) (by positivity) (by norm_num)
    have h6 : |a6 * (|zR| ^ 6 / 720)| ≤ 1011 * ((1 / 2) ^ 6 / 720) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg (abs_nonneg zR) 6) (by norm_num))]
      exact mul_le_mul ha6 (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg zR) hzLe 6) (by norm_num)) (by positivity) (by norm_num)
    calc |a0 - a2 * (|zR| ^ 2 / 2) + a4 * (|zR| ^ 4 / 24) - a6 * (|zR| ^ 6 / 720)|
        ≤ |a0 - a2 * (|zR| ^ 2 / 2) + a4 * (|zR| ^ 4 / 24)| + |a6 * (|zR| ^ 6 / 720)| := abs_sub _ _
      _ ≤ |a0 - a2 * (|zR| ^ 2 / 2)| + |a4 * (|zR| ^ 4 / 24)| + |a6 * (|zR| ^ 6 / 720)| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |a0| + |a2 * (|zR| ^ 2 / 2)| + |a4 * (|zR| ^ 4 / 24)| + |a6 * (|zR| ^ 6 / 720)| := add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
      _ ≤ 1200 := by linarith only [ha0, h2, h4, h6]
  have hOddB : ∀ (a1 a3 a5 : ℝ), |a1| ≤ 1011 → |a3| ≤ 1011 → |a5| ≤ 1011 →
      |a1 * |zR| - a3 * (|zR| ^ 3 / 6) + a5 * (|zR| ^ 5 / 120)| ≤ 600 := by
    intro a1 a3 a5 ha1 ha3 ha5
    have h1 : abs (a1 * |zR|) ≤ 1011 * (1 / 2) := by
      rw [abs_mul, abs_abs]; exact mul_le_mul ha1 hzLe (abs_nonneg _) (by norm_num)
    have h3 : |a3 * (|zR| ^ 3 / 6)| ≤ 1011 * ((1 / 2) ^ 3 / 6) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg (abs_nonneg zR) 3) (by norm_num))]
      exact mul_le_mul ha3 (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg zR) hzLe 3) (by norm_num)) (by positivity) (by norm_num)
    have h5 : |a5 * (|zR| ^ 5 / 120)| ≤ 1011 * ((1 / 2) ^ 5 / 120) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg (abs_nonneg zR) 5) (by norm_num))]
      exact mul_le_mul ha5 (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg zR) hzLe 5) (by norm_num)) (by positivity) (by norm_num)
    calc |a1 * |zR| - a3 * (|zR| ^ 3 / 6) + a5 * (|zR| ^ 5 / 120)|
        ≤ |a1 * |zR| - a3 * (|zR| ^ 3 / 6)| + |a5 * (|zR| ^ 5 / 120)| := abs_add_le _ _
      _ ≤ abs (a1 * |zR|) + |a3 * (|zR| ^ 3 / 6)| + |a5 * (|zR| ^ 5 / 120)| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ 600 := by linarith only [h1, h3, h5]
  have hERB : |ER| ≤ 1200 := hEvenB _ _ _ _ (hRE 0 (by decide)) (hRE 2 (by decide)) (hRE 4 (by decide)) (hRE 6 (by decide))
  have hEIB : |EI| ≤ 1200 := hEvenB _ _ _ _ (hIM 0 (by decide)) (hIM 2 (by decide)) (hIM 4 (by decide)) (hIM 6 (by decide))
  have hORB : |OR_| ≤ 600 := hOddB _ _ _ (hRE 1 (by decide)) (hRE 3 (by decide)) (hRE 5 (by decide))
  have hOIB : |OI| ≤ 600 := hOddB _ _ _ (hIM 1 (by decide)) (hIM 3 (by decide)) (hIM 5 (by decide))
  -- Identify target real & imag parts `∑_{r<7} (-I * zR)^r / r! * c r`:
  set target : ℂ := ∑ r ∈ range 7, ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c r
  have hTgtEq : target.re = (if dNeg then ER - OI else ER + OI) ∧
      target.im = (if dNeg then EI + OR_ else EI - OR_) := by
    have hsum : target = c 0 + (-Complex.I * (zR : ℂ)) * c 1 + (-((zR ^ 2 : ℝ) : ℂ) / 2) * c 2 +
        (Complex.I * ((zR ^ 3 : ℝ) : ℂ) / 6) * c 3 + (((zR ^ 4 : ℝ) : ℂ) / 24) * c 4 +
        (-Complex.I * ((zR ^ 5 : ℝ) : ℂ) / 120) * c 5 + (-((zR ^ 6 : ℝ) : ℂ) / 720) * c 6 := by
      dsimp only [target]; simp [Finset.sum_range_succ, Nat.factorial, mul_pow]
      ring_nf; simp [Complex.I_sq]; ring
    conv at hsum => rhs; rw [hzSign]
    rw [hsum]
    cases dNeg <;>
      (simp only [Bool.false_eq_true, ↓reduceIte,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im];
       dsimp only [ER, EI, OR_, OI]; exact ⟨by ring, by ring⟩)
  -- Final coordinate error and `complex_norm_le_sqrt2_of_coords`:
  have hB48R : (B48 : ℝ) = 4096 * Q48R := by unfold B48 Q48R Q48; norm_num
  have hqSmall : (8100 : ℝ) / Q48R ≤ 1 ∧ (7100 : ℝ) / Q48R ≤ 1 := by
    unfold Q48R Q48; constructor <;> norm_num
  have hCoordErr : |n48Val (combineDecoded7_132 (Nat.mul d KRON_SLOT) dNeg zMag48 dec).re - target.re| ≤ 15200 / Q48R ∧
      |n48Val (combineDecoded7_132 (Nat.mul d KRON_SLOT) dNeg zMag48 dec).im - target.im| ≤ 15200 / Q48R := by
    have hERabs : |((eRe : ℝ) - (eBias : ℝ)) / Q48R| ≤ 1201 := by
      linarith [abs_sub_abs_le_abs_sub (((eRe : ℝ) - (eBias : ℝ)) / Q48R) ER, hERerr, hERB, hqSmall.1]
    have hEIabs : |((eIm : ℝ) - (eBias : ℝ)) / Q48R| ≤ 1201 := by
      linarith [abs_sub_abs_le_abs_sub (((eIm : ℝ) - (eBias : ℝ)) / Q48R) EI, hEIerr, hEIB, hqSmall.1]
    have hORabs : |((oRe : ℝ) - (oBias : ℝ)) / Q48R| ≤ 601 := by
      linarith [abs_sub_abs_le_abs_sub (((oRe : ℝ) - (oBias : ℝ)) / Q48R) OR_, hORerr, hORB, hqSmall.2]
    have hOIabs : |((oIm : ℝ) - (oBias : ℝ)) / Q48R| ≤ 601 := by
      linarith [abs_sub_abs_le_abs_sub (((oIm : ℝ) - (oBias : ℝ)) / Q48R) OI, hOIerr, hOIB, hqSmall.2]
    have hsub : ∀ (a b c1 d1 : Nat) (x y : ℝ),
        |((a : ℝ) - (c1 : ℝ)) / Q48R| ≤ 1201 → |((b : ℝ) - (d1 : ℝ)) / Q48R| ≤ 601 →
        |((a : ℝ) - (c1 : ℝ)) / Q48R - x| ≤ 8100 / Q48R → |((b : ℝ) - (d1 : ℝ)) / Q48R - y| ≤ 7100 / Q48R →
        |n48Val (Nat.sub (Nat.add (Nat.add a d1) B48) (Nat.add c1 b)) - (x - y)| ≤ 15200 / Q48R ∧
        |n48Val (Nat.sub (Nat.add (Nat.add a b) B48) (Nat.add c1 d1)) - (x + y)| ≤ 15200 / Q48R := by
      intro a b c1 d1 x y ha hb hax hby
      have haR : -(1201 * Q48R) ≤ (a : ℝ) - (c1 : ℝ) ∧ (a : ℝ) - (c1 : ℝ) ≤ 1201 * Q48R := by
        have h1 := (le_div_iff₀ Q48R_pos).mp (abs_le.mp ha).1
        have h2 := (div_le_iff₀ Q48R_pos).mp (abs_le.mp ha).2
        exact ⟨by linarith only [h1], h2⟩
      have hbR : -(601 * Q48R) ≤ (b : ℝ) - (d1 : ℝ) ∧ (b : ℝ) - (d1 : ℝ) ≤ 601 * Q48R := by
        have h1 := (le_div_iff₀ Q48R_pos).mp (abs_le.mp hb).1
        have h2 := (div_le_iff₀ Q48R_pos).mp (abs_le.mp hb).2
        exact ⟨by linarith only [h1], h2⟩
      have hle1 : c1 + b ≤ a + d1 + B48 := by
        have hR : ((c1 + b : Nat) : ℝ) ≤ ((a + d1 + B48 : Nat) : ℝ) := by simp only [Nat.cast_add]; linarith only [haR.1, hbR.2, hB48R, Q48R_pos]
        exact_mod_cast hR
      have hle2 : c1 + d1 ≤ a + b + B48 := by
        have hR : ((c1 + d1 : Nat) : ℝ) ≤ ((a + b + B48 : Nat) : ℝ) := by simp only [Nat.cast_add]; linarith only [haR.1, hbR.1, hB48R, Q48R_pos]
        exact_mod_cast hR
      have hnum : (8100 : ℝ) / Q48R + 7100 / Q48R = 15200 / Q48R := by ring
      constructor
      · unfold n48Val; rw [show (B48R : ℝ) = (B48 : ℝ) from rfl]; simp only [nat_sub_eq, nat_add_eq]; rw [Nat.cast_sub hle1]; simp only [Nat.cast_add]
        have hsp : ((a : ℝ) + (d1 : ℝ) + (B48 : ℝ) - ((c1 : ℝ) + (b : ℝ)) - (B48 : ℝ)) / Q48R - (x - y) =
            (((a : ℝ) - (c1 : ℝ)) / Q48R - x) - (((b : ℝ) - (d1 : ℝ)) / Q48R - y) := by ring
        rw [hsp]; exact (abs_sub _ _).trans (by linarith only [hax, hby, hnum])
      · unfold n48Val; rw [show (B48R : ℝ) = (B48 : ℝ) from rfl]; simp only [nat_sub_eq, nat_add_eq]; rw [Nat.cast_sub hle2]; simp only [Nat.cast_add]
        have hsp : ((a : ℝ) + (b : ℝ) + (B48 : ℝ) - ((c1 : ℝ) + (d1 : ℝ)) - (B48 : ℝ)) / Q48R - (x + y) =
            (((a : ℝ) - (c1 : ℝ)) / Q48R - x) + (((b : ℝ) - (d1 : ℝ)) / Q48R - y) := by ring
        rw [hsp]; exact (abs_add_le _ _).trans (by linarith only [hax, hby, hnum])
    have hCombEq : combineDecoded7_132 (Nat.mul d KRON_SLOT) dNeg zMag48 dec =
        if dNeg then
          ⟨Nat.sub (Nat.add (Nat.add eRe oBias) B48) (Nat.add eBias oIm),
           Nat.sub (Nat.add (Nat.add eIm oRe) B48) (Nat.add eBias oBias)⟩
        else
          ⟨Nat.sub (Nat.add (Nat.add eRe oIm) B48) (Nat.add eBias oBias),
           Nat.sub (Nat.add (Nat.add eIm oBias) B48) (Nat.add eBias oRe)⟩ := rfl
    rw [hCombEq, hTgtEq.1, hTgtEq.2]
    cases dNeg
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨(hsub eRe oIm eBias oBias ER OI hERabs hOIabs hERerr hOIerr).2,
             (hsub eIm oRe eBias oBias EI OR_ hEIabs hORabs hEIerr hORerr).1⟩
    · simp only [↓reduceIte]
      exact ⟨(hsub eRe oIm eBias oBias ER OI hERabs hOIabs hERerr hOIerr).1,
             (hsub eIm oRe eBias oBias EI OR_ hEIabs hORabs hEIerr hORerr).2⟩
  refine (complex_norm_le_sqrt2_of_coords (ε := 15200 / Q48R) (div_nonneg (by norm_num : (0 : ℝ) ≤ 15200) Q48R_pos.le) hCoordErr.1 hCoordErr.2).trans ?_
  rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le

/-! ### 4d. `256`-Slot `scaleLeaf256`, `foldLinear256`, and `buildRawPack256` Soundness -/

private theorem scaleLeaf256_slot_eq {v s : Nat}
    (hv : ∀ l, (l < 512 → getSlot 132 l v < 2 ^ 81) ∧ (512 ≤ l → getSlot 132 l v = 0))
    (hs : s < 2 ^ 48) (l : Nat) :
    getSlot 132 l (scaleLeaf256 v s) = if l < 512 then getSlot 132 l v * s / 2 ^ 48 else 0 := by
  unfold scaleLeaf256
  have hmul : ∀ t, getSlot 132 t (Nat.mul v s) = getSlot 132 t v * s :=
    getSlot_mul_const fun t => by
      by_cases ht : t < 512
      · exact lt_of_lt_of_le (Nat.mul_lt_mul'' ((hv t).1 ht) hs) (by decide : 2 ^ 81 * 2 ^ 48 ≤ 2 ^ 132)
      · rw [(hv t).2 (Nat.le_of_not_lt ht)]; simp
  rw [getSlot_shiftRight_land_mask (W := 132) (k := 48) (m := 84) (N := 512) (by decide) getSlot_MASK84_132_256 l, hmul l]
  split_ifs with hl
  · exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (lt_of_lt_of_le (Nat.mul_lt_mul'' ((hv l).1 hl) hs) (by decide : 2 ^ 81 * 2 ^ 48 ≤ 2 ^ 84 * 2 ^ 48)))
  · rfl

/-- Exact `256`-slot carry/borrow-free specification of `foldLinear256`:
    when all `256` slots of `f0, f1` are `< 2^86` (zero above slot 255), `dz48 < 2^37`, and
    `|a0(j) + (j - 128) * (dz48 / Q48R) * a1(j)| ≤ 950` for every slot `j < 256`,
    `foldLinear256` produces `VB`-biased values `< 2^64` in every slot `j < 256` with
    rounding error `≤ 1 / Q48R`! -/
private theorem foldLinear256_slot_eq {f0 f1 dz48 : Nat}
    (hdz : dz48 < 2 ^ 37)
    (hf0 : ∀ j, (j < 256 → getSlot 264 j f0 < 2 ^ 86) ∧ (256 ≤ j → getSlot 264 j f0 = 0))
    (hf1 : ∀ j, (j < 256 → getSlot 264 j f1 < 2 ^ 86) ∧ (256 ≤ j → getSlot 264 j f1 = 0))
    (hLinB : ∀ j < 256,
      let a0 : ℝ := ((getSlot 264 j f0 : ℝ) - (BIAS_F0 : ℝ)) / Q48R
      let a1 : ℝ := ((getSlot 264 j f1 : ℝ) - (BIAS_F0 : ℝ)) / Q48R
      |a0 + ((j : ℝ) - 128) * ((dz48 : ℝ) / Q48R) * a1| ≤ 950) :
    let biasCorrVec := Nat.mul BIAS_D128_VEC256 (Nat.shiftLeft dz48 37)
    let res := foldLinear256 f0 f1 dz48 biasCorrVec
    ∀ j,
      (j < 256 →
        getSlot 264 j res < 2 ^ 64 ∧
        let a0 : ℝ := ((getSlot 264 j f0 : ℝ) - (BIAS_F0 : ℝ)) / Q48R
        let a1 : ℝ := ((getSlot 264 j f1 : ℝ) - (BIAS_F0 : ℝ)) / Q48R
        |(((getSlot 264 j res : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R -
          (a0 + ((j : ℝ) - 128) * ((dz48 : ℝ) / Q48R) * a1)| ≤ 1 / Q48R) ∧
      (256 ≤ j → getSlot 264 j res = 0) := by
  intro biasCorrVec res
  have hBF0N : BIAS_F0 = 2 ^ 85 := by unfold BIAS_F0; decide
  have hVBN : VB = 2 ^ 58 := by unfold VB; decide
  have hf1_bit : ∀ b, b < 8 → ∀ t, getSlot 264 t (Nat.shiftLeft (Nat.land f1 (closedBMask256 b)) b) =
      if t < 256 ∧ t.testBit b = true then getSlot 264 t f1 * 2 ^ b else 0 := by
    intro b hb t
    have hland : ∀ u, getSlot 264 u (Nat.land f1 (closedBMask256 b)) =
        if u < 256 ∧ u.testBit b = true then getSlot 264 u f1 else 0 := fun u => by
      rw [getSlot_land, getSlot_closedBMask256 hb]; split_ifs
      · rw [nat_land_mask, Nat.mod_eq_of_lt (getSlot_lt 264 u f1)]
      · change getSlot 264 u f1 &&& 0 = 0; simp
    rw [getSlot_shiftLeft (fun u => by
      rw [hland]; split_ifs with hu
      · have h1 := (hf1 u).1 hu.1
        have h2 : 2 ^ b ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
        exact calc getSlot 264 u f1 * 2 ^ b ≤ (2 ^ 86 - 1) * 2 ^ 7 := Nat.mul_le_mul (by omega) h2
          _ < 2 ^ 264 := by decide
      · simp), hland]
    split_ifs <;> simp
  have hf1_0 : ∀ t, getSlot 264 t (Nat.land f1 BMASK0_256) =
      if t < 256 ∧ t.testBit 0 = true then getSlot 264 t f1 else 0 := fun t => by
    unfold BMASK0_256; rw [getSlot_land, getSlot_closedBMask256 (by decide)]; split_ifs
    · rw [nat_land_mask, Nat.mod_eq_of_lt (getSlot_lt 264 t f1)]
    · change getSlot 264 t f1 &&& 0 = 0; simp
  set df1 :=
    Nat.add
      (Nat.add (Nat.add (Nat.land f1 BMASK0_256) (Nat.shiftLeft (Nat.land f1 BMASK1_256) 1))
               (Nat.add (Nat.shiftLeft (Nat.land f1 BMASK2_256) 2) (Nat.shiftLeft (Nat.land f1 BMASK3_256) 3)))
      (Nat.add (Nat.add (Nat.shiftLeft (Nat.land f1 BMASK4_256) 4) (Nat.shiftLeft (Nat.land f1 BMASK5_256) 5))
               (Nat.add (Nat.shiftLeft (Nat.land f1 BMASK6_256) 6) (Nat.shiftLeft (Nat.land f1 BMASK7_256) 7)))
  have hdf1 : ∀ t, getSlot 264 t df1 = if t < 256 then t * getSlot 264 t f1 else 0 := by
    have h01 : ∀ t, getSlot 264 t (Nat.add (Nat.land f1 BMASK0_256) (Nat.shiftLeft (Nat.land f1 BMASK1_256) 1)) =
        (if t < 256 ∧ t.testBit 0 = true then getSlot 264 t f1 else 0) +
        (if t < 256 ∧ t.testBit 1 = true then getSlot 264 t f1 * 2 else 0) := fun t => by
      have hb1 := hf1_bit 1 (by decide)
      unfold BMASK1_256
      rw [getSlot_add (fun u => by
        rw [hf1_0, hb1]; by_cases hu : u < 256
        · have := (hf1 u).1 hu; simp only [hu, true_and]; split_ifs <;> omega
        · simp [hu]), hf1_0, hb1]; rfl
    have h23 : ∀ t, getSlot 264 t (Nat.add (Nat.shiftLeft (Nat.land f1 BMASK2_256) 2) (Nat.shiftLeft (Nat.land f1 BMASK3_256) 3)) =
        (if t < 256 ∧ t.testBit 2 = true then getSlot 264 t f1 * 4 else 0) +
        (if t < 256 ∧ t.testBit 3 = true then getSlot 264 t f1 * 8 else 0) := fun t => by
      have hb2 := hf1_bit 2 (by decide); have hb3 := hf1_bit 3 (by decide)
      unfold BMASK2_256 BMASK3_256
      rw [getSlot_add (fun u => by
        rw [hb2, hb3]; by_cases hu : u < 256
        · have := (hf1 u).1 hu; simp only [hu, true_and]; split_ifs <;> omega
        · simp [hu]), hb2, hb3]; rfl
    have h45 : ∀ t, getSlot 264 t (Nat.add (Nat.shiftLeft (Nat.land f1 BMASK4_256) 4) (Nat.shiftLeft (Nat.land f1 BMASK5_256) 5)) =
        (if t < 256 ∧ t.testBit 4 = true then getSlot 264 t f1 * 16 else 0) +
        (if t < 256 ∧ t.testBit 5 = true then getSlot 264 t f1 * 32 else 0) := fun t => by
      have hb4 := hf1_bit 4 (by decide); have hb5 := hf1_bit 5 (by decide)
      unfold BMASK4_256 BMASK5_256
      rw [getSlot_add (fun u => by
        rw [hb4, hb5]; by_cases hu : u < 256
        · have := (hf1 u).1 hu; simp only [hu, true_and]; split_ifs <;> omega
        · simp [hu]), hb4, hb5]; rfl
    have h67 : ∀ t, getSlot 264 t (Nat.add (Nat.shiftLeft (Nat.land f1 BMASK6_256) 6) (Nat.shiftLeft (Nat.land f1 BMASK7_256) 7)) =
        (if t < 256 ∧ t.testBit 6 = true then getSlot 264 t f1 * 64 else 0) +
        (if t < 256 ∧ t.testBit 7 = true then getSlot 264 t f1 * 128 else 0) := fun t => by
      have hb6 := hf1_bit 6 (by decide); have hb7 := hf1_bit 7 (by decide)
      unfold BMASK6_256 BMASK7_256
      rw [getSlot_add (fun u => by
        rw [hb6, hb7]; by_cases hu : u < 256
        · have := (hf1 u).1 hu; simp only [hu, true_and]; split_ifs <;> omega
        · simp [hu]), hb6, hb7]; rfl
    have h03 : ∀ t, getSlot 264 t (Nat.add
        (Nat.add (Nat.land f1 BMASK0_256) (Nat.shiftLeft (Nat.land f1 BMASK1_256) 1))
        (Nat.add (Nat.shiftLeft (Nat.land f1 BMASK2_256) 2) (Nat.shiftLeft (Nat.land f1 BMASK3_256) 3))) =
        if t < 256 then ((t % 16) * getSlot 264 t f1) else 0 := fun t => by
      rw [getSlot_add (fun u => by
        rw [h01, h23]; by_cases hu : u < 256
        · have := (hf1 u).1 hu; simp only [hu, true_and]; split_ifs <;> omega
        · simp [hu]), h01, h23]
      by_cases ht : t < 256
      · simp only [ht, true_and, ↓reduceIte]
        have htb : ∀ k, (if t.testBit k = true then getSlot 264 t f1 * 2 ^ k else 0) =
            ((t / 2 ^ k) % 2) * 2 ^ k * getSlot 264 t f1 := fun k => by
          simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
          split_ifs with h1
          · rw [h1, one_mul, mul_comm]
          · have hlt2 : (t / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
            have h0 : (t / 2 ^ k) % 2 = 0 := by omega
            rw [h0, zero_mul, zero_mul]
        have h0 : (if t.testBit 0 = true then getSlot 264 t f1 else 0) = t % 2 * getSlot 264 t f1 := by simpa using htb 0
        have h1 : (if t.testBit 1 = true then getSlot 264 t f1 * 2 else 0) = (t / 2) % 2 * 2 * getSlot 264 t f1 := by simpa using htb 1
        have h2 : (if t.testBit 2 = true then getSlot 264 t f1 * 4 else 0) = (t / 4) % 2 * 4 * getSlot 264 t f1 := by simpa using htb 2
        have h3 : (if t.testBit 3 = true then getSlot 264 t f1 * 8 else 0) = (t / 8) % 2 * 8 * getSlot 264 t f1 := by simpa using htb 3
        rw [h0, h1, h2, h3, ← add_mul, ← add_mul, ← add_mul]
        congr 1; omega
      · simp [ht]
    have h47 : ∀ t, getSlot 264 t (Nat.add
        (Nat.add (Nat.shiftLeft (Nat.land f1 BMASK4_256) 4) (Nat.shiftLeft (Nat.land f1 BMASK5_256) 5))
        (Nat.add (Nat.shiftLeft (Nat.land f1 BMASK6_256) 6) (Nat.shiftLeft (Nat.land f1 BMASK7_256) 7))) =
        if t < 256 then ((t / 16) * 16 * getSlot 264 t f1) else 0 := fun t => by
      rw [getSlot_add (fun u => by
        rw [h45, h67]; by_cases hu : u < 256
        · have := (hf1 u).1 hu; simp only [hu, true_and]; split_ifs <;> omega
        · simp [hu]), h45, h67]
      by_cases ht : t < 256
      · simp only [ht, true_and, ↓reduceIte]
        have htb : ∀ k, (if t.testBit k = true then getSlot 264 t f1 * 2 ^ k else 0) =
            ((t / 2 ^ k) % 2) * 2 ^ k * getSlot 264 t f1 := fun k => by
          simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
          split_ifs with h1
          · rw [h1, one_mul, mul_comm]
          · have hlt2 : (t / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
            have h0 : (t / 2 ^ k) % 2 = 0 := by omega
            rw [h0, zero_mul, zero_mul]
        have h4 : (if t.testBit 4 = true then getSlot 264 t f1 * 16 else 0) = (t / 16) % 2 * 16 * getSlot 264 t f1 := by simpa using htb 4
        have h5 : (if t.testBit 5 = true then getSlot 264 t f1 * 32 else 0) = (t / 32) % 2 * 32 * getSlot 264 t f1 := by simpa using htb 5
        have h6 : (if t.testBit 6 = true then getSlot 264 t f1 * 64 else 0) = (t / 64) % 2 * 64 * getSlot 264 t f1 := by simpa using htb 6
        have h7 : (if t.testBit 7 = true then getSlot 264 t f1 * 128 else 0) = (t / 128) % 2 * 128 * getSlot 264 t f1 := by simpa using htb 7
        rw [h4, h5, h6, h7, ← add_mul, ← add_mul, ← add_mul]
        congr 1; omega
      · simp [ht]
    intro t; dsimp only [df1]
    rw [getSlot_add (fun u => by
      rw [h03, h47]; split_ifs with hu
      · have := (hf1 u).1 hu
        have hsum : u % 16 * getSlot 264 u f1 + u / 16 * 16 * getSlot 264 u f1 = u * getSlot 264 u f1 := by
          rw [← add_mul]; congr 1; omega
        rw [hsum]; calc u * getSlot 264 u f1 < 256 * 2 ^ 86 := Nat.mul_lt_mul_of_lt_of_lt hu this
          _ < 2 ^ 264 := by decide
      · simp), h03, h47]
    split_ifs with ht
    · rw [← add_mul]; congr 1; omega
    · rfl
  -- Now trace `dSub128`, `delta`, `biasCorrVec + F0_TO_VB_VEC256`, and final `Nat.sub`:
  set dSub128 := Nat.sub (Nat.add df1 BIAS256_F0_VEC) (Nat.shiftLeft f1 7)
  set delta := Nat.land (Nat.shiftRight (Nat.mul dSub128 dz48) 48) MASK96_256
  have hf1_sh7 : ∀ t, getSlot 264 t (Nat.shiftLeft f1 7) = if t < 256 then getSlot 264 t f1 * 128 else 0 := fun t => by
    rw [getSlot_shiftLeft (fun u => by
      by_cases hu : u < 256
      · have := (hf1 u).1 hu; omega
      · rw [(hf1 u).2 (Nat.le_of_not_lt hu)]; simp)]
    by_cases ht : t < 256
    · simp [ht]
    · simp [ht, (hf1 t).2 (Nat.le_of_not_lt ht)]
  have hdSub : ∀ t, getSlot 264 t dSub128 =
      if t < 256 then (t * getSlot 264 t f1 + 256 * BIAS_F0) - getSlot 264 t f1 * 128 else 0 := by
    have hadd : ∀ u, getSlot 264 u (Nat.add df1 BIAS256_F0_VEC) =
        if u < 256 then u * getSlot 264 u f1 + 256 * BIAS_F0 else 0 := fun u => by
      rw [getSlot_add (fun v => by
        rw [hdf1, getSlot_BIAS256_F0_VEC]; split_ifs with hv
        · have := (hf1 v).1 hv; rw [hBF0N]; have : v * getSlot 264 v f1 < 256 * 2 ^ 86 := Nat.mul_lt_mul_of_lt_of_lt hv this; omega
        · simp), hdf1, getSlot_BIAS256_F0_VEC]
      split_ifs <;> simp
    have hle : ∀ u, getSlot 264 u (Nat.shiftLeft f1 7) ≤ getSlot 264 u (Nat.add df1 BIAS256_F0_VEC) := fun u => by
      rw [hf1_sh7, hadd]; split_ifs with hu
      · have := (hf1 u).1 hu; rw [hBF0N]; omega
      · exact le_rfl
    intro t; dsimp only [dSub128]
    rw [getSlot_sub (by decide) hle t, hadd, hf1_sh7]
    split_ifs <;> simp
  have hdSubLt : ∀ t < 256, getSlot 264 t dSub128 < 2 ^ 95 := fun t ht => by
    rw [hdSub]; simp only [ht, ↓reduceIte]; have := (hf1 t).1 ht
    have h1 : t * getSlot 264 t f1 < 256 * 2 ^ 86 := Nat.mul_lt_mul_of_lt_of_lt ht this
    rw [hBF0N]; omega
  have hdelta : ∀ t, getSlot 264 t delta = if t < 256 then getSlot 264 t dSub128 * dz48 / 2 ^ 48 else 0 := fun t => by
    have hmul : ∀ u, getSlot 264 u (Nat.mul dSub128 dz48) = getSlot 264 u dSub128 * dz48 :=
      getSlot_mul_const fun u => by
        by_cases hu : u < 256
        · exact lt_of_lt_of_le (Nat.mul_lt_mul'' (hdSubLt u hu) hdz) (by decide)
        · rw [hdSub]; simp [hu]
    dsimp only [delta]
    rw [getSlot_shiftRight_land_mask (W := 264) (k := 48) (m := 96) (N := 256) (by decide) getSlot_MASK96_256 t, hmul t]
    split_ifs with ht
    · exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (lt_of_lt_of_le (Nat.mul_lt_mul'' (hdSubLt t ht) hdz) (by decide)))
    · rfl
  have hbc : ∀ t, getSlot 264 t biasCorrVec = if t < 256 then (128 + t) * (dz48 * 2 ^ 37) else 0 := fun t => by
    dsimp only [biasCorrVec]; rw [nat_shiftLeft_mul]
    rw [getSlot_mul_const (fun u => by
      rw [getSlot_BIAS_D128_VEC256]; split_ifs with hu
      · have h1 : 128 + u < 384 := by omega
        have h2 : dz48 * 2 ^ 37 < 2 ^ 74 := by omega
        exact lt_of_lt_of_le (Nat.mul_lt_mul'' h1 h2) (by decide)
      · simp), getSlot_BIAS_D128_VEC256]
    split_ifs <;> simp
  -- Core real approximation at every slot `j < 256` (also yields no-underflow + `< 2^64`!):
  have hRealStep : ∀ t < 256,
      let x0 := getSlot 264 t f0
      let dlt := getSlot 264 t delta
      let rhs := (128 + t) * (dz48 * 2 ^ 37) + (BIAS_F0 - VB)
      let a0 : ℝ := ((x0 : ℝ) - (BIAS_F0 : ℝ)) / Q48R
      let a1 : ℝ := ((getSlot 264 t f1 : ℝ) - (BIAS_F0 : ℝ)) / Q48R
      rhs ≤ x0 + dlt ∧ x0 + dlt - rhs < 2 ^ 64 ∧
      |((((x0 + dlt - rhs : Nat) : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R -
        (a0 + ((t : ℝ) - 128) * ((dz48 : ℝ) / Q48R) * a1)| ≤ 1 / Q48R := by
    intro t ht x0 dlt rhs a0 a1
    have hdltEq : dlt = getSlot 264 t dSub128 * dz48 / 2 ^ 48 := by dsimp only [dlt]; rw [hdelta]; simp only [ht, ↓reduceIte]
    have hdSubEq : (getSlot 264 t dSub128 : ℝ) = ((t : ℝ) + 128) * (BIAS_F0 : ℝ) + ((t : ℝ) - 128) * ((getSlot 264 t f1 : ℝ) - (BIAS_F0 : ℝ)) := by
      have hle : getSlot 264 t f1 * 128 ≤ t * getSlot 264 t f1 + 256 * BIAS_F0 := by
        have := (hf1 t).1 ht; rw [hBF0N]; omega
      rw [hdSub]; simp only [ht, ↓reduceIte]; rw [Nat.cast_sub hle]; push_cast; ring
    have hdiv := abs_nat_div_sub_le (getSlot 264 t dSub128 * dz48) (2 ^ 48) (by decide)
    have hQ : ((2 ^ 48 : Nat) : ℝ) = Q48R := by unfold Q48R Q48; norm_num
    have hBF0 : (BIAS_F0 : ℝ) = ((2 ^ 37 : Nat) : ℝ) * Q48R := by unfold BIAS_F0 Q48R Q48; norm_num
    have hVBl : VB ≤ BIAS_F0 := by unfold VB BIAS_F0; decide
    have herr0 : |(((x0 : ℝ) + (dlt : ℝ) - (rhs : ℝ) - (VB : ℝ)) / Q48R) -
        (a0 + ((t : ℝ) - 128) * ((dz48 : ℝ) / Q48R) * a1)| ≤ 1 / Q48R := by
      have hsp : ((x0 : ℝ) + (dlt : ℝ) - (rhs : ℝ) - (VB : ℝ)) / Q48R -
          (a0 + ((t : ℝ) - 128) * ((dz48 : ℝ) / Q48R) * a1) =
          ((dlt : ℝ) - ((getSlot 264 t dSub128 * dz48 : Nat) : ℝ) / Q48R) / Q48R := by
        dsimp only [rhs, a0, a1]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hVBl]
        rw [Nat.cast_mul, hdSubEq, hBF0]; field_simp [Q48R_pos.ne']; ring
      rw [hsp, abs_div, abs_of_pos Q48R_pos]
      rw [hdltEq]; rw [hQ] at hdiv; exact div_le_div_of_nonneg_right hdiv Q48R_pos.le
    have hlin := hLinB t ht
    change |a0 + ((t : ℝ) - 128) * ((dz48 : ℝ) / Q48R) * a1| ≤ 950 at hlin
    have hq1 : (1 : ℝ) / Q48R ≤ 1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    have habs : |((x0 : ℝ) + (dlt : ℝ) - (rhs : ℝ) - (VB : ℝ)) / Q48R| ≤ 951 := by
      have htri := abs_sub_abs_le_abs_sub (((x0 : ℝ) + (dlt : ℝ) - (rhs : ℝ) - (VB : ℝ)) / Q48R)
        (a0 + ((t : ℝ) - 128) * ((dz48 : ℝ) / Q48R) * a1)
      linarith only [htri, herr0, hlin, hq1]
    have hlo1 := (le_div_iff₀ Q48R_pos).mp (abs_le.mp habs).1
    have hlo : -(951 * Q48R) ≤ (x0 : ℝ) + (dlt : ℝ) - (rhs : ℝ) - (VB : ℝ) := by linarith only [hlo1]
    have hhi : (x0 : ℝ) + (dlt : ℝ) - (rhs : ℝ) - (VB : ℝ) ≤ 951 * Q48R :=
      (div_le_iff₀ Q48R_pos).mp (abs_le.mp habs).2
    have hVB1024 : (VB : ℝ) = 1024 * Q48R := by unfold VB Q48R Q48; norm_num
    have hleRhs : rhs ≤ x0 + dlt := by
      have hR1 : (rhs : ℝ) ≤ (x0 : ℝ) + (dlt : ℝ) := by linarith only [hlo, hVB1024, Q48R_pos]
      have hR : (rhs : ℝ) ≤ ((x0 + dlt : Nat) : ℝ) := by
        rw [show ((x0 + dlt : Nat) : ℝ) = (x0 : ℝ) + (dlt : ℝ) from Nat.cast_add x0 dlt]
        exact hR1
      exact_mod_cast hR
    have hlt64 : x0 + dlt - rhs < 2 ^ 64 := by
      have hR : ((x0 + dlt - rhs : Nat) : ℝ) < ((2 ^ 64 : Nat) : ℝ) := by
        rw [Nat.cast_sub hleRhs, Nat.cast_add]
        have h64 : 1975 * Q48R < ((2 ^ 64 : Nat) : ℝ) := by unfold Q48R Q48; norm_num
        linarith only [hhi, hVB1024, h64, Q48R_pos]
      exact_mod_cast hR
    refine ⟨hleRhs, hlt64, ?_⟩
    push_cast; rw [Nat.cast_sub hleRhs, Nat.cast_add]; exact herr0
  -- Combine `f0 + delta` and `biasCorrVec + F0_TO_VB_VEC256` and mask by `MASK64_264_256`:
  have hLHS : ∀ t, getSlot 264 t (Nat.add f0 delta) = if t < 256 then getSlot 264 t f0 + getSlot 264 t delta else 0 := fun t => by
    rw [getSlot_add (fun u => by
      by_cases hu : u < 256
      · have h1 := (hf0 u).1 hu
        have h2 : getSlot 264 u delta < 2 ^ 96 := by
          rw [hdelta]; simp only [hu, ↓reduceIte]
          exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (Nat.mul_lt_mul'' (hdSubLt u hu) hdz) (by decide))
        omega
      · rw [(hf0 u).2 (Nat.le_of_not_lt hu), hdelta]; simp [hu])]
    by_cases ht : t < 256
    · simp [ht]
    · simp [ht, (hf0 t).2 (Nat.le_of_not_lt ht), hdelta]
  have hRHS : ∀ t, getSlot 264 t (Nat.add biasCorrVec F0_TO_VB_VEC256) =
      if t < 256 then (128 + t) * (dz48 * 2 ^ 37) + (BIAS_F0 - VB) else 0 := fun t => by
    rw [getSlot_add (fun u => by
      rw [hbc, getSlot_F0_TO_VB_VEC256]; split_ifs with hu
      · have h1 : (128 + u) * (dz48 * 2 ^ 37) < 384 * 2 ^ 74 := Nat.mul_lt_mul'' (by omega) (by omega)
        rw [hBF0N, hVBN]; omega
      · simp), hbc, getSlot_F0_TO_VB_VEC256]
    split_ifs <;> simp
  have hSubLe : ∀ t, getSlot 264 t (Nat.add biasCorrVec F0_TO_VB_VEC256) ≤ getSlot 264 t (Nat.add f0 delta) := fun t => by
    rw [hLHS, hRHS]; split_ifs with ht
    · exact (hRealStep t ht).1
    · exact le_rfl
  intro j
  have hresJ : getSlot 264 j res =
      if j < 256 then (getSlot 264 j f0 + getSlot 264 j delta) - ((128 + j) * (dz48 * 2 ^ 37) + (BIAS_F0 - VB)) else 0 := by
    change getSlot 264 j (Nat.land (Nat.sub (Nat.add f0 delta) (Nat.add biasCorrVec F0_TO_VB_VEC256)) MASK64_264_256) = _
    rw [getSlot_land, getSlot_MASK64_264_256, getSlot_sub (by decide) hSubLe j, hLHS, hRHS]
    split_ifs with hj
    · rw [nat_land_mask, Nat.mod_eq_of_lt (hRealStep j hj).2.1]
    · change 0 &&& 0 = 0; simp
  refine ⟨fun hj => ?_, fun hge => by rw [hresJ]; simp only [Nat.not_lt.mpr hge, ↓reduceIte]⟩
  rw [hresJ]; simp only [hj, ↓reduceIte]
  exact ⟨(hRealStep j hj).2.1, (hRealStep j hj).2.2⟩

private theorem split132_mask88_256 {v : Nat}
    (hv : ∀ l, (l < 512 → getSlot 132 l v < 2 ^ 88) ∧ (512 ≤ l → getSlot 132 l v = 0)) :
    (∀ j, getSlot 264 j (Nat.land v MASK88_256) = if j < 256 then getSlot 132 (2 * j) v else 0) ∧
    (∀ j, getSlot 264 j (Nat.land (Nat.shiftRight v 132) MASK88_256) = if j < 256 then getSlot 132 (2 * j + 1) v else 0) := by
  constructor
  · intro j
    rw [getSlot_land, getSlot_MASK88_256]
    split_ifs with hj
    · rw [nat_land_mask]
      have h132 := (getSlot_264_to_132 j v).1
      have hlt : getSlot 132 (2 * j) v < 2 ^ 88 := (hv (2 * j)).1 (by omega)
      have hmod : getSlot 264 j v % 2 ^ 88 = (getSlot 264 j v % 2 ^ 132) % 2 ^ 88 := by
        rw [show (2 ^ 132 : Nat) = 2 ^ 88 * 2 ^ 44 by decide, Nat.mod_mul_right_mod]
      rw [hmod, ← h132, Nat.mod_eq_of_lt hlt]
    · change getSlot 264 j v &&& 0 = 0; simp
  · intro j
    rw [getSlot_shiftRight_land_mask (W := 264) (k := 132) (m := 88) (N := 256) (by decide) getSlot_MASK88_256 j]
    split_ifs with hj
    · rw [← (getSlot_264_to_132 j v).2, Nat.mod_eq_of_lt ((hv (2 * j + 1)).1 (by omega))]
    · rfl

private theorem vec132_combine4 {u v w : Nat}
    (hu : ∀ l, (l < 512 → getSlot 132 l u < 2 ^ 81) ∧ (512 ≤ l → getSlot 132 l u = 0))
    (hv : ∀ l, (l < 512 → getSlot 132 l v < 2 ^ 81) ∧ (512 ≤ l → getSlot 132 l v = 0))
    (hw : ∀ l, (l < 512 → getSlot 132 l w < 2 ^ 81) ∧ (512 ≤ l → getSlot 132 l w = 0)) :
    let res := Nat.sub (Nat.add (Nat.add u v) BIAS4_132_256) w
    ∀ l,
      (l < 512 → getSlot 132 l res = (getSlot 132 l u + getSlot 132 l v + 4 * BIAS_80) - getSlot 132 l w ∧
        getSlot 132 l res < 2 ^ 83 ∧ getSlot 132 l w ≤ getSlot 132 l u + getSlot 132 l v + 4 * BIAS_80) ∧
      (512 ≤ l → getSlot 132 l res = 0) := by
  intro res
  have hB80N : BIAS_80 = 2 ^ 80 := by unfold BIAS_80; decide
  have huv : ∀ l, getSlot 132 l (Nat.add u v) = if l < 512 then getSlot 132 l u + getSlot 132 l v else 0 := fun l => by
    rw [getSlot_add (fun t => by
      by_cases ht : t < 512
      · have := (hu t).1 ht; have := (hv t).1 ht; omega
      · rw [(hu t).2 (Nat.le_of_not_lt ht), (hv t).2 (Nat.le_of_not_lt ht)]; simp)]
    by_cases hl : l < 512
    · simp [hl]
    · simp [hl, (hu l).2 (Nat.le_of_not_lt hl), (hv l).2 (Nat.le_of_not_lt hl)]
  have huvB : ∀ l, getSlot 132 l (Nat.add (Nat.add u v) BIAS4_132_256) =
      if l < 512 then getSlot 132 l u + getSlot 132 l v + 4 * BIAS_80 else 0 := fun l => by
    rw [getSlot_add (fun t => by
      rw [huv, getSlot_BIAS4_132_256]; split_ifs with ht
      · have := (hu t).1 ht; have := (hv t).1 ht; rw [hB80N]; omega
      · simp), huv, getSlot_BIAS4_132_256]
    split_ifs <;> simp
  have hle : ∀ l, getSlot 132 l w ≤ getSlot 132 l (Nat.add (Nat.add u v) BIAS4_132_256) := fun l => by
    rw [huvB]; split_ifs with hl
    · have := (hw l).1 hl; rw [hB80N]; omega
    · rw [(hw l).2 (Nat.le_of_not_lt hl)]
  intro l
  have hres : getSlot 132 l res = if l < 512 then (getSlot 132 l u + getSlot 132 l v + 4 * BIAS_80) - getSlot 132 l w else 0 := by
    dsimp only [res]; rw [getSlot_sub (by decide) hle l, huvB]
    split_ifs with hl
    · rfl
    · rw [(hw l).2 (Nat.le_of_not_lt hl)]
  refine ⟨fun hl => ?_, fun hge => by rw [hres]; simp only [Nat.not_lt.mpr hge, ↓reduceIte]⟩
  rw [hres]; simp only [hl, ↓reduceIte]
  have h1 := (hu l).1 hl; have h2 := (hv l).1 hl; have h3 := (hw l).1 hl
  exact ⟨trivial, by rw [hB80N]; omega, by rw [hB80N]; omega⟩

private theorem f0f1_add {A B bA bB : Nat}
    (hA : ∀ j, (j < 256 → getSlot 264 j A < 2 ^ 83) ∧ (256 ≤ j → getSlot 264 j A = 0))
    (hB : ∀ j, (j < 256 → getSlot 264 j B < 2 ^ 83) ∧ (256 ≤ j → getSlot 264 j B = 0))
    (hbA : bA < 2 ^ 83) (hbB : bB < 2 ^ 83) :
    let res := Nat.sub (Nat.add (Nat.add A B) (Nat.mul ONES256_264 BIAS_F0)) (Nat.mul ONES256_264 (Nat.add bA bB))
    ∀ j,
      (j < 256 → getSlot 264 j res < 2 ^ 86 ∧
        ((getSlot 264 j res : ℝ) - (BIAS_F0 : ℝ)) / Q48R =
          ((getSlot 264 j A : ℝ) - (bA : ℝ)) / Q48R + ((getSlot 264 j B : ℝ) - (bB : ℝ)) / Q48R) ∧
      (256 ≤ j → getSlot 264 j res = 0) := by
  intro res
  have hBF0N : BIAS_F0 = 2 ^ 85 := by unfold BIAS_F0; decide
  have hAB : ∀ t, getSlot 264 t (Nat.add A B) = if t < 256 then getSlot 264 t A + getSlot 264 t B else 0 := fun t => by
    rw [getSlot_add (fun u => by
      by_cases hu : u < 256
      · have := (hA u).1 hu; have := (hB u).1 hu; omega
      · rw [(hA u).2 (Nat.le_of_not_lt hu), (hB u).2 (Nat.le_of_not_lt hu)]; simp)]
    by_cases ht : t < 256
    · simp [ht]
    · simp [ht, (hA t).2 (Nat.le_of_not_lt ht), (hB t).2 (Nat.le_of_not_lt ht)]
  have hL : ∀ t, getSlot 264 t (Nat.add (Nat.add A B) (Nat.mul ONES256_264 BIAS_F0)) =
      if t < 256 then getSlot 264 t A + getSlot 264 t B + BIAS_F0 else 0 := fun t => by
    have hbf : ∀ u, getSlot 264 u (Nat.mul ONES256_264 BIAS_F0) = if u < 256 then BIAS_F0 else 0 :=
      getSlot_constVec256 (by unfold BIAS_F0; decide)
    rw [getSlot_add (fun u => by
      rw [hAB, hbf]; split_ifs with hu
      · have := (hA u).1 hu; have := (hB u).1 hu; rw [hBF0N]; omega
      · simp), hAB, hbf]
    split_ifs <;> simp
  have hR : ∀ t, getSlot 264 t (Nat.mul ONES256_264 (Nat.add bA bB)) = if t < 256 then bA + bB else 0 := fun t => by
    rw [nat_add_eq]; exact getSlot_constVec256 (by omega) t
  have hle : ∀ t, getSlot 264 t (Nat.mul ONES256_264 (Nat.add bA bB)) ≤
      getSlot 264 t (Nat.add (Nat.add A B) (Nat.mul ONES256_264 BIAS_F0)) := fun t => by
    rw [hL, hR]; split_ifs
    · rw [hBF0N]; omega
    · exact le_rfl
  intro j
  have hres : getSlot 264 j res = if j < 256 then (getSlot 264 j A + getSlot 264 j B + BIAS_F0) - (bA + bB) else 0 := by
    dsimp only [res]; rw [getSlot_sub (by decide) hle j, hL, hR]; split_ifs <;> simp
  refine ⟨fun hj => ?_, fun hge => by rw [hres]; simp only [Nat.not_lt.mpr hge, ↓reduceIte]⟩
  rw [hres]; simp only [hj, ↓reduceIte]
  have h1 := (hA j).1 hj; have h2 := (hB j).1 hj
  have hsub : bA + bB ≤ getSlot 264 j A + getSlot 264 j B + BIAS_F0 := by rw [hBF0N]; omega
  refine ⟨by rw [hBF0N]; omega, ?_⟩
  rw [Nat.cast_sub hsub]; push_cast; ring

private theorem f0f1_sub {A B bA bB : Nat}
    (hA : ∀ j, (j < 256 → getSlot 264 j A < 2 ^ 83) ∧ (256 ≤ j → getSlot 264 j A = 0))
    (hB : ∀ j, (j < 256 → getSlot 264 j B < 2 ^ 83) ∧ (256 ≤ j → getSlot 264 j B = 0))
    (hbA : bA < 2 ^ 83) (hbB : bB < 2 ^ 83) :
    let res := Nat.sub (Nat.add A (Nat.mul ONES256_264 (Nat.add bB BIAS_F0))) (Nat.add B (Nat.mul ONES256_264 bA))
    ∀ j,
      (j < 256 → getSlot 264 j res < 2 ^ 86 ∧
        ((getSlot 264 j res : ℝ) - (BIAS_F0 : ℝ)) / Q48R =
          ((getSlot 264 j A : ℝ) - (bA : ℝ)) / Q48R - ((getSlot 264 j B : ℝ) - (bB : ℝ)) / Q48R) ∧
      (256 ≤ j → getSlot 264 j res = 0) := by
  intro res
  have hBF0N : BIAS_F0 = 2 ^ 85 := by unfold BIAS_F0; decide
  have hL : ∀ t, getSlot 264 t (Nat.add A (Nat.mul ONES256_264 (Nat.add bB BIAS_F0))) =
      if t < 256 then getSlot 264 t A + (bB + BIAS_F0) else 0 := fun t => by
    have hc : ∀ u, getSlot 264 u (Nat.mul ONES256_264 (Nat.add bB BIAS_F0)) = if u < 256 then bB + BIAS_F0 else 0 := fun u => by
      rw [nat_add_eq]; exact getSlot_constVec256 (by rw [hBF0N]; omega) u
    rw [getSlot_add (fun u => by
      rw [hc]; by_cases hu : u < 256
      · simp only [hu, ↓reduceIte]; have := (hA u).1 hu; rw [hBF0N]; omega
      · simp [hu, (hA u).2 (Nat.le_of_not_lt hu)]), hc]
    by_cases ht : t < 256
    · simp [ht]
    · simp [ht, (hA t).2 (Nat.le_of_not_lt ht)]
  have hR : ∀ t, getSlot 264 t (Nat.add B (Nat.mul ONES256_264 bA)) =
      if t < 256 then getSlot 264 t B + bA else 0 := fun t => by
    have hc : ∀ u, getSlot 264 u (Nat.mul ONES256_264 bA) = if u < 256 then bA else 0 :=
      getSlot_constVec256 (by omega)
    rw [getSlot_add (fun u => by
      rw [hc]; by_cases hu : u < 256
      · simp only [hu, ↓reduceIte]; have := (hB u).1 hu; omega
      · simp [hu, (hB u).2 (Nat.le_of_not_lt hu)]), hc]
    by_cases ht : t < 256
    · simp [ht]
    · simp [ht, (hB t).2 (Nat.le_of_not_lt ht)]
  have hle : ∀ t, getSlot 264 t (Nat.add B (Nat.mul ONES256_264 bA)) ≤
      getSlot 264 t (Nat.add A (Nat.mul ONES256_264 (Nat.add bB BIAS_F0))) := fun t => by
    rw [hL, hR]; split_ifs with ht
    · have := (hB t).1 ht; rw [hBF0N]; omega
    · exact le_rfl
  intro j
  have hres : getSlot 264 j res = if j < 256 then (getSlot 264 j A + (bB + BIAS_F0)) - (getSlot 264 j B + bA) else 0 := by
    dsimp only [res]; rw [getSlot_sub (by decide) hle j, hL, hR]; split_ifs <;> simp
  refine ⟨fun hj => ?_, fun hge => by rw [hres]; simp only [Nat.not_lt.mpr hge, ↓reduceIte]⟩
  rw [hres]; simp only [hj, ↓reduceIte]
  have h1 := (hA j).1 hj; have h2 := (hB j).1 hj
  have hsub : getSlot 264 j B + bA ≤ getSlot 264 j A + (bB + BIAS_F0) := by rw [hBF0N]; omega
  refine ⟨by rw [hBF0N]; omega, ?_⟩
  rw [Nat.cast_sub hsub]; push_cast; ring

private theorem f0f1_neg_add {A B bA bB : Nat}
    (hA : ∀ j, (j < 256 → getSlot 264 j A < 2 ^ 83) ∧ (256 ≤ j → getSlot 264 j A = 0))
    (hB : ∀ j, (j < 256 → getSlot 264 j B < 2 ^ 83) ∧ (256 ≤ j → getSlot 264 j B = 0))
    (hbA : bA < 2 ^ 83) (hbB : bB < 2 ^ 83) :
    let res := Nat.sub (Nat.mul ONES256_264 (Nat.add (Nat.add bA bB) BIAS_F0)) (Nat.add A B)
    ∀ j,
      (j < 256 → getSlot 264 j res < 2 ^ 86 ∧
        ((getSlot 264 j res : ℝ) - (BIAS_F0 : ℝ)) / Q48R =
          -(((getSlot 264 j A : ℝ) - (bA : ℝ)) / Q48R) - (((getSlot 264 j B : ℝ) - (bB : ℝ)) / Q48R)) ∧
      (256 ≤ j → getSlot 264 j res = 0) := by
  intro res
  have hBF0N : BIAS_F0 = 2 ^ 85 := by unfold BIAS_F0; decide
  have hL : ∀ t, getSlot 264 t (Nat.mul ONES256_264 (Nat.add (Nat.add bA bB) BIAS_F0)) =
      if t < 256 then bA + bB + BIAS_F0 else 0 := fun t => by
    simp only [nat_add_eq]; exact getSlot_constVec256 (by rw [hBF0N]; omega) t
  have hR : ∀ t, getSlot 264 t (Nat.add A B) = if t < 256 then getSlot 264 t A + getSlot 264 t B else 0 := fun t => by
    rw [getSlot_add (fun u => by
      by_cases hu : u < 256
      · have := (hA u).1 hu; have := (hB u).1 hu; omega
      · rw [(hA u).2 (Nat.le_of_not_lt hu), (hB u).2 (Nat.le_of_not_lt hu)]; simp)]
    by_cases ht : t < 256
    · simp [ht]
    · simp [ht, (hA t).2 (Nat.le_of_not_lt ht), (hB t).2 (Nat.le_of_not_lt ht)]
  have hle : ∀ t, getSlot 264 t (Nat.add A B) ≤ getSlot 264 t (Nat.mul ONES256_264 (Nat.add (Nat.add bA bB) BIAS_F0)) := fun t => by
    rw [hL, hR]; split_ifs with ht
    · have := (hA t).1 ht; have := (hB t).1 ht; rw [hBF0N]; omega
    · exact le_rfl
  intro j
  have hres : getSlot 264 j res = if j < 256 then (bA + bB + BIAS_F0) - (getSlot 264 j A + getSlot 264 j B) else 0 := by
    dsimp only [res]; rw [getSlot_sub (by decide) hle j, hL, hR]; split_ifs <;> simp
  refine ⟨fun hj => ?_, fun hge => by rw [hres]; simp only [Nat.not_lt.mpr hge, ↓reduceIte]⟩
  rw [hres]; simp only [hj, ↓reduceIte]
  have h1 := (hA j).1 hj; have h2 := (hB j).1 hj
  have hsub : getSlot 264 j A + getSlot 264 j B ≤ bA + bB + BIAS_F0 := by rw [hBF0N]; omega
  refine ⟨by rw [hBF0N]; omega, ?_⟩
  rw [Nat.cast_sub hsub]; push_cast; ring

/-- Helper: per-term `BIAS_80`-biased scaling error for `scaleLeaf256` against `z0^k / k!`. -/
private theorem scale80_term_err {val sk : Nat} {x exactS M eS : ℝ}
    (hx : x = (((val : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R)
    (hxB : |x| ≤ M) (hM : 0 ≤ M) (hS : |(sk : ℝ) / Q48R - exactS| ≤ eS / Q48R) :
    |((val * sk / 2 ^ 48 : Nat) : ℝ) / Q48R - ((sk * 2 ^ 32 : Nat) : ℝ) / Q48R - x * exactS| ≤
      (M * eS + 1) / Q48R := by
  have hB80 : ((2 ^ 32 * 2 ^ 48 : Nat) : ℝ) = (BIAS_80 : ℝ) := by unfold BIAS_80; norm_num
  have h1 := scaled_bias_err val sk (2 ^ 32)
  rw [hB80] at h1
  have hx' : ((val : ℝ) - (BIAS_80 : ℝ)) / Q48R = x := by rw [hx]; push_cast; rfl
  rw [hx'] at h1
  have h2 : |x * ((sk : ℝ) / Q48R) - x * exactS| ≤ M * eS / Q48R := by
    rw [← mul_sub, abs_mul]
    calc |x| * |(sk : ℝ) / Q48R - exactS| ≤ M * (eS / Q48R) := mul_le_mul hxB hS (abs_nonneg _) hM
      _ = M * eS / Q48R := by ring
  have hsp : ((val * sk / 2 ^ 48 : Nat) : ℝ) / Q48R - ((sk * 2 ^ 32 : Nat) : ℝ) / Q48R - x * exactS =
      (((val * sk / 2 ^ 48 : Nat) : ℝ) / Q48R - ((sk * 2 ^ 32 : Nat) : ℝ) / Q48R - x * ((sk : ℝ) / Q48R)) +
      (x * ((sk : ℝ) / Q48R) - x * exactS) := by ring
  rw [hsp, add_div]; exact (abs_add_le _ _).trans (by linarith)

/-- Helper: coordinate decomposition of `P0` and `P1` at `z0 = ±zm` into even/odd real/imag parts. -/
private theorem buildRawPack256_P0P1_coords (dNeg : Bool) (zm : ℝ) (c : Nat → ℂ) :
    let z0 : ℝ := if dNeg then -zm else zm
    let P0 : ℂ := ∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c r
    let P1 : ℂ := ∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c (r + 1)
    let ER := (c 0).re - (c 2).re * (zm ^ 2 / 2) + (c 4).re * (zm ^ 4 / 24) - (c 6).re * (zm ^ 6 / 720)
    let EI := (c 0).im - (c 2).im * (zm ^ 2 / 2) + (c 4).im * (zm ^ 4 / 24) - (c 6).im * (zm ^ 6 / 720)
    let OR_ := (c 1).re * zm - (c 3).re * (zm ^ 3 / 6) + (c 5).re * (zm ^ 5 / 120)
    let OI := (c 1).im * zm - (c 3).im * (zm ^ 3 / 6) + (c 5).im * (zm ^ 5 / 120)
    let dER := (c 1).re - (c 3).re * (zm ^ 2 / 2) + (c 5).re * (zm ^ 4 / 24)
    let dEI := (c 1).im - (c 3).im * (zm ^ 2 / 2) + (c 5).im * (zm ^ 4 / 24)
    let dOR := (c 2).re * zm - (c 4).re * (zm ^ 3 / 6) + (c 6).re * (zm ^ 5 / 120)
    let dOI := (c 2).im * zm - (c 4).im * (zm ^ 3 / 6) + (c 6).im * (zm ^ 5 / 120)
    P0.re = (if dNeg then ER - OI else ER + OI) ∧ P0.im = (if dNeg then EI + OR_ else EI - OR_) ∧
    P1.re = (if dNeg then dEI + dOR else dEI - dOR) ∧ P1.im = (if dNeg then dOI - dER else -dER - dOI) := by
  intro z0 P0 P1 ER EI OR_ OI dER dEI dOR dOI
  have hsum0 : P0 = c 0 + (-Complex.I * (z0 : ℂ)) * c 1 + (-((z0 ^ 2 : ℝ) : ℂ) / 2) * c 2 +
      (Complex.I * ((z0 ^ 3 : ℝ) : ℂ) / 6) * c 3 + (((z0 ^ 4 : ℝ) : ℂ) / 24) * c 4 +
      (-Complex.I * ((z0 ^ 5 : ℝ) : ℂ) / 120) * c 5 + (-((z0 ^ 6 : ℝ) : ℂ) / 720) * c 6 := by
    dsimp only [P0]; simp [Finset.sum_range_succ, Nat.factorial, mul_pow]
    ring_nf; simp [Complex.I_sq]; ring
  have hsum1 : P1 = (-Complex.I) * c 1 + (-(z0 : ℂ)) * c 2 +
      (Complex.I * ((z0 ^ 2 : ℝ) : ℂ) / 2) * c 3 + (((z0 ^ 3 : ℝ) : ℂ) / 6) * c 4 +
      (-Complex.I * ((z0 ^ 4 : ℝ) : ℂ) / 24) * c 5 + (-((z0 ^ 5 : ℝ) : ℂ) / 120) * c 6 := by
    dsimp only [P1]; simp [Finset.sum_range_succ, Nat.factorial, mul_pow]
    ring_nf; simp [Complex.I_sq]; ring
  rw [hsum0, hsum1]
  cases dNeg <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, z0,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im];
     dsimp only [ER, EI, OR_, OI, dER, dEI, dOR, dOI]; refine ⟨by ring, by ring, by ring, by ring⟩)

/-- Complete `256`-slot soundness of `buildRawPack256`: extracts `rawRe, rawIm` at every slot
    `j < 256` with ZERO cross-slot borrow/carry and bounds the fixed-point error against
    `P0(j) + (j - 128) * (dz48 / Q48R) * P1(j)`! -/
private theorem buildRawPack256_val_spec {dNeg : Bool} {zMid48 dz48 biasCorrVec rawPack : Nat} {dec : Chunks7}
    {c : Nat → Nat → ℂ} {M : Nat → ℝ}
    (hzLe : zMid48 ≤ 5 * 2 ^ 45)
    (hdz : dz48 < 2 ^ 37)
    (hdecB : ∀ r < 7, ∀ l, (l < 512 → getSlot 132 l (chunks7Get dec r) < 2 ^ 81) ∧
      (512 ≤ l → getSlot 132 l (chunks7Get dec r) = 0))
    (hM0 : ∀ j < 256, 0 ≤ M j ∧ M j ≤ 3000)
    (hcNorm : ∀ j < 256, ∀ r < 7, ‖c j r‖ ≤ M j)
    (hcEq : ∀ j < 256, ∀ r < 7,
      (c j r).re = (((getSlot 132 (2 * j) (chunks7Get dec r) : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R ∧
      (c j r).im = (((getSlot 132 (2 * j + 1) (chunks7Get dec r) : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R)
    (hLinNorm : ∀ j < 256,
      let z0 : ℝ := if dNeg then -((zMid48 : ℝ) / Q48R) else (zMid48 : ℝ) / Q48R
      let P0 : ℂ := ∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c j r
      let P1 : ℂ := ∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c j (r + 1)
      ‖P0 + ((((j : ℝ) - 128) * ((dz48 : ℝ) / Q48R) : ℝ) : ℂ) * P1‖ ≤ 940)
    (hBias : biasCorrVec = Nat.mul BIAS_D128_VEC256 (Nat.shiftLeft dz48 37))
    (hRaw : rawPack = buildRawPack256 dNeg zMid48 dz48 biasCorrVec dec) :
    ∀ j < 256,
      let raw := Nat.land (Nat.shiftRight rawPack (j * KRON_SLOT)) MASK128
      let rawRe := Nat.land raw MASK64
      let rawIm := Nat.shiftRight raw 64
      let rawC : ℂ := ⟨(((rawRe : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R, (((rawIm : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R⟩
      let z0 : ℝ := if dNeg then -((zMid48 : ℝ) / Q48R) else (zMid48 : ℝ) / Q48R
      let P0 : ℂ := ∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c j r
      let P1 : ℂ := ∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c j (r + 1)
      ‖rawC - (P0 + ((((j : ℝ) - 128) * ((dz48 : ℝ) / Q48R) : ℝ) : ℂ) * P1)‖ ≤
        1.42 * (10 * M j + 15) / Q48R := by
  set s1 := zMid48
  set s2 := Nat.shiftRight (Nat.mul s1 zMid48) 49
  set s3 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul s2 zMid48) 48) inv3_48N) 48
  set s4 := Nat.shiftRight (Nat.mul s3 zMid48) 50
  set s5 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul s4 zMid48) 48) inv5_48N) 48
  set s6 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul s5 zMid48) 48) inv6_48N) 48
  have hS := taylorScalars6_spec hzLe
  obtain ⟨⟨hs1B, hs2B, hs3B, hs4B, hs5B, hs6B⟩, hs1E, hs2E, hs3E, hs4E, hs5E, hs6E⟩ := hS
  change s1 ≤ 5 * 2 ^ 45 at hs1B; change s2 ≤ 2 ^ 46 at hs2B; change s3 ≤ 2 ^ 44 at hs3B
  change s4 ≤ 2 ^ 42 at hs4B; change s5 ≤ 2 ^ 40 at hs5B; change s6 ≤ 2 ^ 38 at hs6B
  set q1 := scaleLeaf256 dec.b1 s1; set q2 := scaleLeaf256 dec.b2 s2; set q3 := scaleLeaf256 dec.b3 s3
  set q4 := scaleLeaf256 dec.b4 s4; set q5 := scaleLeaf256 dec.b5 s5; set q6 := scaleLeaf256 dec.b6 s6
  set p2 := scaleLeaf256 dec.b2 s1; set p3 := scaleLeaf256 dec.b3 s2; set p4 := scaleLeaf256 dec.b4 s3
  set p5 := scaleLeaf256 dec.b5 s4; set p6 := scaleLeaf256 dec.b6 s5
  have hqSlot : ∀ (r s : Nat), r < 7 → s < 2 ^ 48 → ∀ l,
      getSlot 132 l (scaleLeaf256 (chunks7Get dec r) s) =
        if l < 512 then getSlot 132 l (chunks7Get dec r) * s / 2 ^ 48 else 0 := fun r s hr hs l =>
    scaleLeaf256_slot_eq (hdecB r hr) hs l
  have hscB : ∀ (r s : Nat), r < 7 → s < 2 ^ 48 → ∀ l,
      (l < 512 → getSlot 132 l (scaleLeaf256 (chunks7Get dec r) s) < 2 ^ 81) ∧
      (512 ≤ l → getSlot 132 l (scaleLeaf256 (chunks7Get dec r) s) = 0) := fun r s hr hs l => by
    rw [hqSlot r s hr hs l]
    refine ⟨fun hl => ?_, fun hge => by simp only [Nat.not_lt.mpr hge, ↓reduceIte]⟩
    simp only [hl, ↓reduceIte]
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (Nat.mul_lt_mul'' ((hdecB r hr l).1 hl) hs) (by decide : 2 ^ 81 * 2 ^ 48 ≤ 2 ^ 81 * 2 ^ 48))
  have hq26B : ∀ l, (l < 512 → getSlot 132 l (Nat.add q2 q6) =
        getSlot 132 l dec.b2 * s2 / 2 ^ 48 + getSlot 132 l dec.b6 * s6 / 2 ^ 48 ∧
        getSlot 132 l (Nat.add q2 q6) < 2 ^ 81) ∧
      (512 ≤ l → getSlot 132 l (Nat.add q2 q6) = 0) := by
    have hadd : ∀ l, getSlot 132 l (Nat.add q2 q6) = getSlot 132 l q2 + getSlot 132 l q6 :=
      getSlot_add fun t => by
        by_cases ht : t < 512
        · have h1 := (hscB 2 s2 (by decide) (hs2B.trans_lt (by decide)) t).1 ht
          have h2 := (hscB 6 s6 (by decide) (hs6B.trans_lt (by decide)) t).1 ht
          change getSlot 132 t q2 < 2 ^ 81 at h1; change getSlot 132 t q6 < 2 ^ 81 at h2; omega
        · have h1 := (hscB 2 s2 (by decide) (hs2B.trans_lt (by decide)) t).2 (Nat.le_of_not_lt ht)
          have h2 := (hscB 6 s6 (by decide) (hs6B.trans_lt (by decide)) t).2 (Nat.le_of_not_lt ht)
          change getSlot 132 t q2 = 0 at h1; change getSlot 132 t q6 = 0 at h2; rw [h1, h2]; decide
    intro l; rw [hadd l]
    have h2 := hqSlot 2 s2 (by decide) (hs2B.trans_lt (by decide)) l
    have h6 := hqSlot 6 s6 (by decide) (hs6B.trans_lt (by decide)) l
    change getSlot 132 l q2 = _ at h2; change getSlot 132 l q6 = _ at h6
    rw [h2, h6]
    refine ⟨fun hl => ?_, fun hge => by simp [Nat.not_lt.mpr hge]⟩
    simp only [hl, ↓reduceIte]; refine ⟨rfl, ?_⟩
    have hb2 := (hdecB 2 (by decide) l).1 hl; have hb6 := (hdecB 6 (by decide) l).1 hl
    change getSlot 132 l dec.b2 < 2 ^ 81 at hb2; change getSlot 132 l dec.b6 < 2 ^ 81 at hb6
    have hd2 : getSlot 132 l dec.b2 * s2 / 2 ^ 48 < 2 ^ 79 :=
      Nat.div_lt_of_lt_mul (calc getSlot 132 l dec.b2 * s2 ≤ (2 ^ 81 - 1) * 2 ^ 46 := Nat.mul_le_mul (by omega) hs2B
        _ < 2 ^ 79 * 2 ^ 48 := by decide)
    have hd6 : getSlot 132 l dec.b6 * s6 / 2 ^ 48 < 2 ^ 79 :=
      Nat.div_lt_of_lt_mul (calc getSlot 132 l dec.b6 * s6 ≤ (2 ^ 81 - 1) * 2 ^ 38 := Nat.mul_le_mul (by omega) hs6B
        _ < 2 ^ 79 * 2 ^ 48 := by decide)
    change getSlot 132 l dec.b2 * s2 / 2 ^ 48 + getSlot 132 l dec.b6 * s6 / 2 ^ 48 < 2 ^ 81
    omega
  set evenV0 := Nat.sub (Nat.add (Nat.add dec.b0 q4) BIAS4_132_256) (Nat.add q2 q6)
  set oddV0  := Nat.sub (Nat.add (Nat.add q1 q5) BIAS4_132_256) q3
  set dEvenV := Nat.sub (Nat.add (Nat.add dec.b1 p5) BIAS4_132_256) p3
  set dOddV  := Nat.sub (Nat.add (Nat.add p2 p6) BIAS4_132_256) p4
  have hEv0 := vec132_combine4 (hdecB 0 (by decide)) (hscB 4 s4 (by decide) (hs4B.trans_lt (by decide)))
    (fun l => ⟨fun hl => (hq26B l).1 hl |>.2, (hq26B l).2⟩)
  have hOd0 := vec132_combine4 (hscB 1 s1 (by decide) (hs1B.trans_lt (by decide)))
    (hscB 5 s5 (by decide) (hs5B.trans_lt (by decide))) (hscB 3 s3 (by decide) (hs3B.trans_lt (by decide)))
  have hdEv := vec132_combine4 (hdecB 1 (by decide)) (hscB 5 s4 (by decide) (hs4B.trans_lt (by decide)))
    (hscB 3 s2 (by decide) (hs2B.trans_lt (by decide)))
  have hdOd := vec132_combine4 (hscB 2 s1 (by decide) (hs1B.trans_lt (by decide)))
    (hscB 6 s5 (by decide) (hs5B.trans_lt (by decide))) (hscB 4 s3 (by decide) (hs3B.trans_lt (by decide)))
  set eBias0 := Nat.sub (Nat.add FIVE_BIAS80 (Nat.shiftLeft s4 32)) (Nat.shiftLeft (Nat.add s2 s6) 32)
  set oBias0 := Nat.sub (Nat.add FOUR_BIAS80 (Nat.shiftLeft (Nat.add s1 s5) 32)) (Nat.shiftLeft s3 32)
  set dEBias := Nat.sub (Nat.add FIVE_BIAS80 (Nat.shiftLeft s4 32)) (Nat.shiftLeft s2 32)
  set dOBias := Nat.sub (Nat.add FOUR_BIAS80 (Nat.shiftLeft (Nat.add s1 s5) 32)) (Nat.shiftLeft s3 32)
  have hFIVE80 : FIVE_BIAS80 = 5 * 2 ^ 80 := by unfold FIVE_BIAS80 BIAS_80; decide
  have hFOUR80 : FOUR_BIAS80 = 4 * 2 ^ 80 := by unfold FOUR_BIAS80 BIAS_80; decide
  have heB0Lt : eBias0 < 2 ^ 83 := by
    dsimp only [eBias0]; simp only [nat_sub_eq, nat_add_eq, nat_shiftLeft_mul]; rw [hFIVE80]; omega
  have hoB0Lt : oBias0 < 2 ^ 83 := by
    dsimp only [oBias0]; simp only [nat_sub_eq, nat_add_eq, nat_shiftLeft_mul]; rw [hFOUR80]; omega
  have hdEBLt : dEBias < 2 ^ 83 := by
    dsimp only [dEBias]; simp only [nat_sub_eq, nat_add_eq, nat_shiftLeft_mul]; rw [hFIVE80]; omega
  have hdOBLt : dOBias < 2 ^ 83 := by
    dsimp only [dOBias]; simp only [nat_sub_eq, nat_add_eq, nat_shiftLeft_mul]; rw [hFOUR80]; omega
  have hEvSp := split132_mask88_256 (v := evenV0) (fun l => ⟨fun hl => ((hEv0 l).1 hl).2.1.trans (by decide), (hEv0 l).2⟩)
  have hOdSp := split132_mask88_256 (v := oddV0) (fun l => ⟨fun hl => ((hOd0 l).1 hl).2.1.trans (by decide), (hOd0 l).2⟩)
  have hdEvSp := split132_mask88_256 (v := dEvenV) (fun l => ⟨fun hl => ((hdEv l).1 hl).2.1.trans (by decide), (hdEv l).2⟩)
  have hdOdSp := split132_mask88_256 (v := dOddV) (fun l => ⟨fun hl => ((hdOd l).1 hl).2.1.trans (by decide), (hdOd l).2⟩)
  set eRe := Nat.land evenV0 MASK88_256; set eIm := Nat.land (Nat.shiftRight evenV0 132) MASK88_256
  set oRe := Nat.land oddV0 MASK88_256; set oIm := Nat.land (Nat.shiftRight oddV0 132) MASK88_256
  set deRe := Nat.land dEvenV MASK88_256; set deIm := Nat.land (Nat.shiftRight dEvenV 132) MASK88_256
  set doRe := Nat.land dOddV MASK88_256; set doIm := Nat.land (Nat.shiftRight dOddV 132) MASK88_256
  have h83 : ∀ (vec : Nat) (h : ∀ l, (l < 512 → getSlot 132 l vec < 2 ^ 83) ∧ (512 ≤ l → getSlot 132 l vec = 0)),
      (∀ j, (j < 256 → getSlot 264 j (Nat.land vec MASK88_256) < 2 ^ 83) ∧ (256 ≤ j → getSlot 264 j (Nat.land vec MASK88_256) = 0)) ∧
      (∀ j, (j < 256 → getSlot 264 j (Nat.land (Nat.shiftRight vec 132) MASK88_256) < 2 ^ 83) ∧ (256 ≤ j → getSlot 264 j (Nat.land (Nat.shiftRight vec 132) MASK88_256) = 0)) := by
    intro vec h
    have hsp := split132_mask88_256 (v := vec) (fun l => ⟨fun hl => ((h l).1 hl).trans (by decide), (h l).2⟩)
    exact ⟨fun j => by rw [hsp.1 j]; exact ⟨fun hj => by simp only [hj, ↓reduceIte]; exact (h (2 * j)).1 (by omega), fun hge => by simp only [Nat.not_lt.mpr hge, ↓reduceIte]⟩,
           fun j => by rw [hsp.2 j]; exact ⟨fun hj => by simp only [hj, ↓reduceIte]; exact (h (2 * j + 1)).1 (by omega), fun hge => by simp only [Nat.not_lt.mpr hge, ↓reduceIte]⟩⟩
  have hEv83 := h83 evenV0 (fun l => ⟨fun hl => ((hEv0 l).1 hl).2.1, (hEv0 l).2⟩)
  have hOd83 := h83 oddV0 (fun l => ⟨fun hl => ((hOd0 l).1 hl).2.1, (hOd0 l).2⟩)
  have hdEv83 := h83 dEvenV (fun l => ⟨fun hl => ((hdEv l).1 hl).2.1, (hdEv l).2⟩)
  have hdOd83 := h83 dOddV (fun l => ⟨fun hl => ((hdOd l).1 hl).2.1, (hdOd l).2⟩)
  -- Per-slot errors of `eRe/eIm`, `oRe/oIm`, `deRe/deIm`, `doRe/doIm` against exact even/odd sums at `z = zMid48/Q48R`:
  set zm : ℝ := (zMid48 : ℝ) / Q48R
  have hSlotErr : ∀ j < 256,
      let ER := (c j 0).re - (c j 2).re * (zm ^ 2 / 2) + (c j 4).re * (zm ^ 4 / 24) - (c j 6).re * (zm ^ 6 / 720)
      let EI := (c j 0).im - (c j 2).im * (zm ^ 2 / 2) + (c j 4).im * (zm ^ 4 / 24) - (c j 6).im * (zm ^ 6 / 720)
      let OR_ := (c j 1).re * zm - (c j 3).re * (zm ^ 3 / 6) + (c j 5).re * (zm ^ 5 / 120)
      let OI := (c j 1).im * zm - (c j 3).im * (zm ^ 3 / 6) + (c j 5).im * (zm ^ 5 / 120)
      let dER := (c j 1).re - (c j 3).re * (zm ^ 2 / 2) + (c j 5).re * (zm ^ 4 / 24)
      let dEI := (c j 1).im - (c j 3).im * (zm ^ 2 / 2) + (c j 5).im * (zm ^ 4 / 24)
      let dOR := (c j 2).re * zm - (c j 4).re * (zm ^ 3 / 6) + (c j 6).re * (zm ^ 5 / 120)
      let dOI := (c j 2).im * zm - (c j 4).im * (zm ^ 3 / 6) + (c j 6).im * (zm ^ 5 / 120)
      |((getSlot 264 j eRe : ℝ) - (eBias0 : ℝ)) / Q48R - ER| ≤ (5 * M j + 3) / Q48R ∧
      |((getSlot 264 j eIm : ℝ) - (eBias0 : ℝ)) / Q48R - EI| ≤ (5 * M j + 3) / Q48R ∧
      |((getSlot 264 j oRe : ℝ) - (oBias0 : ℝ)) / Q48R - OR_| ≤ (4 * M j + 3) / Q48R ∧
      |((getSlot 264 j oIm : ℝ) - (oBias0 : ℝ)) / Q48R - OI| ≤ (4 * M j + 3) / Q48R ∧
      |((getSlot 264 j deRe : ℝ) - (dEBias : ℝ)) / Q48R - dER| ≤ (3 * M j + 2) / Q48R ∧
      |((getSlot 264 j deIm : ℝ) - (dEBias : ℝ)) / Q48R - dEI| ≤ (3 * M j + 2) / Q48R ∧
      |((getSlot 264 j doRe : ℝ) - (dOBias : ℝ)) / Q48R - dOR| ≤ (4 * M j + 3) / Q48R ∧
      |((getSlot 264 j doIm : ℝ) - (dOBias : ℝ)) / Q48R - dOI| ≤ (4 * M j + 3) / Q48R := by
    intro j hj ER EI OR_ OI dER dEI dOR dOI
    have h5R : (FIVE_BIAS80 : ℝ) = 5 * (BIAS_80 : ℝ) := by unfold FIVE_BIAS80; rw [nat_mul_eq, Nat.cast_mul]; norm_num
    have h4R : (FOUR_BIAS80 : ℝ) = 4 * (BIAS_80 : ℝ) := by unfold FOUR_BIAS80; rw [nat_mul_eq, Nat.cast_mul]; norm_num
    have hB80R : (BIAS_80 : ℝ) = 2 ^ 80 := by unfold BIAS_80; norm_num
    have heB0R : (eBias0 : ℝ) = 5 * (BIAS_80 : ℝ) + ((s4 * 2 ^ 32 : Nat) : ℝ) - ((s2 * 2 ^ 32 : Nat) : ℝ) - ((s6 * 2 ^ 32 : Nat) : ℝ) := by
      have hle : Nat.shiftLeft (Nat.add s2 s6) 32 ≤ Nat.add FIVE_BIAS80 (Nat.shiftLeft s4 32) := by
        simp only [nat_shiftLeft_mul, nat_add_eq]; rw [hFIVE80]; omega
      dsimp only [eBias0]; rw [nat_sub_eq, Nat.cast_sub hle]; simp only [nat_add_eq, nat_shiftLeft_mul, Nat.cast_add, Nat.cast_mul]
      rw [h5R, hB80R]; ring
    have hoB0R : (oBias0 : ℝ) = 4 * (BIAS_80 : ℝ) + ((s1 * 2 ^ 32 : Nat) : ℝ) + ((s5 * 2 ^ 32 : Nat) : ℝ) - ((s3 * 2 ^ 32 : Nat) : ℝ) := by
      have hle : Nat.shiftLeft s3 32 ≤ Nat.add FOUR_BIAS80 (Nat.shiftLeft (Nat.add s1 s5) 32) := by
        simp only [nat_shiftLeft_mul, nat_add_eq]; rw [hFOUR80]; omega
      dsimp only [oBias0]; rw [nat_sub_eq, Nat.cast_sub hle]; simp only [nat_add_eq, nat_shiftLeft_mul, Nat.cast_add, Nat.cast_mul]
      rw [h4R, hB80R]; ring
    have hdEBR : (dEBias : ℝ) = 5 * (BIAS_80 : ℝ) + ((s4 * 2 ^ 32 : Nat) : ℝ) - ((s2 * 2 ^ 32 : Nat) : ℝ) := by
      have hle : Nat.shiftLeft s2 32 ≤ Nat.add FIVE_BIAS80 (Nat.shiftLeft s4 32) := by
        simp only [nat_shiftLeft_mul, nat_add_eq]; rw [hFIVE80]; omega
      dsimp only [dEBias]; rw [nat_sub_eq, Nat.cast_sub hle]; simp only [nat_add_eq, nat_shiftLeft_mul, Nat.cast_add, Nat.cast_mul]
      rw [h5R, hB80R]; ring
    have hdOBR : (dOBias : ℝ) = 4 * (BIAS_80 : ℝ) + ((s1 * 2 ^ 32 : Nat) : ℝ) + ((s5 * 2 ^ 32 : Nat) : ℝ) - ((s3 * 2 ^ 32 : Nat) : ℝ) := hoB0R
    have hMnn := (hM0 j hj).1
    have hcr := fun r hr => (Complex.abs_re_le_norm (c j r)).trans (hcNorm j hj r hr)
    have hci := fun r hr => (Complex.abs_im_le_norm (c j r)).trans (hcNorm j hj r hr)
    -- Helper for the 4 coordinate pairs `(l = 2*j, x = re)` and `(l = 2*j+1, x = im)`:
    have hcoord4 : ∀ (l : Nat) (hl : l < 512) (f : Nat → ℝ),
        (∀ r < 7, f r = (((getSlot 132 l (chunks7Get dec r) : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R ∧ |f r| ≤ M j) →
        |((getSlot 132 l evenV0 : ℝ) - (eBias0 : ℝ)) / Q48R - (f 0 - f 2 * (zm ^ 2 / 2) + f 4 * (zm ^ 4 / 24) - f 6 * (zm ^ 6 / 720))| ≤ (5 * M j + 3) / Q48R ∧
        |((getSlot 132 l oddV0 : ℝ) - (oBias0 : ℝ)) / Q48R - (f 1 * zm - f 3 * (zm ^ 3 / 6) + f 5 * (zm ^ 5 / 120))| ≤ (4 * M j + 3) / Q48R ∧
        |((getSlot 132 l dEvenV : ℝ) - (dEBias : ℝ)) / Q48R - (f 1 - f 3 * (zm ^ 2 / 2) + f 5 * (zm ^ 4 / 24))| ≤ (3 * M j + 2) / Q48R ∧
        |((getSlot 132 l dOddV : ℝ) - (dOBias : ℝ)) / Q48R - (f 2 * zm - f 4 * (zm ^ 3 / 6) + f 6 * (zm ^ 5 / 120))| ≤ (4 * M j + 3) / Q48R := by
      intro l hl f hf
      have hT := fun (r sk : Nat) (hr : r < 7) (exS eS : ℝ) (hS : |(sk : ℝ) / Q48R - exS| ≤ eS / Q48R) =>
        scale80_term_err (hf r hr).1 (hf r hr).2 hMnn hS
      have hs1E' : |(s1 : ℝ) / Q48R - zm| ≤ 0 / Q48R := by rw [zero_div]; exact hs1E.le
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hE := (hEv0 l).1 hl
        change getSlot 132 l evenV0 = getSlot 132 l dec.b0 + getSlot 132 l q4 + 4 * BIAS_80 - getSlot 132 l (Nat.add q2 q6) ∧
          getSlot 132 l evenV0 < 2 ^ 83 ∧ getSlot 132 l (Nat.add q2 q6) ≤ getSlot 132 l dec.b0 + getSlot 132 l q4 + 4 * BIAS_80 at hE
        have hq4l := hqSlot 4 s4 (by decide) (hs4B.trans_lt (by decide)) l
        change getSlot 132 l q4 = if l < 512 then getSlot 132 l dec.b4 * s4 / 2 ^ 48 else 0 at hq4l
        rw [hE.1, Nat.cast_sub hE.2.2, ((hq26B l).1 hl).1, hq4l, heB0R]
        simp only [hl, ↓reduceIte]
        have hf0' : ((getSlot 132 l dec.b0 : ℝ) - (BIAS_80 : ℝ)) / Q48R = f 0 := by
          have := (hf 0 (by decide)).1; push_cast at this; exact this.symm
        have hsp : ((((getSlot 132 l dec.b0 + getSlot 132 l dec.b4 * s4 / 2 ^ 48 + 4 * BIAS_80 : Nat) : ℝ) -
            ((getSlot 132 l dec.b2 * s2 / 2 ^ 48 + getSlot 132 l dec.b6 * s6 / 2 ^ 48 : Nat) : ℝ)) -
            (5 * (BIAS_80 : ℝ) + ((s4 * 2 ^ 32 : Nat) : ℝ) - ((s2 * 2 ^ 32 : Nat) : ℝ) - ((s6 * 2 ^ 32 : Nat) : ℝ))) / Q48R -
            (f 0 - f 2 * (zm ^ 2 / 2) + f 4 * (zm ^ 4 / 24) - f 6 * (zm ^ 6 / 720)) =
            (((getSlot 132 l dec.b4 * s4 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s4 * 2 ^ 32 : Nat) : ℝ) / Q48R - f 4 * (zm ^ 4 / 24)) -
            (((getSlot 132 l dec.b2 * s2 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s2 * 2 ^ 32 : Nat) : ℝ) / Q48R - f 2 * (zm ^ 2 / 2)) -
            (((getSlot 132 l dec.b6 * s6 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s6 * 2 ^ 32 : Nat) : ℝ) / Q48R - f 6 * (zm ^ 6 / 720)) := by
          rw [← hf0']; push_cast; ring
        rw [hsp]
        have t4 := hT 4 s4 (by decide) (zm ^ 4 / 24) 2 hs4E
        have t2 := hT 2 s2 (by decide) (zm ^ 2 / 2) 1 hs2E
        have t6 := hT 6 s6 (by decide) (zm ^ 6 / 720) 2 hs6E
        rw [show chunks7Get dec 4 = dec.b4 from rfl] at t4
        rw [show chunks7Get dec 2 = dec.b2 from rfl] at t2
        rw [show chunks7Get dec 6 = dec.b6 from rfl] at t6
        refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
        have hsum : (M j * 2 + 1) / Q48R + (M j * 1 + 1) / Q48R + (M j * 2 + 1) / Q48R = (5 * M j + 3) / Q48R := by ring
        linarith only [t4, t2, t6, hsum]
      · have hO := (hOd0 l).1 hl
        change getSlot 132 l oddV0 = getSlot 132 l q1 + getSlot 132 l q5 + 4 * BIAS_80 - getSlot 132 l q3 ∧
          getSlot 132 l oddV0 < 2 ^ 83 ∧ getSlot 132 l q3 ≤ getSlot 132 l q1 + getSlot 132 l q5 + 4 * BIAS_80 at hO
        have hq1l := hqSlot 1 s1 (by decide) (hs1B.trans_lt (by decide)) l
        have hq5l := hqSlot 5 s5 (by decide) (hs5B.trans_lt (by decide)) l
        have hq3l := hqSlot 3 s3 (by decide) (hs3B.trans_lt (by decide)) l
        change getSlot 132 l q1 = if l < 512 then getSlot 132 l dec.b1 * s1 / 2 ^ 48 else 0 at hq1l
        change getSlot 132 l q5 = if l < 512 then getSlot 132 l dec.b5 * s5 / 2 ^ 48 else 0 at hq5l
        change getSlot 132 l q3 = if l < 512 then getSlot 132 l dec.b3 * s3 / 2 ^ 48 else 0 at hq3l
        rw [hO.1, Nat.cast_sub hO.2.2, hq1l, hq5l, hq3l, hoB0R]
        simp only [hl, ↓reduceIte]
        have hsp : ((((getSlot 132 l dec.b1 * s1 / 2 ^ 48 + getSlot 132 l dec.b5 * s5 / 2 ^ 48 + 4 * BIAS_80 : Nat) : ℝ) -
            ((getSlot 132 l dec.b3 * s3 / 2 ^ 48 : Nat) : ℝ)) -
            (4 * (BIAS_80 : ℝ) + ((s1 * 2 ^ 32 : Nat) : ℝ) + ((s5 * 2 ^ 32 : Nat) : ℝ) - ((s3 * 2 ^ 32 : Nat) : ℝ))) / Q48R -
            (f 1 * zm - f 3 * (zm ^ 3 / 6) + f 5 * (zm ^ 5 / 120)) =
            (((getSlot 132 l dec.b1 * s1 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s1 * 2 ^ 32 : Nat) : ℝ) / Q48R - f 1 * zm) +
            (((getSlot 132 l dec.b5 * s5 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s5 * 2 ^ 32 : Nat) : ℝ) / Q48R - f 5 * (zm ^ 5 / 120)) -
            (((getSlot 132 l dec.b3 * s3 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s3 * 2 ^ 32 : Nat) : ℝ) / Q48R - f 3 * (zm ^ 3 / 6)) := by
          push_cast; ring
        rw [hsp]
        have t1 := hT 1 s1 (by decide) zm 0 hs1E'
        have t5 := hT 5 s5 (by decide) (zm ^ 5 / 120) 2 hs5E
        have t3 := hT 3 s3 (by decide) (zm ^ 3 / 6) 2 hs3E
        rw [show chunks7Get dec 1 = dec.b1 from rfl] at t1
        rw [show chunks7Get dec 5 = dec.b5 from rfl] at t5
        rw [show chunks7Get dec 3 = dec.b3 from rfl] at t3
        refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
        have hsum : (M j * 0 + 1) / Q48R + (M j * 2 + 1) / Q48R + (M j * 2 + 1) / Q48R = (4 * M j + 3) / Q48R := by ring
        linarith only [t1, t5, t3, hsum]
      · have hE := (hdEv l).1 hl
        change getSlot 132 l dEvenV = getSlot 132 l dec.b1 + getSlot 132 l p5 + 4 * BIAS_80 - getSlot 132 l p3 ∧
          getSlot 132 l dEvenV < 2 ^ 83 ∧ getSlot 132 l p3 ≤ getSlot 132 l dec.b1 + getSlot 132 l p5 + 4 * BIAS_80 at hE
        have hp5l := hqSlot 5 s4 (by decide) (hs4B.trans_lt (by decide)) l
        have hp3l := hqSlot 3 s2 (by decide) (hs2B.trans_lt (by decide)) l
        change getSlot 132 l p5 = if l < 512 then getSlot 132 l dec.b5 * s4 / 2 ^ 48 else 0 at hp5l
        change getSlot 132 l p3 = if l < 512 then getSlot 132 l dec.b3 * s2 / 2 ^ 48 else 0 at hp3l
        rw [hE.1, Nat.cast_sub hE.2.2, hp5l, hp3l, hdEBR]
        simp only [hl, ↓reduceIte]
        have hf1' : ((getSlot 132 l dec.b1 : ℝ) - (BIAS_80 : ℝ)) / Q48R = f 1 := by
          have := (hf 1 (by decide)).1; push_cast at this; exact this.symm
        have hsp : ((((getSlot 132 l dec.b1 + getSlot 132 l dec.b5 * s4 / 2 ^ 48 + 4 * BIAS_80 : Nat) : ℝ) -
            ((getSlot 132 l dec.b3 * s2 / 2 ^ 48 : Nat) : ℝ)) -
            (5 * (BIAS_80 : ℝ) + ((s4 * 2 ^ 32 : Nat) : ℝ) - ((s2 * 2 ^ 32 : Nat) : ℝ))) / Q48R -
            (f 1 - f 3 * (zm ^ 2 / 2) + f 5 * (zm ^ 4 / 24)) =
            (((getSlot 132 l dec.b5 * s4 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s4 * 2 ^ 32 : Nat) : ℝ) / Q48R - f 5 * (zm ^ 4 / 24)) -
            (((getSlot 132 l dec.b3 * s2 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s2 * 2 ^ 32 : Nat) : ℝ) / Q48R - f 3 * (zm ^ 2 / 2)) := by
          rw [← hf1']; push_cast; ring
        rw [hsp]
        have t5 := hT 5 s4 (by decide) (zm ^ 4 / 24) 2 hs4E
        have t3 := hT 3 s2 (by decide) (zm ^ 2 / 2) 1 hs2E
        rw [show chunks7Get dec 5 = dec.b5 from rfl] at t5
        rw [show chunks7Get dec 3 = dec.b3 from rfl] at t3
        refine (abs_sub _ _).trans ?_
        have hsum : (M j * 2 + 1) / Q48R + (M j * 1 + 1) / Q48R = (3 * M j + 2) / Q48R := by ring
        linarith only [t5, t3, hsum]
      · have hO := (hdOd l).1 hl
        change getSlot 132 l dOddV = getSlot 132 l p2 + getSlot 132 l p6 + 4 * BIAS_80 - getSlot 132 l p4 ∧
          getSlot 132 l dOddV < 2 ^ 83 ∧ getSlot 132 l p4 ≤ getSlot 132 l p2 + getSlot 132 l p6 + 4 * BIAS_80 at hO
        have hp2l := hqSlot 2 s1 (by decide) (hs1B.trans_lt (by decide)) l
        have hp6l := hqSlot 6 s5 (by decide) (hs5B.trans_lt (by decide)) l
        have hp4l := hqSlot 4 s3 (by decide) (hs3B.trans_lt (by decide)) l
        change getSlot 132 l p2 = if l < 512 then getSlot 132 l dec.b2 * s1 / 2 ^ 48 else 0 at hp2l
        change getSlot 132 l p6 = if l < 512 then getSlot 132 l dec.b6 * s5 / 2 ^ 48 else 0 at hp6l
        change getSlot 132 l p4 = if l < 512 then getSlot 132 l dec.b4 * s3 / 2 ^ 48 else 0 at hp4l
        rw [hO.1, Nat.cast_sub hO.2.2, hp2l, hp6l, hp4l, hdOBR]
        simp only [hl, ↓reduceIte]
        have hsp : ((((getSlot 132 l dec.b2 * s1 / 2 ^ 48 + getSlot 132 l dec.b6 * s5 / 2 ^ 48 + 4 * BIAS_80 : Nat) : ℝ) -
            ((getSlot 132 l dec.b4 * s3 / 2 ^ 48 : Nat) : ℝ)) -
            (4 * (BIAS_80 : ℝ) + ((s1 * 2 ^ 32 : Nat) : ℝ) + ((s5 * 2 ^ 32 : Nat) : ℝ) - ((s3 * 2 ^ 32 : Nat) : ℝ))) / Q48R -
            (f 2 * zm - f 4 * (zm ^ 3 / 6) + f 6 * (zm ^ 5 / 120)) =
            (((getSlot 132 l dec.b2 * s1 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s1 * 2 ^ 32 : Nat) : ℝ) / Q48R - f 2 * zm) +
            (((getSlot 132 l dec.b6 * s5 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s5 * 2 ^ 32 : Nat) : ℝ) / Q48R - f 6 * (zm ^ 5 / 120)) -
            (((getSlot 132 l dec.b4 * s3 / 2 ^ 48 : Nat) : ℝ) / Q48R - ((s3 * 2 ^ 32 : Nat) : ℝ) / Q48R - f 4 * (zm ^ 3 / 6)) := by
          push_cast; ring
        rw [hsp]
        have t2 := hT 2 s1 (by decide) zm 0 hs1E'
        have t6 := hT 6 s5 (by decide) (zm ^ 5 / 120) 2 hs5E
        have t4 := hT 4 s3 (by decide) (zm ^ 3 / 6) 2 hs3E
        rw [show chunks7Get dec 2 = dec.b2 from rfl] at t2
        rw [show chunks7Get dec 6 = dec.b6 from rfl] at t6
        rw [show chunks7Get dec 4 = dec.b4 from rfl] at t4
        refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
        have hsum : (M j * 0 + 1) / Q48R + (M j * 2 + 1) / Q48R + (M j * 2 + 1) / Q48R = (4 * M j + 3) / Q48R := by ring
        linarith only [t2, t6, t4, hsum]
    have hR := hcoord4 (2 * j) (by omega) (fun r => (c j r).re) (fun r hr => ⟨(hcEq j hj r hr).1, hcr r hr⟩)
    have hI := hcoord4 (2 * j + 1) (by omega) (fun r => (c j r).im) (fun r hr => ⟨(hcEq j hj r hr).2, hci r hr⟩)
    rw [hEvSp.1 j, hEvSp.2 j, hOdSp.1 j, hOdSp.2 j, hdEvSp.1 j, hdEvSp.2 j, hdOdSp.1 j, hdOdSp.2 j]
    simp only [hj, ↓reduceIte]
    exact ⟨hR.1, hI.1, hR.2.1, hI.2.1, hR.2.2.1, hI.2.2.1, hR.2.2.2, hI.2.2.2⟩
  -- Assemble `f0Re, f0Im, f1Re, f1Im` via `f0f1_add`, `f0f1_sub`, `f0f1_neg_add` and invoke `foldLinear256_slot_eq`:
  set f0Re := if dNeg then Nat.sub (Nat.add eRe (Nat.mul ONES256_264 (Nat.add oBias0 BIAS_F0))) (Nat.add oIm (Nat.mul ONES256_264 eBias0))
              else Nat.sub (Nat.add (Nat.add eRe oIm) (Nat.mul ONES256_264 BIAS_F0)) (Nat.mul ONES256_264 (Nat.add eBias0 oBias0))
  set f0Im := if dNeg then Nat.sub (Nat.add (Nat.add eIm oRe) (Nat.mul ONES256_264 BIAS_F0)) (Nat.mul ONES256_264 (Nat.add eBias0 oBias0))
              else Nat.sub (Nat.add eIm (Nat.mul ONES256_264 (Nat.add oBias0 BIAS_F0))) (Nat.add oRe (Nat.mul ONES256_264 eBias0))
  set f1Re := if dNeg then Nat.sub (Nat.add (Nat.add deIm doRe) (Nat.mul ONES256_264 BIAS_F0)) (Nat.mul ONES256_264 (Nat.add dEBias dOBias))
              else Nat.sub (Nat.add deIm (Nat.mul ONES256_264 (Nat.add dOBias BIAS_F0))) (Nat.add doRe (Nat.mul ONES256_264 dEBias))
  set f1Im := if dNeg then Nat.sub (Nat.add doIm (Nat.mul ONES256_264 (Nat.add dEBias BIAS_F0))) (Nat.add deRe (Nat.mul ONES256_264 dOBias))
              else Nat.sub (Nat.mul ONES256_264 (Nat.add (Nat.add dEBias dOBias) BIAS_F0)) (Nat.add deRe doIm)
  have hf0f1 :
      (∀ j, (j < 256 → getSlot 264 j f0Re < 2 ^ 86) ∧ (256 ≤ j → getSlot 264 j f0Re = 0)) ∧
      (∀ j, (j < 256 → getSlot 264 j f0Im < 2 ^ 86) ∧ (256 ≤ j → getSlot 264 j f0Im = 0)) ∧
      (∀ j, (j < 256 → getSlot 264 j f1Re < 2 ^ 86) ∧ (256 ≤ j → getSlot 264 j f1Re = 0)) ∧
      (∀ j, (j < 256 → getSlot 264 j f1Im < 2 ^ 86) ∧ (256 ≤ j → getSlot 264 j f1Im = 0)) ∧
      ∀ j < 256,
        let z0 : ℝ := if dNeg then -zm else zm
        let P0 : ℂ := ∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c j r
        let P1 : ℂ := ∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c j (r + 1)
        |((getSlot 264 j f0Re : ℝ) - (BIAS_F0 : ℝ)) / Q48R - P0.re| ≤ (9 * M j + 6) / Q48R ∧
        |((getSlot 264 j f0Im : ℝ) - (BIAS_F0 : ℝ)) / Q48R - P0.im| ≤ (9 * M j + 6) / Q48R ∧
        |((getSlot 264 j f1Re : ℝ) - (BIAS_F0 : ℝ)) / Q48R - P1.re| ≤ (7 * M j + 5) / Q48R ∧
        |((getSlot 264 j f1Im : ℝ) - (BIAS_F0 : ℝ)) / Q48R - P1.im| ≤ (7 * M j + 5) / Q48R := by
    cases hd : dNeg
    · have hf0ReEq : f0Re = Nat.sub (Nat.add (Nat.add eRe oIm) (Nat.mul ONES256_264 BIAS_F0)) (Nat.mul ONES256_264 (Nat.add eBias0 oBias0)) := by
        dsimp only [f0Re]; simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have hf0ImEq : f0Im = Nat.sub (Nat.add eIm (Nat.mul ONES256_264 (Nat.add oBias0 BIAS_F0))) (Nat.add oRe (Nat.mul ONES256_264 eBias0)) := by
        dsimp only [f0Im]; simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have hf1ReEq : f1Re = Nat.sub (Nat.add deIm (Nat.mul ONES256_264 (Nat.add dOBias BIAS_F0))) (Nat.add doRe (Nat.mul ONES256_264 dEBias)) := by
        dsimp only [f1Re]; simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have hf1ImEq : f1Im = Nat.sub (Nat.mul ONES256_264 (Nat.add (Nat.add dEBias dOBias) BIAS_F0)) (Nat.add deRe doIm) := by
        dsimp only [f1Im]; simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have ha0R := f0f1_add hEv83.1 hOd83.2 heB0Lt hoB0Lt
      have ha0I := f0f1_sub hEv83.2 hOd83.1 heB0Lt hoB0Lt
      have ha1R := f0f1_sub hdEv83.2 hdOd83.1 hdEBLt hdOBLt
      have ha1I := f0f1_neg_add hdEv83.1 hdOd83.2 hdEBLt hdOBLt
      rw [hf0ReEq, hf0ImEq, hf1ReEq, hf1ImEq]
      refine ⟨fun j => ⟨fun hj => (ha0R j).1 hj |>.1, (ha0R j).2⟩,
              fun j => ⟨fun hj => (ha0I j).1 hj |>.1, (ha0I j).2⟩,
              fun j => ⟨fun hj => (ha1R j).1 hj |>.1, (ha1R j).2⟩,
              fun j => ⟨fun hj => (ha1I j).1 hj |>.1, (ha1I j).2⟩, fun j hj => ?_⟩
      have hSE := hSlotErr j hj
      have hP := buildRawPack256_P0P1_coords false zm (c j)
      set ER := (c j 0).re - (c j 2).re * (zm ^ 2 / 2) + (c j 4).re * (zm ^ 4 / 24) - (c j 6).re * (zm ^ 6 / 720)
      set EI := (c j 0).im - (c j 2).im * (zm ^ 2 / 2) + (c j 4).im * (zm ^ 4 / 24) - (c j 6).im * (zm ^ 6 / 720)
      set OR_ := (c j 1).re * zm - (c j 3).re * (zm ^ 3 / 6) + (c j 5).re * (zm ^ 5 / 120)
      set OI := (c j 1).im * zm - (c j 3).im * (zm ^ 3 / 6) + (c j 5).im * (zm ^ 5 / 120)
      set dER := (c j 1).re - (c j 3).re * (zm ^ 2 / 2) + (c j 5).re * (zm ^ 4 / 24)
      set dEI := (c j 1).im - (c j 3).im * (zm ^ 2 / 2) + (c j 5).im * (zm ^ 4 / 24)
      set dOR := (c j 2).re * zm - (c j 4).re * (zm ^ 3 / 6) + (c j 6).re * (zm ^ 5 / 120)
      set dOI := (c j 2).im * zm - (c j 4).im * (zm ^ 3 / 6) + (c j 6).im * (zm ^ 5 / 120)
      dsimp only at hSE hP
      simp only [Bool.false_eq_true, ↓reduceIte] at hP ⊢
      rw [((ha0R j).1 hj).2, ((ha0I j).1 hj).2, ((ha1R j).1 hj).2, ((ha1I j).1 hj).2, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2]
      have h9 : (5 * M j + 3) / Q48R + (4 * M j + 3) / Q48R = (9 * M j + 6) / Q48R := by ring
      have h7 : (3 * M j + 2) / Q48R + (4 * M j + 3) / Q48R = (7 * M j + 5) / Q48R := by ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show (((getSlot 264 j eRe : ℝ) - eBias0) / Q48R + ((getSlot 264 j oIm : ℝ) - oBias0) / Q48R) - (ER + OI) =
            (((getSlot 264 j eRe : ℝ) - eBias0) / Q48R - ER) + (((getSlot 264 j oIm : ℝ) - oBias0) / Q48R - OI) by ring]
        exact (abs_add_le _ _).trans (by linarith only [hSE.1, hSE.2.2.2.1, h9])
      · rw [show (((getSlot 264 j eIm : ℝ) - eBias0) / Q48R - ((getSlot 264 j oRe : ℝ) - oBias0) / Q48R) - (EI - OR_) =
            (((getSlot 264 j eIm : ℝ) - eBias0) / Q48R - EI) - (((getSlot 264 j oRe : ℝ) - oBias0) / Q48R - OR_) by ring]
        exact (abs_sub _ _).trans (by linarith only [hSE.2.1, hSE.2.2.1, h9])
      · rw [show (((getSlot 264 j deIm : ℝ) - dEBias) / Q48R - ((getSlot 264 j doRe : ℝ) - dOBias) / Q48R) - (dEI - dOR) =
            (((getSlot 264 j deIm : ℝ) - dEBias) / Q48R - dEI) - (((getSlot 264 j doRe : ℝ) - dOBias) / Q48R - dOR) by ring]
        exact (abs_sub _ _).trans (by linarith only [hSE.2.2.2.2.2.1, hSE.2.2.2.2.2.2.1, h7])
      · rw [show (-(((getSlot 264 j deRe : ℝ) - dEBias) / Q48R) - (((getSlot 264 j doIm : ℝ) - dOBias) / Q48R)) - (-dER - dOI) =
            -(((getSlot 264 j deRe : ℝ) - dEBias) / Q48R - dER) - (((getSlot 264 j doIm : ℝ) - dOBias) / Q48R - dOI) by ring]
        exact (abs_sub _ _).trans (by rw [abs_neg]; linarith only [hSE.2.2.2.2.1, hSE.2.2.2.2.2.2.2, h7])
    · have hf0ReEq : f0Re = Nat.sub (Nat.add eRe (Nat.mul ONES256_264 (Nat.add oBias0 BIAS_F0))) (Nat.add oIm (Nat.mul ONES256_264 eBias0)) := by
        dsimp only [f0Re]; simp only [hd, ↓reduceIte]
      have hf0ImEq : f0Im = Nat.sub (Nat.add (Nat.add eIm oRe) (Nat.mul ONES256_264 BIAS_F0)) (Nat.mul ONES256_264 (Nat.add eBias0 oBias0)) := by
        dsimp only [f0Im]; simp only [hd, ↓reduceIte]
      have hf1ReEq : f1Re = Nat.sub (Nat.add (Nat.add deIm doRe) (Nat.mul ONES256_264 BIAS_F0)) (Nat.mul ONES256_264 (Nat.add dEBias dOBias)) := by
        dsimp only [f1Re]; simp only [hd, ↓reduceIte]
      have hf1ImEq : f1Im = Nat.sub (Nat.add doIm (Nat.mul ONES256_264 (Nat.add dEBias BIAS_F0))) (Nat.add deRe (Nat.mul ONES256_264 dOBias)) := by
        dsimp only [f1Im]; simp only [hd, ↓reduceIte]
      have ha0R := f0f1_sub hEv83.1 hOd83.2 heB0Lt hoB0Lt
      have ha0I := f0f1_add hEv83.2 hOd83.1 heB0Lt hoB0Lt
      have ha1R := f0f1_add hdEv83.2 hdOd83.1 hdEBLt hdOBLt
      have ha1I := f0f1_sub hdOd83.2 hdEv83.1 hdOBLt hdEBLt
      rw [hf0ReEq, hf0ImEq, hf1ReEq, hf1ImEq]
      refine ⟨fun j => ⟨fun hj => (ha0R j).1 hj |>.1, (ha0R j).2⟩,
              fun j => ⟨fun hj => (ha0I j).1 hj |>.1, (ha0I j).2⟩,
              fun j => ⟨fun hj => (ha1R j).1 hj |>.1, (ha1R j).2⟩,
              fun j => ⟨fun hj => (ha1I j).1 hj |>.1, (ha1I j).2⟩, fun j hj => ?_⟩
      have hSE := hSlotErr j hj
      have hP := buildRawPack256_P0P1_coords true zm (c j)
      set ER := (c j 0).re - (c j 2).re * (zm ^ 2 / 2) + (c j 4).re * (zm ^ 4 / 24) - (c j 6).re * (zm ^ 6 / 720)
      set EI := (c j 0).im - (c j 2).im * (zm ^ 2 / 2) + (c j 4).im * (zm ^ 4 / 24) - (c j 6).im * (zm ^ 6 / 720)
      set OR_ := (c j 1).re * zm - (c j 3).re * (zm ^ 3 / 6) + (c j 5).re * (zm ^ 5 / 120)
      set OI := (c j 1).im * zm - (c j 3).im * (zm ^ 3 / 6) + (c j 5).im * (zm ^ 5 / 120)
      set dER := (c j 1).re - (c j 3).re * (zm ^ 2 / 2) + (c j 5).re * (zm ^ 4 / 24)
      set dEI := (c j 1).im - (c j 3).im * (zm ^ 2 / 2) + (c j 5).im * (zm ^ 4 / 24)
      set dOR := (c j 2).re * zm - (c j 4).re * (zm ^ 3 / 6) + (c j 6).re * (zm ^ 5 / 120)
      set dOI := (c j 2).im * zm - (c j 4).im * (zm ^ 3 / 6) + (c j 6).im * (zm ^ 5 / 120)
      dsimp only at hSE hP
      simp only [↓reduceIte] at hP ⊢
      rw [((ha0R j).1 hj).2, ((ha0I j).1 hj).2, ((ha1R j).1 hj).2, ((ha1I j).1 hj).2, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2]
      have h9 : (5 * M j + 3) / Q48R + (4 * M j + 3) / Q48R = (9 * M j + 6) / Q48R := by ring
      have h7 : (3 * M j + 2) / Q48R + (4 * M j + 3) / Q48R = (7 * M j + 5) / Q48R := by ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show (((getSlot 264 j eRe : ℝ) - eBias0) / Q48R - ((getSlot 264 j oIm : ℝ) - oBias0) / Q48R) - (ER - OI) =
            (((getSlot 264 j eRe : ℝ) - eBias0) / Q48R - ER) - (((getSlot 264 j oIm : ℝ) - oBias0) / Q48R - OI) by ring]
        exact (abs_sub _ _).trans (by linarith only [hSE.1, hSE.2.2.2.1, h9])
      · rw [show (((getSlot 264 j eIm : ℝ) - eBias0) / Q48R + ((getSlot 264 j oRe : ℝ) - oBias0) / Q48R) - (EI + OR_) =
            (((getSlot 264 j eIm : ℝ) - eBias0) / Q48R - EI) + (((getSlot 264 j oRe : ℝ) - oBias0) / Q48R - OR_) by ring]
        exact (abs_add_le _ _).trans (by linarith only [hSE.2.1, hSE.2.2.1, h9])
      · rw [show (((getSlot 264 j deIm : ℝ) - dEBias) / Q48R + ((getSlot 264 j doRe : ℝ) - dOBias) / Q48R) - (dEI + dOR) =
            (((getSlot 264 j deIm : ℝ) - dEBias) / Q48R - dEI) + (((getSlot 264 j doRe : ℝ) - dOBias) / Q48R - dOR) by ring]
        exact (abs_add_le _ _).trans (by linarith only [hSE.2.2.2.2.2.1, hSE.2.2.2.2.2.2.1, h7])
      · rw [show (((getSlot 264 j doIm : ℝ) - dOBias) / Q48R - ((getSlot 264 j deRe : ℝ) - dEBias) / Q48R) - (dOI - dER) =
            (((getSlot 264 j doIm : ℝ) - dOBias) / Q48R - dOI) - (((getSlot 264 j deRe : ℝ) - dEBias) / Q48R - dER) by ring]
        exact (abs_sub _ _).trans (by linarith only [hSE.2.2.2.2.2.2.2, hSE.2.2.2.2.1, h7])
  -- Apply `foldLinear256_slot_eq` to both `rawRe` and `rawIm`!
  have hdz16 : ∀ j : Nat, j < 256 → |((j : ℝ) - 128) * ((dz48 : ℝ) / Q48R)| ≤ 1 / 16 := by
    intro j hj
    rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)]
    have hjB : |(j : ℝ) - 128| ≤ 128 := by
      have h1 : (j : ℝ) ≤ 255 := by exact_mod_cast (show j ≤ 255 by omega)
      rw [abs_le]; constructor <;> linarith
    have hdzB : (dz48 : ℝ) / Q48R ≤ 1 / (128 * 16) := by
      rw [div_le_div_iff₀ Q48R_pos (by norm_num : (0 : ℝ) < 128 * 16), one_mul]
      have h1 : 128 * 16 * dz48 ≤ Q48 := by unfold Q48; omega
      unfold Q48R; exact_mod_cast (show dz48 * (128 * 16) ≤ Q48 by omega)
    calc |(j : ℝ) - 128| * ((dz48 : ℝ) / Q48R) ≤ 128 * (1 / (128 * 16)) :=
          mul_le_mul hjB hdzB (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) (by norm_num)
      _ = 1 / 16 := by ring
  have hLinStep : ∀ j < 256,
      let z0 : ℝ := if dNeg then -zm else zm
      let P0 : ℂ := ∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c j r
      let P1 : ℂ := ∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c j (r + 1)
      let Δ := ((j : ℝ) - 128) * ((dz48 : ℝ) / Q48R)
      let a0R := ((getSlot 264 j f0Re : ℝ) - (BIAS_F0 : ℝ)) / Q48R
      let a1R := ((getSlot 264 j f1Re : ℝ) - (BIAS_F0 : ℝ)) / Q48R
      let a0I := ((getSlot 264 j f0Im : ℝ) - (BIAS_F0 : ℝ)) / Q48R
      let a1I := ((getSlot 264 j f1Im : ℝ) - (BIAS_F0 : ℝ)) / Q48R
      |(a0R + Δ * a1R) - (P0 + (Δ : ℂ) * P1).re| ≤ (10 * M j + 14) / Q48R ∧
      |(a0I + Δ * a1I) - (P0 + (Δ : ℂ) * P1).im| ≤ (10 * M j + 14) / Q48R ∧
      |a0R + Δ * a1R| ≤ 950 ∧ |a0I + Δ * a1I| ≤ 950 := by
    intro j hj z0 P0 P1 Δ a0R a1R a0I a1I
    have hE := hf0f1.2.2.2.2 j hj
    change |a0R - P0.re| ≤ (9 * M j + 6) / Q48R ∧ |a0I - P0.im| ≤ (9 * M j + 6) / Q48R ∧
      |a1R - P1.re| ≤ (7 * M j + 5) / Q48R ∧ |a1I - P1.im| ≤ (7 * M j + 5) / Q48R at hE
    have hMnn := (hM0 j hj).1; have hM3k := (hM0 j hj).2
    have hΔ := hdz16 j hj
    have hR : |(a0R + Δ * a1R) - (P0 + (Δ : ℂ) * P1).re| ≤ (10 * M j + 14) / Q48R := by
      have hsp : (a0R + Δ * a1R) - (P0 + (Δ : ℂ) * P1).re = (a0R - P0.re) + Δ * (a1R - P1.re) := by
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
      rw [hsp]
      have h2 : |Δ * (a1R - P1.re)| ≤ (1 / 16) * ((7 * M j + 5) / Q48R) := by
        rw [abs_mul]; exact mul_le_mul hΔ hE.2.2.1 (abs_nonneg _) (by norm_num)
      have h3 : (9 * M j + 6) / Q48R + (1 / 16) * ((7 * M j + 5) / Q48R) ≤ (10 * M j + 14) / Q48R := by
        rw [mul_div_assoc', ← add_div]; exact div_le_div_of_nonneg_right (by linarith) Q48R_pos.le
      exact (abs_add_le _ _).trans (by linarith only [hE.1, h2, h3])
    have hI : |(a0I + Δ * a1I) - (P0 + (Δ : ℂ) * P1).im| ≤ (10 * M j + 14) / Q48R := by
      have hsp : (a0I + Δ * a1I) - (P0 + (Δ : ℂ) * P1).im = (a0I - P0.im) + Δ * (a1I - P1.im) := by
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
      rw [hsp]
      have h2 : |Δ * (a1I - P1.im)| ≤ (1 / 16) * ((7 * M j + 5) / Q48R) := by
        rw [abs_mul]; exact mul_le_mul hΔ hE.2.2.2 (abs_nonneg _) (by norm_num)
      have h3 : (9 * M j + 6) / Q48R + (1 / 16) * ((7 * M j + 5) / Q48R) ≤ (10 * M j + 14) / Q48R := by
        rw [mul_div_assoc', ← add_div]; exact div_le_div_of_nonneg_right (by linarith) Q48R_pos.le
      exact (abs_add_le _ _).trans (by linarith only [hE.2.1, h2, h3])
    have hq10 : (10 * M j + 14) / Q48R ≤ 10 := by
      have h1 : 10 * M j + 14 ≤ 30014 := by linarith
      exact (div_le_div_of_nonneg_right h1 Q48R_pos.le).trans (div_Q48R_le_of_le (by norm_num) (by norm_num))
    have hN := hLinNorm j hj
    have hNre : |(P0 + (Δ : ℂ) * P1).re| ≤ 940 := (Complex.abs_re_le_norm _).trans hN
    have hNim : |(P0 + (Δ : ℂ) * P1).im| ≤ 940 := (Complex.abs_im_le_norm _).trans hN
    exact ⟨hR, hI,
      by linarith [abs_sub_abs_le_abs_sub (a0R + Δ * a1R) (P0 + (Δ : ℂ) * P1).re],
      by linarith [abs_sub_abs_le_abs_sub (a0I + Δ * a1I) (P0 + (Δ : ℂ) * P1).im]⟩
  set rawReV := foldLinear256 f0Re f1Re dz48 biasCorrVec
  set rawImV := foldLinear256 f0Im f1Im dz48 biasCorrVec
  have hFoldRe : ∀ t, (t < 256 → getSlot 264 t rawReV < 2 ^ 64 ∧
      |(((getSlot 264 t rawReV : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R -
        (((getSlot 264 t f0Re : ℝ) - (BIAS_F0 : ℝ)) / Q48R +
          ((t : ℝ) - 128) * ((dz48 : ℝ) / Q48R) * (((getSlot 264 t f1Re : ℝ) - (BIAS_F0 : ℝ)) / Q48R))| ≤ 1 / Q48R) ∧
      (256 ≤ t → getSlot 264 t rawReV = 0) := by
    have h0 := foldLinear256_slot_eq hdz hf0f1.1 hf0f1.2.2.1 (fun j hj => (hLinStep j hj).2.2.1)
    dsimp only at h0
    rw [← hBias] at h0
    exact h0
  have hFoldIm : ∀ t, (t < 256 → getSlot 264 t rawImV < 2 ^ 64 ∧
      |(((getSlot 264 t rawImV : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R -
        (((getSlot 264 t f0Im : ℝ) - (BIAS_F0 : ℝ)) / Q48R +
          ((t : ℝ) - 128) * ((dz48 : ℝ) / Q48R) * (((getSlot 264 t f1Im : ℝ) - (BIAS_F0 : ℝ)) / Q48R))| ≤ 1 / Q48R) ∧
      (256 ≤ t → getSlot 264 t rawImV = 0) := by
    have h0 := foldLinear256_slot_eq hdz hf0f1.2.1 hf0f1.2.2.2.1 (fun j hj => (hLinStep j hj).2.2.2)
    dsimp only at h0
    rw [← hBias] at h0
    exact h0
  have hPackEq : rawPack = Nat.add rawReV (Nat.shiftLeft rawImV 64) := by
    rw [hRaw]; unfold buildRawPack256; rfl
  have hPackSlot : ∀ j < 256, getSlot 264 j rawPack = getSlot 264 j rawReV + getSlot 264 j rawImV * 2 ^ 64 := by
    intro j hj
    have hsh : ∀ t, getSlot 264 t (Nat.shiftLeft rawImV 64) = getSlot 264 t rawImV * 2 ^ 64 :=
      getSlot_shiftLeft fun t => by
        by_cases ht : t < 256
        · have := (hFoldIm t).1 ht |>.1; omega
        · rw [(hFoldIm t).2 (Nat.le_of_not_lt ht)]; simp
    rw [hPackEq, getSlot_add (fun t => by
      rw [hsh]; by_cases ht : t < 256
      · have := (hFoldRe t).1 ht |>.1; have := (hFoldIm t).1 ht |>.1; omega
      · rw [(hFoldRe t).2 (Nat.le_of_not_lt ht), (hFoldIm t).2 (Nat.le_of_not_lt ht)]; simp), hsh]
  intro j hj raw rawRe rawIm rawC z0 P0 P1
  have hReLt : getSlot 264 j rawReV < 2 ^ 64 := ((hFoldRe j).1 hj).1
  have hImLt : getSlot 264 j rawImV < 2 ^ 64 := ((hFoldIm j).1 hj).1
  have hrawEq : raw = getSlot 264 j rawReV + getSlot 264 j rawImV * 2 ^ 64 := by
    have h1 : getSlot 264 j rawPack < 2 ^ 128 := by rw [hPackSlot j hj]; omega
    have h2 : raw = getSlot 264 j rawPack % 2 ^ 128 := by
      dsimp only [raw]; rw [show MASK128 = 2 ^ 128 - 1 by decide, nat_land_mask]
      have hslot := getSlot_264_eq_land_shiftRight j rawPack
      rw [show KRON_MASK264 = 2 ^ 264 - 1 by unfold KRON_MASK264; norm_num, nat_land_mask] at hslot
      rw [hslot, show (2 ^ 264 : Nat) = 2 ^ 128 * 2 ^ 136 by decide, Nat.mod_mul_right_mod]
    rw [h2, Nat.mod_eq_of_lt h1, hPackSlot j hj]
  have hrawReEq : rawRe = getSlot 264 j rawReV := by
    dsimp only [rawRe]; rw [hrawEq, show MASK64 = 2 ^ 64 - 1 by decide, nat_land_mask,
      mul_comm (getSlot 264 j rawImV), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hReLt]
  have hrawImEq : rawIm = getSlot 264 j rawImV := by
    dsimp only [rawIm]; rw [hrawEq, nat_shiftRight_div, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 64),
      Nat.div_eq_of_lt hReLt, Nat.zero_add]
  have hreErr : |(rawC - (P0 + ((((j : ℝ) - 128) * ((dz48 : ℝ) / Q48R) : ℝ) : ℂ) * P1)).re| ≤ (10 * M j + 15) / Q48R := by
    rw [Complex.sub_re]; dsimp only [rawC]; rw [hrawReEq]
    have h1 := ((hFoldRe j).1 hj).2
    have h2 := (hLinStep j hj).1
    have htri := abs_sub_le ((((getSlot 264 j rawReV : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R)
      (((getSlot 264 j f0Re : ℝ) - (BIAS_F0 : ℝ)) / Q48R + ((j : ℝ) - 128) * ((dz48 : ℝ) / Q48R) * (((getSlot 264 j f1Re : ℝ) - (BIAS_F0 : ℝ)) / Q48R))
      (P0 + ((((j : ℝ) - 128) * ((dz48 : ℝ) / Q48R) : ℝ) : ℂ) * P1).re
    have hsum : (1 : ℝ) / Q48R + (10 * M j + 14) / Q48R = (10 * M j + 15) / Q48R := by ring
    linarith only [htri, h1, h2, hsum]
  have himErr : |(rawC - (P0 + ((((j : ℝ) - 128) * ((dz48 : ℝ) / Q48R) : ℝ) : ℂ) * P1)).im| ≤ (10 * M j + 15) / Q48R := by
    rw [Complex.sub_im]; dsimp only [rawC]; rw [hrawImEq]
    have h1 := ((hFoldIm j).1 hj).2
    have h2 := (hLinStep j hj).2.1
    have htri := abs_sub_le ((((getSlot 264 j rawImV : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R)
      (((getSlot 264 j f0Im : ℝ) - (BIAS_F0 : ℝ)) / Q48R + ((j : ℝ) - 128) * ((dz48 : ℝ) / Q48R) * (((getSlot 264 j f1Im : ℝ) - (BIAS_F0 : ℝ)) / Q48R))
      (P0 + ((((j : ℝ) - 128) * ((dz48 : ℝ) / Q48R) : ℝ) : ℂ) * P1).im
    have hsum : (1 : ℝ) / Q48R + (10 * M j + 14) / Q48R = (10 * M j + 15) / Q48R := by ring
    linarith only [htri, h1, h2, hsum]
  have hMnn := (hM0 j hj).1
  refine (complex_norm_le_sqrt2_of_coords (ε := (10 * M j + 15) / Q48R) (div_nonneg (by linarith only [hMnn]) Q48R_pos.le) hreErr himErr).trans_eq ?_
  ring

/-- Purely algebraic quadratic Taylor remainder for a degree-6 polynomial `P(z) = ∑_{r<7} (-i z)^r / r! * c r`:
    for `|z0|, |zm| ≤ 5/8` and `‖c r‖ ≤ M`, `‖P(zm) - (P(z0) + (zm - z0) P'(z0))‖ ≤ 0.94 * (zm - z0)^2 * M`. -/
private theorem taylor_deg6_quad_rem {c : Nat → ℂ} {M z0 zm : ℝ}
    (hM : 0 ≤ M) (hc : ∀ r < 7, ‖c r‖ ≤ M) (hz0 : |z0| ≤ 5 / 8) (hzm : |zm| ≤ 5 / 8) :
    let P : ℝ → ℂ := fun z => ∑ r ∈ range 7, ((-Complex.I * (z : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c r
    let P' : ℝ → ℂ := fun z => ∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c (r + 1)
    ‖P zm - (P z0 + ((zm - z0 : ℝ) : ℂ) * P' z0)‖ ≤ 0.94 * (zm - z0) ^ 2 * M := by
  intro P P'
  have hsp : P zm - (P z0 + ((zm - z0 : ℝ) : ℂ) * P' z0) =
      (((zm - z0 : ℝ) : ℂ) ^ 2) * (
        ((-Complex.I) ^ 2 / 2) * c 2 +
        ((-Complex.I) ^ 3 / 6 * ((zm + 2 * z0 : ℝ) : ℂ)) * c 3 +
        ((-Complex.I) ^ 4 / 24 * ((zm ^ 2 + 2 * z0 * zm + 3 * z0 ^ 2 : ℝ) : ℂ)) * c 4 +
        ((-Complex.I) ^ 5 / 120 * ((zm ^ 3 + 2 * z0 * zm ^ 2 + 3 * z0 ^ 2 * zm + 4 * z0 ^ 3 : ℝ) : ℂ)) * c 5 +
        ((-Complex.I) ^ 6 / 720 * ((zm ^ 4 + 2 * z0 * zm ^ 3 + 3 * z0 ^ 2 * zm ^ 2 + 4 * z0 ^ 3 * zm + 5 * z0 ^ 4 : ℝ) : ℂ)) * c 6) := by
    dsimp only [P, P']
    simp [Finset.sum_range_succ, Nat.factorial, mul_pow]
    ring_nf; simp [Complex.I_sq]; ring
  rw [hsp, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hI : ∀ k : Nat, ‖(-Complex.I) ^ k‖ = 1 := fun k => by simp [norm_pow]
  have h2 : ‖((-Complex.I) ^ 2 / 2) * c 2‖ ≤ (1 / 2) * M := by
    rw [norm_mul, norm_div, hI, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (hc 2 (by decide)) (by norm_num)
  have h3 : ‖((-Complex.I) ^ 3 / 6 * ((zm + 2 * z0 : ℝ) : ℂ)) * c 3‖ ≤ (3 / 6 * (5 / 8)) * M := by
    rw [norm_mul, norm_mul, norm_div, hI, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    have habs : |zm + 2 * z0| ≤ 3 * (5 / 8) := by
      have := abs_add_le zm (2 * z0); rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this; linarith
    calc 1 / 6 * |zm + 2 * z0| * ‖c 3‖ ≤ 1 / 6 * (3 * (5 / 8)) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left habs (by norm_num)) (hc 3 (by decide)) (norm_nonneg _) (by positivity)
      _ = (3 / 6 * (5 / 8)) * M := by ring
  have h4 : ‖((-Complex.I) ^ 4 / 24 * ((zm ^ 2 + 2 * z0 * zm + 3 * z0 ^ 2 : ℝ) : ℂ)) * c 4‖ ≤ (6 / 24 * (5 / 8) ^ 2) * M := by
    rw [norm_mul, norm_mul, norm_div, hI, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    have hm2 : zm ^ 2 ≤ (5 / 8) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hzm 2
    have h02 : z0 ^ 2 ≤ (5 / 8) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz0 2
    have hm0 : |z0 * zm| ≤ (5 / 8) ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hz0 hzm (abs_nonneg _) (by norm_num)
    have habs : |zm ^ 2 + 2 * z0 * zm + 3 * z0 ^ 2| ≤ 6 * (5 / 8) ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [(abs_le.mp hm0).1, (abs_le.mp hm0).2, sq_nonneg zm, sq_nonneg z0]
    calc 1 / 24 * |zm ^ 2 + 2 * z0 * zm + 3 * z0 ^ 2| * ‖c 4‖ ≤ 1 / 24 * (6 * (5 / 8) ^ 2) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left habs (by norm_num)) (hc 4 (by decide)) (norm_nonneg _) (by positivity)
      _ = (6 / 24 * (5 / 8) ^ 2) * M := by ring
  have h5 : ‖((-Complex.I) ^ 5 / 120 * ((zm ^ 3 + 2 * z0 * zm ^ 2 + 3 * z0 ^ 2 * zm + 4 * z0 ^ 3 : ℝ) : ℂ)) * c 5‖ ≤ (10 / 120 * (5 / 8) ^ 3) * M := by
    rw [norm_mul, norm_mul, norm_div, hI, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    have hpow : ∀ a b : Nat, a + b = 3 → |z0 ^ a * zm ^ b| ≤ (5 / 8) ^ 3 := fun a b hab => by
      rw [abs_mul, abs_pow, abs_pow]
      calc |z0| ^ a * |zm| ^ b ≤ (5 / 8) ^ a * (5 / 8) ^ b :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hz0 a) (pow_le_pow_left₀ (abs_nonneg _) hzm b) (by positivity) (by positivity)
        _ = (5 / 8) ^ 3 := by rw [← pow_add, hab]
    have habs : |zm ^ 3 + 2 * z0 * zm ^ 2 + 3 * z0 ^ 2 * zm + 4 * z0 ^ 3| ≤ 10 * (5 / 8) ^ 3 := by
      have t0 := hpow 0 3 rfl; have t1 := hpow 1 2 rfl; have t2 := hpow 2 1 rfl; have t3 := hpow 3 0 rfl
      simp only [pow_zero, one_mul, mul_one, pow_one] at t0 t1 t2 t3
      rw [abs_le]; constructor <;>
        linarith [(abs_le.mp t0).1, (abs_le.mp t0).2, (abs_le.mp t1).1, (abs_le.mp t1).2,
          (abs_le.mp t2).1, (abs_le.mp t2).2, (abs_le.mp t3).1, (abs_le.mp t3).2]
    calc 1 / 120 * |zm ^ 3 + 2 * z0 * zm ^ 2 + 3 * z0 ^ 2 * zm + 4 * z0 ^ 3| * ‖c 5‖ ≤ 1 / 120 * (10 * (5 / 8) ^ 3) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left habs (by norm_num)) (hc 5 (by decide)) (norm_nonneg _) (by positivity)
      _ = (10 / 120 * (5 / 8) ^ 3) * M := by ring
  have h6 : ‖((-Complex.I) ^ 6 / 720 * ((zm ^ 4 + 2 * z0 * zm ^ 3 + 3 * z0 ^ 2 * zm ^ 2 + 4 * z0 ^ 3 * zm + 5 * z0 ^ 4 : ℝ) : ℂ)) * c 6‖ ≤ (15 / 720 * (5 / 8) ^ 4) * M := by
    rw [norm_mul, norm_mul, norm_div, hI, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    have hpow : ∀ a b : Nat, a + b = 4 → |z0 ^ a * zm ^ b| ≤ (5 / 8) ^ 4 := fun a b hab => by
      rw [abs_mul, abs_pow, abs_pow]
      calc |z0| ^ a * |zm| ^ b ≤ (5 / 8) ^ a * (5 / 8) ^ b :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hz0 a) (pow_le_pow_left₀ (abs_nonneg _) hzm b) (by positivity) (by positivity)
        _ = (5 / 8) ^ 4 := by rw [← pow_add, hab]
    have habs : |zm ^ 4 + 2 * z0 * zm ^ 3 + 3 * z0 ^ 2 * zm ^ 2 + 4 * z0 ^ 3 * zm + 5 * z0 ^ 4| ≤ 15 * (5 / 8) ^ 4 := by
      have t0 := hpow 0 4 rfl; have t1 := hpow 1 3 rfl; have t2 := hpow 2 2 rfl; have t3 := hpow 3 1 rfl; have t4 := hpow 4 0 rfl
      simp only [pow_zero, one_mul, mul_one, pow_one] at t0 t1 t2 t3 t4
      rw [abs_le]; constructor <;>
        linarith [(abs_le.mp t0).1, (abs_le.mp t0).2, (abs_le.mp t1).1, (abs_le.mp t1).2,
          (abs_le.mp t2).1, (abs_le.mp t2).2, (abs_le.mp t3).1, (abs_le.mp t3).2, (abs_le.mp t4).1, (abs_le.mp t4).2]
    calc 1 / 720 * |zm ^ 4 + 2 * z0 * zm ^ 3 + 3 * z0 ^ 2 * zm ^ 2 + 4 * z0 ^ 3 * zm + 5 * z0 ^ 4| * ‖c 6‖ ≤ 1 / 720 * (15 * (5 / 8) ^ 4) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left habs (by norm_num)) (hc 6 (by decide)) (norm_nonneg _) (by positivity)
      _ = (15 / 720 * (5 / 8) ^ 4) * M := by ring
  have hsum : ‖((-Complex.I) ^ 2 / 2) * c 2 +
      ((-Complex.I) ^ 3 / 6 * ((zm + 2 * z0 : ℝ) : ℂ)) * c 3 +
      ((-Complex.I) ^ 4 / 24 * ((zm ^ 2 + 2 * z0 * zm + 3 * z0 ^ 2 : ℝ) : ℂ)) * c 4 +
      ((-Complex.I) ^ 5 / 120 * ((zm ^ 3 + 2 * z0 * zm ^ 2 + 3 * z0 ^ 2 * zm + 4 * z0 ^ 3 : ℝ) : ℂ)) * c 5 +
      ((-Complex.I) ^ 6 / 720 * ((zm ^ 4 + 2 * z0 * zm ^ 3 + 3 * z0 ^ 2 * zm ^ 2 + 4 * z0 ^ 3 * zm + 5 * z0 ^ 4 : ℝ) : ℂ)) * c 6‖ ≤
      0.94 * M := by
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)).trans ?_
    linarith only [h2, h3, h4, h5, h6, hM]
  calc (zm - z0) ^ 2 * _ ≤ (zm - z0) ^ 2 * (0.94 * M) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = 0.94 * (zm - z0) ^ 2 * M := by ring

/-- Uniform bound on `P0 + Δ * P1` across ALL `256` slots (both valid and boundary padding slots!)
    of a `256`-slot MegaLeaf `[lo, lo + 256)` with `K - 1 ≤ lo < K + M - 1`. -/
private theorem leaf_poly_norm_bound {K M ν : Nat} {tcR halfDuR betaR z0 Δ : ℝ}
    {bins : Nat → Finset Nat} {aRe aIm : Nat → Nat → Nat} {cReExt cImExt : Nat → Nat}
    {c : Nat → ℂ} {s : Nat}
    (hKLe : K ≤ 65536) (hνLe : ν ≤ 80000) (_htc0 : 0 ≤ tcR) (htcLe : tcR ≤ 40000000001)
    (hduPos : 0 < halfDuR) (hz0 : |z0| ≤ 5 / 8) (hΔ : |Δ| ≤ 1 / 16)
    (_hsLo : K - 1 ≤ s) (hsHi : s < K + M - 1 + 256)
    (hPad : 256 * (2 * halfDuR) ≤ 5 ∨ ν ≤ 5625)
    (hBinsPart :
      (∀ k < K, ∀ n ∈ bins k, 1 ≤ n ∧ n ≤ ν) ∧
      (∀ k1 < K, ∀ k2 < K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
      (∀ n, 1 ≤ n → n ≤ ν → ∃ k < K, n ∈ bins k))
    (hBinsScaled : ∀ k < K, ∀ n ∈ bins k,
      |(Real.log n - (halfDuR + (k : ℝ) * (2 * halfDuR))) / halfDuR| ≤ 1.002)
    (hBinsLog256 : ∀ k < K, k < 256 → 256 * (2 * halfDuR) ≤ 5 → ∀ n ∈ bins k, Real.log n ≤ 5.5)
    (hL1Le : ∀ r < 7, ∑ k ∈ range K, ‖aRealOf (aRe r k) (aIm r k)‖ ≤ 1000)
    (haErr : ∀ r < 7, ∀ k < K,
      ‖aRealOf (aRe r k) (aIm r k) -
        expI (-betaR * (k : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ ≤
        ‖aRealOf (aRe r k) (aIm r k)‖ * (2.64 / Q30R) + 1.43 / Q30R + binSieveErr tcR (bins k))
    (hcNorm : ∀ j, (j < K + M - 1 → ‖cRealOf (cReExt j) (cImExt j)‖ ≤ 1.01) ∧
      (K + M - 1 ≤ j → ‖cRealOf (cReExt j) (cImExt j)‖ ≤ 2.83))
    (hDecErr : ∀ r < 7,
      ‖c r - ∑ k ∈ range K, aRealOf (aRe r k) (aIm r k) * cRealOf (cReExt (s - k)) (cImExt (s - k))‖ ≤ 1.42 / Q48R) :
    (∀ r < 7, ‖c r‖ ≤ 2900) ∧
    ‖(∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c r) +
      ((Δ : ℂ) * ∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c (r + 1))‖ ≤ 820 := by
  have hsumIcc : ∀ (f : Nat → ℝ), ∑ k ∈ range K, ∑ n ∈ bins k, f n = ∑ n ∈ Finset.Icc 1 ν, f n := by
    intro f
    have hdisj : Set.PairwiseDisjoint (↑(range K) : Set Nat) bins := fun k1 hk1 k2 hk2 hne =>
      hBinsPart.2.1 k1 (Finset.mem_range.mp hk1) k2 (Finset.mem_range.mp hk2) hne
    rw [← Finset.sum_biUnion hdisj]; congr 1; ext n
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨k, hk, hnk⟩ => hBinsPart.1 k hk n hnk, fun ⟨h1, h2⟩ => hBinsPart.2.2 n h1 h2⟩
  have hcAll283 : ∀ j, ‖cRealOf (cReExt j) (cImExt j)‖ ≤ 2.83 := fun j => by
    by_cases h : j < K + M - 1; exact (hcNorm j).1 h |>.trans (by norm_num); exact (hcNorm j).2 (Nat.le_of_not_lt h)
  have hcB2900 : ∀ r < 7, ‖c r‖ ≤ 2900 := fun r hr => by
    have h1 : ‖∑ k ∈ range K, aRealOf (aRe r k) (aIm r k) * cRealOf (cReExt (s - k)) (cImExt (s - k))‖ ≤ 2830 := by
      calc _ ≤ ∑ k ∈ range K, ‖aRealOf (aRe r k) (aIm r k)‖ * ‖cRealOf (cReExt (s - k)) (cImExt (s - k))‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_mul _ _).le)
        _ ≤ ∑ k ∈ range K, ‖aRealOf (aRe r k) (aIm r k)‖ * 2.83 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcAll283 _) (norm_nonneg _)
        _ = (∑ k ∈ range K, ‖aRealOf (aRe r k) (aIm r k)‖) * 2.83 := (Finset.sum_mul _ _ _).symm
        _ ≤ 1000 * 2.83 := mul_le_mul_of_nonneg_right (hL1Le r hr) (by norm_num)
        _ = 2830 := by norm_num
    have hq : (1.42 : ℝ) / Q48R ≤ 1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    linarith [norm_sub_norm_le (c r) (∑ k ∈ range K, aRealOf (aRe r k) (aIm r k) * cRealOf (cReExt (s - k)) (cImExt (s - k))), hDecErr r hr]
  refine ⟨hcB2900, ?_⟩
  -- Bound `∑ k ∈ range K, binSieveErr tcR (bins k) ≤ 1`:
  have hsieve1 : ∑ k ∈ range K, binSieveErr tcR (bins k) ≤ 1 := by
    have h1 : ∑ k ∈ range K, binSieveErr tcR (bins k) = ∑ n ∈ Finset.Icc 1 ν, (920 / Q48R + 130 * (tcR + 1) * Real.sqrt n / Q96R) := by
      unfold binSieveErr; exact hsumIcc _
    rw [h1]
    have hterm : ∀ n ∈ Finset.Icc 1 ν, 920 / Q48R + 130 * (tcR + 1) * Real.sqrt n / Q96R ≤ 1 / 100000 := by
      intro n hn
      have hn80k : (n : ℝ) ≤ 80000 := by exact_mod_cast (Finset.mem_Icc.mp hn).2.trans hνLe
      have hsq : Real.sqrt n ≤ 285 := (Real.sqrt_le_sqrt (by linarith : (n : ℝ) ≤ 285 ^ 2)).trans (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 285)])
      have hA : (920 : ℝ) / Q48R ≤ 1 / 200000 := by unfold Q48R Q48; norm_num
      have hB : 130 * (tcR + 1) * Real.sqrt n / Q96R ≤ 1 / 200000 := by
        calc _ ≤ 130 * (40000000001 + 1) * 285 / Q96R := by
              refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
              exact mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by positivity)
          _ ≤ 1 / 200000 := by unfold Q96R; norm_num
      linarith
    calc _ ≤ ∑ _n ∈ Finset.Icc 1 ν, (1 / 100000 : ℝ) := Finset.sum_le_sum hterm
      _ = (ν : ℝ) * (1 / 100000) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ 80000 * (1 / 100000) := by
          have hνR : (ν : ℝ) ≤ 80000 := by exact_mod_cast hνLe
          linarith only [hνR]
      _ ≤ 1 := by norm_num
  -- Bound `‖c r - tgt r‖ ≤ 3` where `tgt r = ∑ k < K, (expI(-β k²) * binTarget) * cRealOf(s - k)`:
  let tgt : Nat → ℂ := fun r =>
    ∑ k ∈ range K, (expI (-betaR * (k : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r) *
      cRealOf (cReExt (s - k)) (cImExt (s - k))
  have hcTgtErr : ∀ r < 7, ‖c r - tgt r‖ ≤ 4 := fun r hr => by
    have hdiff : ‖(∑ k ∈ range K, aRealOf (aRe r k) (aIm r k) * cRealOf (cReExt (s - k)) (cImExt (s - k))) - tgt r‖ ≤ 3 := by
      dsimp only [tgt]; rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have ht : ∀ k ∈ range K,
          ‖aRealOf (aRe r k) (aIm r k) * cRealOf (cReExt (s - k)) (cImExt (s - k)) -
            (expI (-betaR * (k : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r) *
              cRealOf (cReExt (s - k)) (cImExt (s - k))‖ ≤
          2.83 * (‖aRealOf (aRe r k) (aIm r k)‖ * (2.64 / Q30R) + 1.43 / Q30R + binSieveErr tcR (bins k)) := by
        intro k hk; rw [← sub_mul, norm_mul, mul_comm]
        exact mul_le_mul (hcAll283 _) (haErr r hr k (Finset.mem_range.mp hk)) (norm_nonneg _) (by norm_num)
      calc _ ≤ ∑ k ∈ range K, 2.83 * (‖aRealOf (aRe r k) (aIm r k)‖ * (2.64 / Q30R) + 1.43 / Q30R + binSieveErr tcR (bins k)) :=
            Finset.sum_le_sum ht
        _ = 2.83 * ((∑ k ∈ range K, ‖aRealOf (aRe r k) (aIm r k)‖) * (2.64 / Q30R) +
              (K : ℝ) * (1.43 / Q30R) + ∑ k ∈ range K, binSieveErr tcR (bins k)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ 2.83 * (1000 * (2.64 / Q30R) + 65536 * (1.43 / Q30R) + 1) := by
            have hK : (K : ℝ) ≤ 65536 := by exact_mod_cast hKLe
            gcongr; exact hL1Le r hr
        _ ≤ 3 := by unfold Q30R; norm_num
    have hq : (1.42 : ℝ) / Q48R ≤ 1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith [hDecErr r hr, hdiff])
  -- Bound the main sum `P0(tgt)` and `P1(tgt)` via `exp_neg_I_taylor_bound` inside each bin!
  have hInvSqrtSum : ∀ m : Nat, ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / Real.sqrt n ≤ 2 * Real.sqrt m := sum_inv_sqrt_le
  have hMainBound : ∀ (N : Nat) (hN : N = 6 ∨ N = 7) (mulB : ℝ) (hmulB : 0 ≤ mulB),
      (∀ (x : ℝ), |x| ≤ 0.63 → ‖∑ r ∈ range N, (-Complex.I * (x : ℂ)) ^ r / (Nat.factorial r : ℂ)‖ ≤ 1.01) →
      ∀ (wt : Nat → Nat → ℂ), (∀ k < K, ∀ n ∈ bins k, ‖wt k n‖ ≤ mulB) →
      ‖∑ k ∈ range K, cRealOf (cReExt (s - k)) (cImExt (s - k)) * expI (-betaR * (k : ℝ) ^ 2) *
        ∑ n ∈ bins k, dirTerm tcR n * wt k n *
          ∑ r ∈ range N, (-Complex.I * ((z0 * ((Real.log n - (halfDuR + (k : ℝ) * (2 * halfDuR))) / halfDuR) : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ)‖ ≤
        mulB * 705 := by
    intro N _ mulB hmulB htayB wt hwt
    have htermK : ∀ k ∈ range K,
        ‖cRealOf (cReExt (s - k)) (cImExt (s - k)) * expI (-betaR * (k : ℝ) ^ 2) *
          ∑ n ∈ bins k, dirTerm tcR n * wt k n *
            ∑ r ∈ range N, (-Complex.I * ((z0 * ((Real.log n - (halfDuR + (k : ℝ) * (2 * halfDuR))) / halfDuR) : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ)‖ ≤
        ‖cRealOf (cReExt (s - k)) (cImExt (s - k))‖ * (mulB * 1.01) * ∑ n ∈ bins k, (1 : ℝ) / Real.sqrt n := by
      intro k hk
      have hkLt := Finset.mem_range.mp hk
      rw [norm_mul, norm_mul, norm_expI, mul_one]
      rw [show ‖cRealOf (cReExt (s - k)) (cImExt (s - k))‖ * (mulB * 1.01) * ∑ n ∈ bins k, (1 : ℝ) / Real.sqrt n =
          ‖cRealOf (cReExt (s - k)) (cImExt (s - k))‖ * ((∑ n ∈ bins k, (1 : ℝ) / Real.sqrt n) * (mulB * 1.01)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hn1 := (hBinsPart.1 k hkLt n hn).1
      rw [norm_mul, norm_mul, norm_dirTerm tcR hn1]
      have hxB : |z0 * ((Real.log n - (halfDuR + (k : ℝ) * (2 * halfDuR))) / halfDuR)| ≤ 0.63 := by
        rw [abs_mul]; calc _ ≤ (5 / 8) * 1.002 := mul_le_mul hz0 (hBinsScaled k hkLt n hn) (abs_nonneg _) (by norm_num)
          _ ≤ 0.63 := by norm_num
      have h1 := htayB _ hxB
      have h2 := hwt k hkLt n hn
      calc _ ≤ (1 / Real.sqrt n) * mulB * 1.01 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h1 (norm_nonneg _) (by positivity)
        _ = (1 / Real.sqrt n) * (mulB * 1.01) := by ring
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum htermK).trans ?_)
    rcases hPad with hdu5 | hν5625
    · -- Split `‖cRealOf(s - k)‖ ≤ 1.01 + (if k < 256 then 1.82 else 0)`:
      have hsplit : ∀ k ∈ range K,
          ‖cRealOf (cReExt (s - k)) (cImExt (s - k))‖ * (mulB * 1.01) * ∑ n ∈ bins k, (1 : ℝ) / Real.sqrt n ≤
          (1.01 * (mulB * 1.01)) * (∑ n ∈ bins k, (1 : ℝ) / Real.sqrt n) +
          (1.82 * (mulB * 1.01)) * (if k < 256 then ∑ n ∈ bins k, (1 : ℝ) / Real.sqrt n else 0) := by
        intro k hk
        have hkLt : k < K := Finset.mem_range.mp hk
        have hsnn : 0 ≤ ∑ n ∈ bins k, (1 : ℝ) / Real.sqrt n := Finset.sum_nonneg fun _ _ => by positivity
        by_cases hmiss : s - k < K + M - 1
        · have h1 := (hcNorm (s - k)).1 hmiss
          have h2 : 0 ≤ (1.82 * (mulB * 1.01)) * (if k < 256 then ∑ n ∈ bins k, (1 : ℝ) / Real.sqrt n else 0) := by
            split_ifs <;> positivity
          have h3 : ‖cRealOf (cReExt (s - k)) (cImExt (s - k))‖ * (mulB * 1.01) * ∑ n ∈ bins k, (1 : ℝ) / Real.sqrt n ≤
              1.01 * (mulB * 1.01) * ∑ n ∈ bins k, (1 : ℝ) / Real.sqrt n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hsnn
          linarith
        · have hk256 : k < 256 := by omega
          simp only [hk256, ↓reduceIte]
          have h1 := (hcNorm (s - k)).2 (Nat.le_of_not_lt hmiss)
          have h3 : ‖cRealOf (cReExt (s - k)) (cImExt (s - k))‖ * (mulB * 1.01) * ∑ n ∈ bins k, (1 : ℝ) / Real.sqrt n ≤
              2.83 * (mulB * 1.01) * ∑ n ∈ bins k, (1 : ℝ) / Real.sqrt n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hsnn
          linarith
      refine (Finset.sum_le_sum hsplit).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumIcc]
      have hAll : ∑ n ∈ Finset.Icc 1 ν, (1 : ℝ) / Real.sqrt n ≤ 570 := by
        have hνR : (ν : ℝ) ≤ 80000 := by exact_mod_cast hνLe
        have hsq : Real.sqrt ν ≤ 285 := (Real.sqrt_le_sqrt (by linarith only [hνR] : (ν : ℝ) ≤ 285 ^ 2)).trans (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 285)])
        linarith [hInvSqrtSum ν]
      have hSmall : ∑ k ∈ range K, (if k < 256 then ∑ n ∈ bins k, (1 : ℝ) / Real.sqrt n else 0) ≤ 42 := by
        have hsub : ∀ k ∈ range K, (if k < 256 then ∑ n ∈ bins k, (1 : ℝ) / Real.sqrt n else 0) ≤
            ∑ n ∈ bins k, (if n ≤ 404 then (1 : ℝ) / Real.sqrt n else 0) := by
          intro k hk
          split_ifs with hk256
          · refine Finset.sum_le_sum fun n hn => ?_
            have hlog := hBinsLog256 k (Finset.mem_range.mp hk) hk256 hdu5 n hn
            have hn1 := (hBinsPart.1 k (Finset.mem_range.mp hk) n hn).1
            have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
            have hexp : (n : ℝ) ≤ 404 := by
              have h1 : (n : ℝ) ^ 2 = Real.exp (2 * Real.log n) := by
                rw [mul_comm, Real.exp_mul, Real.exp_log hnPos]; norm_num
              have h2 : Real.exp (2 * Real.log n) ≤ Real.exp 11 := Real.exp_le_exp.mpr (by linarith only [hlog])
              have h3 : Real.exp 11 = (Real.exp 1) ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
              have h4 : (Real.exp 1) ^ 11 ≤ (2.72 : ℝ) ^ 11 := pow_le_pow_left₀ (Real.exp_nonneg 1) (by linarith [Real.exp_one_lt_d9]) 11
              have h5 : (2.72 : ℝ) ^ 11 ≤ (404 : ℝ) ^ 2 := by norm_num
              have hsqLe : (n : ℝ) ^ 2 ≤ (404 : ℝ) ^ 2 := by linarith only [h1, h2, h3, h4, h5]
              nlinarith only [hsqLe, hnPos]
            have hn404 : n ≤ 404 := by exact_mod_cast hexp
            simp [hn404]
          · exact Finset.sum_nonneg fun n _ => by split_ifs <;> positivity
        calc _ ≤ ∑ k ∈ range K, ∑ n ∈ bins k, (if n ≤ 404 then (1 : ℝ) / Real.sqrt n else 0) := Finset.sum_le_sum hsub
          _ = ∑ n ∈ Finset.Icc 1 ν, (if n ≤ 404 then (1 : ℝ) / Real.sqrt n else 0) := hsumIcc _
          _ ≤ ∑ n ∈ Finset.Icc (1 : Nat) 404, (1 : ℝ) / Real.sqrt (n : ℝ) := by
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
              simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; exact ⟨hn.1.1, hn.2⟩
          _ ≤ 2 * Real.sqrt (404 : Nat) := hInvSqrtSum 404
          _ ≤ 42 := by
              have hsq : Real.sqrt (404 : Nat) ≤ 21 := by
                rw [Nat.cast_ofNat]
                exact (Real.sqrt_le_sqrt (by norm_num : (404 : ℝ) ≤ 21 ^ 2)).trans (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 21)])
              linarith only [hsq]
      nlinarith
    · -- `ν ≤ 5625` ⇒ `2√ν ≤ 150`:
      calc _ ≤ ∑ k ∈ range K, (2.83 * (mulB * 1.01)) * ∑ n ∈ bins k, (1 : ℝ) / Real.sqrt n :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcAll283 _) (by positivity))
              (Finset.sum_nonneg fun _ _ => by positivity)
        _ = (2.83 * (mulB * 1.01)) * ∑ n ∈ Finset.Icc 1 ν, (1 : ℝ) / Real.sqrt n := by rw [← Finset.mul_sum, hsumIcc]
        _ ≤ (2.83 * (mulB * 1.01)) * 150 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hνR : (ν : ℝ) ≤ 5625 := by exact_mod_cast hν5625
            have hsq : Real.sqrt ν ≤ 75 := (Real.sqrt_le_sqrt (by linarith only [hνR] : (ν : ℝ) ≤ 75 ^ 2)).trans (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 75)])
            linarith [hInvSqrtSum ν]
        _ ≤ mulB * 705 := by nlinarith
  -- Apply `hMainBound` to `P0` (`N = 7`, `wt = 1`) and `P1` (`N = 6`, `wt = -I * ξ_n`):
  have hTay7 : ∀ x : ℝ, |x| ≤ 0.63 → ‖∑ r ∈ range 7, (-Complex.I * (x : ℂ)) ^ r / (Nat.factorial r : ℂ)‖ ≤ 1.01 := by
    intro x hx
    have h1 := exp_neg_I_taylor_bound 7 x
    have hnorm : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
      have : Complex.exp (-Complex.I * (x : ℂ)) = expI (-x) := by unfold expI; congr 1; push_cast; ring
      rw [this, norm_expI]
    have hrem : |x| ^ 7 / (Nat.factorial 7 : ℝ) ≤ 0.01 := by
      calc |x| ^ 7 / (Nat.factorial 7 : ℝ) ≤ (0.63 : ℝ) ^ 7 / 5040 := by
            rw [show (Nat.factorial 7 : ℝ) = 5040 by norm_num [Nat.factorial]]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 7) (by norm_num)
        _ ≤ 0.01 := by norm_num
    linarith [norm_sub_norm_le (∑ r ∈ range 7, (-Complex.I * (x : ℂ)) ^ r / (Nat.factorial r : ℂ)) (Complex.exp (-Complex.I * (x : ℂ))),
      norm_sub_rev (Complex.exp (-Complex.I * (x : ℂ))) (∑ r ∈ range 7, (-Complex.I * (x : ℂ)) ^ r / (Nat.factorial r : ℂ))]
  have hTay6 : ∀ x : ℝ, |x| ≤ 0.63 → ‖∑ r ∈ range 6, (-Complex.I * (x : ℂ)) ^ r / (Nat.factorial r : ℂ)‖ ≤ 1.01 := by
    intro x hx
    have h1 := exp_neg_I_taylor_bound 6 x
    have hnorm : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
      have : Complex.exp (-Complex.I * (x : ℂ)) = expI (-x) := by unfold expI; congr 1; push_cast; ring
      rw [this, norm_expI]
    have hrem : |x| ^ 6 / (Nat.factorial 6 : ℝ) ≤ 0.01 := by
      calc |x| ^ 6 / (Nat.factorial 6 : ℝ) ≤ (0.63 : ℝ) ^ 6 / 720 := by
            rw [show (Nat.factorial 6 : ℝ) = 720 by norm_num [Nat.factorial]]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 6) (by norm_num)
        _ ≤ 0.01 := by norm_num
    linarith [norm_sub_norm_le (∑ r ∈ range 6, (-Complex.I * (x : ℂ)) ^ r / (Nat.factorial r : ℂ)) (Complex.exp (-Complex.I * (x : ℂ))),
      norm_sub_rev (Complex.exp (-Complex.I * (x : ℂ))) (∑ r ∈ range 6, (-Complex.I * (x : ℂ)) ^ r / (Nat.factorial r : ℂ))]
  have hP0Tgt : ‖∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * tgt r‖ ≤ 705 := by
    have heq : ∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * tgt r =
        ∑ k ∈ range K, cRealOf (cReExt (s - k)) (cImExt (s - k)) * expI (-betaR * (k : ℝ) ^ 2) *
          ∑ n ∈ bins k, dirTerm tcR n * (1 : ℂ) *
            ∑ r ∈ range 7, (-Complex.I * ((z0 * ((Real.log n - (halfDuR + (k : ℝ) * (2 * halfDuR))) / halfDuR) : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ) := by
      dsimp only [tgt]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold binTarget; simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow, mul_pow, Complex.ofReal_mul, mul_pow]; ring
    rw [heq]; simpa using hMainBound 7 (.inr rfl) 1 zero_le_one hTay7 (fun _ _ => 1) (fun _ _ _ _ => by simp)
  have hP1Tgt : ‖∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * tgt (r + 1)‖ ≤ 710 := by
    have heq : ∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * tgt (r + 1) =
        ∑ k ∈ range K, cRealOf (cReExt (s - k)) (cImExt (s - k)) * expI (-betaR * (k : ℝ) ^ 2) *
          ∑ n ∈ bins k, dirTerm tcR n * (-Complex.I * (((Real.log n - (halfDuR + (k : ℝ) * (2 * halfDuR))) / halfDuR : ℝ) : ℂ)) *
            ∑ r ∈ range 6, (-Complex.I * ((z0 * ((Real.log n - (halfDuR + (k : ℝ) * (2 * halfDuR))) / halfDuR) : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ) := by
      dsimp only [tgt]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold binTarget; simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun r _ => ?_
      rw [pow_succ, mul_pow, mul_pow, Complex.ofReal_mul, mul_pow]; ring
    rw [heq]
    have h := hMainBound 6 (.inl rfl) 1.002 (by norm_num) hTay6
      (fun k n => -Complex.I * (((Real.log n - (halfDuR + (k : ℝ) * (2 * halfDuR))) / halfDuR : ℝ) : ℂ))
      (fun k hk n hn => by rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hBinsScaled k hk n hn)
    linarith
  -- Transfer from `tgt` to `c` (error ≤ `4 * e^{5/8} < 8` for both `P0` and `P1`)!
  have hP0Diff : ‖(∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c r) -
      ∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * tgt r‖ ≤ 8 := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have ht : ∀ r ∈ range 7, ‖((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c r -
        ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * tgt r‖ ≤ ((5 / 8 : ℝ) ^ r / (Nat.factorial r : ℝ)) * 4 := by
      intro r hr; rw [← mul_sub, norm_mul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz0 r) (Nat.cast_nonneg _))
        (hcTgtErr r (Finset.mem_range.mp hr)) (norm_nonneg _) (by positivity)
    calc _ ≤ (∑ r ∈ range 7, (5 / 8 : ℝ) ^ r / (Nat.factorial r : ℝ)) * 4 := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum ht
      _ ≤ 8 := by simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have hP1Diff : ‖(∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c (r + 1)) -
      ∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * tgt (r + 1)‖ ≤ 8 := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have ht : ∀ r ∈ range 6, ‖(-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c (r + 1) -
        (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * tgt (r + 1)‖ ≤ ((5 / 8 : ℝ) ^ r / (Nat.factorial r : ℝ)) * 4 := by
      intro r hr; rw [← mul_sub, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, norm_pow, norm_mul,
        norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz0 r) (Nat.cast_nonneg _))
        (hcTgtErr (r + 1) (by have := Finset.mem_range.mp hr; omega)) (norm_nonneg _) (by positivity)
    calc _ ≤ (∑ r ∈ range 6, (5 / 8 : ℝ) ^ r / (Nat.factorial r : ℝ)) * 4 := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum ht
      _ ≤ 8 := by simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have hP0B : ‖∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c r‖ ≤ 713 := by
    linarith [norm_sub_norm_le (∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c r)
      (∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * tgt r)]
  have hP1B : ‖∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c (r + 1)‖ ≤ 718 := by
    linarith [norm_sub_norm_le (∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c (r + 1))
      (∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * tgt (r + 1))]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : |Δ| * ‖∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c (r + 1)‖ ≤ (1 / 16) * 718 :=
    mul_le_mul hΔ hP1B (norm_nonneg _) (by norm_num)
  linarith

/-! ### 5. `unpackGapWords`, `256`-Slot `IdxTree`, Sample Checkers & End-to-End `v5.3` Soundness -/

/-! #### 5a. `unpackGapWords` Strict Monotonicity & `256`-Slot `IdxTree` Coverage -/

private theorem unpackOneWordAux_spec : ∀ (rem cur w : Nat) (acc : List Nat),
    List.Pairwise (· < ·) acc.reverse → (∀ x ∈ acc, x ≤ cur) →
    let res := unpackOneWordAux rem cur w acc
    cur ≤ res.1 ∧ List.Pairwise (· < ·) res.2.reverse ∧ (∀ x ∈ res.2, x ≤ res.1)
  | 0, cur, _, acc, hp, hle => ⟨le_rfl, hp, hle⟩
  | rem + 1, cur, w, acc, hp, hle => by
    unfold unpackOneWordAux; dsimp only
    by_cases hg : Nat.land w 255 = 0
    · simp only [Nat.beq_eq.mpr hg, ite_true]; exact ⟨le_rfl, hp, hle⟩
    · have hb : Nat.beq (Nat.land w 255) 0 = false := Bool.eq_false_iff.mpr fun h => hg (Nat.eq_of_beq_eq_true h)
      simp only [hb, Bool.false_eq_true, ite_false]
      have hpos : 0 < Nat.land w 255 := Nat.pos_of_ne_zero hg
      have hnext : cur < Nat.add cur (Nat.land w 255) := by rw [nat_add_eq]; omega
      have hp' : List.Pairwise (· < ·) (Nat.add cur (Nat.land w 255) :: acc).reverse := by
        rw [List.reverse_cons, List.pairwise_append]
        refine ⟨hp, by simp, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb
        exact lt_of_le_of_lt (hle a (List.mem_reverse.mp ha)) hnext
      have hle' : ∀ x ∈ Nat.add cur (Nat.land w 255) :: acc, x ≤ Nat.add cur (Nat.land w 255) := by
        intro x hx; cases hx with
        | head => exact le_rfl
        | tail _ ht => exact (hle x ht).trans hnext.le
      have hrec := unpackOneWordAux_spec rem (Nat.add cur (Nat.land w 255)) (Nat.shiftRight w 8)
        (Nat.add cur (Nat.land w 255) :: acc) hp' hle'
      exact ⟨hnext.le.trans hrec.1, hrec.2.1, hrec.2.2⟩

private theorem unpackGapWordsAux_spec : ∀ (ws : List Nat) (cur : Nat) (acc : List Nat),
    List.Pairwise (· < ·) acc.reverse → (∀ x ∈ acc, x ≤ cur) →
    List.Pairwise (· < ·) (unpackGapWordsAux cur ws acc)
  | [], _, _, hp, _ => hp
  | w :: ws, cur, acc, hp, hle => by
    unfold unpackGapWordsAux
    have h1 := unpackOneWordAux_spec 64 cur w acc hp hle
    exact unpackGapWordsAux_spec ws (unpackOneWordAux 64 cur w acc).1 (unpackOneWordAux 64 cur w acc).2 h1.2.1 h1.2.2

/-- `unpackGapWords` unconditionally unpacks a strictly increasing list of sample indices. -/
theorem unpackGapWords_strictlySorted (initIdx : Nat) (gapWords : List Nat) :
    List.Pairwise (· < ·) (unpackGapWords initIdx gapWords) :=
  unpackGapWordsAux_spec gapWords initIdx [initIdx] (by simp) (by simp)

private inductive IdxTree.Covers256 (kM1 : Nat) : Nat → Nat → List Nat → IdxTree → Prop
  | empty (lo w : Nat) : IdxTree.Covers256 kM1 lo w [] .empty
  | leaf (lo w : Nat) (ms : List Nat) (hw : 256 ≤ w)
      (hBounds : ∀ m ∈ ms, lo ≤ m + kM1 ∧ m + kM1 < lo + 256) :
      IdxTree.Covers256 kM1 lo w ms (.leaf lo ms)
  | node (lo wL wR : Nat) (msL msR : List Nat) (l r : IdxTree)
      (hl : IdxTree.Covers256 kM1 lo wL msL l)
      (hr : IdxTree.Covers256 kM1 (lo + wL) wR msR r) :
      IdxTree.Covers256 kM1 lo (wL + wR) (msL ++ msR) (.node (wL * KRON_SLOT) l r)

private theorem IdxTree.Covers256.widen {kM1 lo w w' : Nat} {ms : List Nat} {t : IdxTree}
    (h : IdxTree.Covers256 kM1 lo w ms t) (hle : w ≤ w') : IdxTree.Covers256 kM1 lo w' ms t := by
  induction h generalizing w' with
  | empty lo w => exact .empty lo w'
  | leaf lo w ms hw hB => exact .leaf lo w' ms (hw.trans hle) hB
  | node lo wL wR msL msR l r hl hr _ ihR =>
    have hsplit : w' = wL + (w' - wL) := by omega
    rw [hsplit]
    exact .node lo wL (w' - wL) msL msR l r hl (ihR (by omega))

private theorem IdxTree.Covers256.mem_bounds {kM1 lo w : Nat} {ms : List Nat} {t : IdxTree}
    (h : IdxTree.Covers256 kM1 lo w ms t) :
    ∀ m ∈ ms, lo ≤ m + kM1 ∧ m + kM1 < lo + w := by
  induction h with
  | empty _ _ => intro _ hm; cases hm
  | leaf lo w ms hw hB => intro m hm; have := hB m hm; omega
  | node lo wL wR msL msR l r _ _ ihL ihR =>
    intro m hm; rcases List.mem_append.mp hm with h1 | h2
    · have := ihL m h1; omega
    · have := ihR m h2; omega

private theorem IdxTree.Covers256.eq_nil_of_empty {kM1 lo w : Nat} {ms : List Nat}
    (h : IdxTree.Covers256 kM1 lo w ms .empty) : ms = [] := by
  cases h; rfl

private def mkIdxLeaf256 (lo : Nat) : List Nat → IdxTree
  | [] => .empty
  | xs => .leaf lo xs.reverse

private theorem groupChunks256Aux_covers (kM1 : Nat) :
    ∀ fuel chunkIdx numChunksLeft curRev ms acc,
      (numChunksLeft = 0 → curRev = []) →
      (∀ m ∈ curRev, 256 * chunkIdx ≤ m + kM1 ∧ m + kM1 < 256 * chunkIdx + 256) →
      (∀ m ∈ ms, 256 * chunkIdx ≤ m + kM1 ∧ m + kM1 < 256 * (chunkIdx + numChunksLeft)) →
      List.Pairwise (· < ·) ms →
      numChunksLeft + ms.length < fuel →
      ∃ outChunks : List (List Nat × IdxTree),
        groupChunks256Aux kM1 chunkIdx (256 * chunkIdx) numChunksLeft curRev fuel ms acc =
          acc.reverse ++ outChunks.map Prod.snd ∧
        outChunks.length = numChunksLeft ∧
        (outChunks.map Prod.fst).flatten = curRev.reverse ++ ms ∧
        ∀ idx, (hi : idx < outChunks.length) →
          IdxTree.Covers256 kM1 (256 * (chunkIdx + idx)) 256 (outChunks[idx]).1 (outChunks[idx]).2
  | 0, _, _, _, _, _, _, _, _, _, hfuel => by omega
  | fuel + 1, chunkIdx, numChunksLeft, curRev, ms, acc, hcur0, hcur, hms, hsort, hfuel => by
    unfold groupChunks256Aux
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
        have hleafCov : IdxTree.Covers256 kM1 (256 * chunkIdx) 256 curRev.reverse (mkIdxLeaf256 (256 * chunkIdx) curRev) := by
          cases curRev with
          | nil => exact .empty _ _
          | cons c cs => exact .leaf _ _ _ le_rfl fun m hm => hcur m (List.mem_reverse.mp hm)
        have hrec := groupChunks256Aux_covers kM1 fuel (chunkIdx + 1) (numChunksLeft - 1) [] [] (mkIdxLeaf256 (256 * chunkIdx) curRev :: acc)
          (fun _ => rfl) (by simp) (by simp) .nil (by omega)
        obtain ⟨outR, hEq, hLen, hFlat, hCov⟩ := hrec
        refine ⟨(curRev.reverse, mkIdxLeaf256 (256 * chunkIdx) curRev) :: outR, ?_, by simp [hLen]; omega, by simp [hFlat], ?_⟩
        · simp only [nat_add_eq, nat_sub_eq]
          rw [show 256 * chunkIdx + 256 = 256 * (chunkIdx + 1) by ring]
          cases curRev with
          | nil =>
            simp only [mkIdxLeaf256, List.reverse_nil] at hEq ⊢
            rw [hEq, List.reverse_cons, List.append_assoc]; simp
          | cons c cs =>
            simp only [mkIdxLeaf256] at hEq ⊢
            rw [hEq, List.reverse_cons, List.append_assoc]; simp
        · intro idx hi; cases idx with
          | zero => simpa using hleafCov
          | succ j =>
            have hj : j < outR.length := by simp at hi; omega
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hCov j hj
      | cons m rest =>
        dsimp only
        by_cases hsame : Nat.shiftRight (Nat.add m kM1) 8 = chunkIdx
        · have hb : Nat.beq (Nat.shiftRight (Nat.add m kM1) 8) chunkIdx = true := Nat.beq_eq.mpr hsame
          simp only [hb, ite_true]
          have hmChunk : 256 * chunkIdx ≤ m + kM1 ∧ m + kM1 < 256 * chunkIdx + 256 := by
            have hd : (m + kM1) / 256 = chunkIdx := by rw [nat_shiftRight_div, nat_add_eq] at hsame; exact hsame
            omega
          have hrec := groupChunks256Aux_covers kM1 fuel chunkIdx numChunksLeft (m :: curRev) rest acc
            (fun h => (h0 h).elim)
            (fun x hx => by cases hx with | head => exact hmChunk | tail _ ht => exact hcur x ht)
            (fun x hx => hms x (.tail _ hx))
            (List.pairwise_cons.mp hsort).2
            (by simp at hfuel; omega)
          obtain ⟨outR, hEq, hLen, hFlat, hCov⟩ := hrec
          exact ⟨outR, hEq, hLen, by simpa [List.reverse_cons, List.append_assoc] using hFlat, hCov⟩
        · have hb : Nat.beq (Nat.shiftRight (Nat.add m kM1) 8) chunkIdx = false :=
            Bool.eq_false_iff.mpr fun h => hsame (Nat.eq_of_beq_eq_true h)
          simp only [hb, Bool.false_eq_true, ite_false]
          have hleafCov : IdxTree.Covers256 kM1 (256 * chunkIdx) 256 curRev.reverse (mkIdxLeaf256 (256 * chunkIdx) curRev) := by
            cases curRev with
            | nil => exact .empty _ _
            | cons c cs => exact .leaf _ _ _ le_rfl fun x hx => hcur x (List.mem_reverse.mp hx)
          have hmGe : 256 * (chunkIdx + 1) ≤ m + kM1 := by
            have hge := (hms m (.head _)).1
            have hd : (m + kM1) / 256 ≠ chunkIdx := by rw [nat_shiftRight_div, nat_add_eq] at hsame; exact hsame
            omega
          have hmsNext : ∀ x ∈ m :: rest,
              256 * (chunkIdx + 1) ≤ x + kM1 ∧ x + kM1 < 256 * (chunkIdx + 1 + (numChunksLeft - 1)) := by
            intro x hx; have hxb := hms x hx; refine ⟨?_, by omega⟩
            cases hx with
            | head => exact hmGe
            | tail _ hxt => have hlt := (List.pairwise_cons.mp hsort).1 x hxt; omega
          have hrec := groupChunks256Aux_covers kM1 fuel (chunkIdx + 1) (numChunksLeft - 1) [] (m :: rest) (mkIdxLeaf256 (256 * chunkIdx) curRev :: acc)
            (fun _ => rfl) (by simp) hmsNext hsort (by simp only [List.length_cons] at hfuel ⊢; omega)
          obtain ⟨outR, hEq, hLen, hFlat, hCov⟩ := hrec
          refine ⟨(curRev.reverse, mkIdxLeaf256 (256 * chunkIdx) curRev) :: outR, ?_, by simp [hLen]; omega, by simp [hFlat], ?_⟩
          · simp only [nat_add_eq, nat_sub_eq]
            rw [show 256 * chunkIdx + 256 = 256 * (chunkIdx + 1) by ring]
            cases curRev with
            | nil =>
              simp only [mkIdxLeaf256, List.reverse_nil] at hEq ⊢
              rw [hEq, List.reverse_cons, List.append_assoc]; simp
            | cons c cs =>
              simp only [mkIdxLeaf256] at hEq ⊢
              rw [hEq, List.reverse_cons, List.append_assoc]; simp
          · intro idx hi; cases idx with
            | zero => simpa using hleafCov
            | succ j =>
              have hj : j < outR.length := by simp at hi; omega
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hCov j hj

private theorem mergeIdxStep_covers256 (kM1 w : Nat) :
    ∀ (base : Nat) (xs : List (List Nat × IdxTree)),
      (∀ i, (hi : i < xs.length) → IdxTree.Covers256 kM1 (base + i * w) w (xs[i]).1 (xs[i]).2) →
      ∃ ys : List (List Nat × IdxTree),
        mergeIdxStep (w * KRON_SLOT) (xs.map Prod.snd) = ys.map Prod.snd ∧
        2 * ys.length ≤ xs.length + 1 ∧
        (ys.map Prod.fst).flatten = (xs.map Prod.fst).flatten ∧
        ∀ i, (hi : i < ys.length) → IdxTree.Covers256 kM1 (base + i * (w + w)) (w + w) (ys[i]).1 (ys[i]).2
  | _, [], _ => ⟨[], rfl, by simp, rfl, fun _ hi => by simp at hi⟩
  | base, [(ms, t)], hcov => by
    have h0 := hcov 0 (by simp)
    simp only [Nat.zero_mul, Nat.add_zero] at h0
    refine ⟨[(ms, t)], by simp [mergeIdxStep], by simp, by simp, ?_⟩
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simpa using IdxTree.Covers256.widen h0 (by omega)
  | base, (msA, tA) :: (msB, tB) :: rest, hcov => by
    have hA : IdxTree.Covers256 kM1 base w msA tA := by
      have h := hcov 0 (by simp)
      simp only [Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero] at h; exact h
    have hB : IdxTree.Covers256 kM1 (base + w) w msB tB := by
      have h := hcov 1 (by simp)
      simp only [Nat.one_mul, List.getElem_cons_succ, List.getElem_cons_zero] at h; exact h
    have hRestCov : ∀ i, (hi : i < rest.length) →
        IdxTree.Covers256 kM1 (base + (w + w) + i * w) w (rest[i]).1 (rest[i]).2 := by
      intro i hi
      have h := hcov (i + 2) (by simp; omega)
      simp only [List.getElem_cons_succ] at h
      have heq : base + (w + w) + i * w = base + (i + 2) * w := by ring
      rwa [heq]
    obtain ⟨ysR, hEqR, hLenR, hFlatR, hCovR⟩ := mergeIdxStep_covers256 kM1 w (base + (w + w)) rest hRestCov
    by_cases hBoth : tA = .empty ∧ tB = .empty
    · rcases hBoth with ⟨rfl, rfl⟩
      cases hA; cases hB
      refine ⟨([], .empty) :: ysR, ?_, by simp; omega, by simp [hFlatR], ?_⟩
      · simpa [mergeIdxStep] using hEqR
      · intro i hi; cases i with
        | zero => simpa using IdxTree.Covers256.empty base (w + w)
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
      · intro i hi; cases i with
        | zero => simpa using IdxTree.Covers256.node base w w msA msB tA tB hA hB
        | succ j =>
          have hj : j < ysR.length := by simp at hi; omega
          have h := hCovR j hj
          simp only [List.getElem_cons_succ]
          have heq : base + (j + 1) * (w + w) = base + (w + w) + j * (w + w) := by ring
          rwa [heq]

private theorem buildIdxTreeBottomUp_covers256 (kM1 : Nat) :
    ∀ fuel w (xs : List (List Nat × IdxTree)),
      xs.length ≤ 2 ^ fuel →
      (∀ i, (hi : i < xs.length) → IdxTree.Covers256 kM1 (i * w) w (xs[i]).1 (xs[i]).2) →
      ∃ W, IdxTree.Covers256 kM1 0 W (xs.map Prod.fst).flatten
        (buildIdxTreeBottomUp fuel (w * KRON_SLOT) (xs.map Prod.snd))
  | _, w, [], _, _ => ⟨w, by simpa [buildIdxTreeBottomUp] using IdxTree.Covers256.empty 0 w⟩
  | _, w, [(ms, t)], _, hcov => by
    have h0 := hcov 0 (by simp)
    exact ⟨w, by simpa [buildIdxTreeBottomUp] using h0⟩
  | 0, _, _ :: _ :: _, hlen, _ => by simp at hlen
  | fuel + 1, w, a :: b :: rest, hlen, hcov => by
    have hcov0 : ∀ i, (hi : i < (a :: b :: rest).length) →
        IdxTree.Covers256 kM1 (0 + i * w) w ((a :: b :: rest)[i]).1 ((a :: b :: rest)[i]).2 := by
      intro i hi; simpa using hcov i hi
    obtain ⟨ys, hEq, hLenY, hFlat, hCovY⟩ := mergeIdxStep_covers256 kM1 w 0 (a :: b :: rest) hcov0
    have hylen : ys.length ≤ 2 ^ fuel := by rw [Nat.pow_succ] at hlen; omega
    have hCovY0 : ∀ i, (hi : i < ys.length) →
        IdxTree.Covers256 kM1 (i * (w + w)) (w + w) (ys[i]).1 (ys[i]).2 := by
      intro i hi; simpa using hCovY i hi
    obtain ⟨W, hW⟩ := buildIdxTreeBottomUp_covers256 kM1 fuel (w + w) ys hylen hCovY0
    refine ⟨W, ?_⟩
    rw [← hFlat]
    simp only [buildIdxTreeBottomUp, List.map_cons]
    have hsh : Nat.add (w * KRON_SLOT) (w * KRON_SLOT) = (w + w) * KRON_SLOT := by rw [nat_add_eq]; ring
    rw [hsh]
    have hm : mergeIdxStep (w * KRON_SLOT) (a.2 :: b.2 :: rest.map Prod.snd) = ys.map Prod.snd := hEq
    rw [hm]
    exact hW

private theorem buildSampleIdxTree256_covers {K totalSlots : Nat} {sampleIdxs : List Nat}
    (_hK : 1 ≤ K) (hSlots : totalSlots ≤ 256 * 2 ^ 16)
    (hMem : ∀ m ∈ sampleIdxs, m + (K - 1) < totalSlots)
    (hSort : List.Pairwise (· < ·) sampleIdxs) :
    ∃ W, IdxTree.Covers256 (K - 1) 0 W sampleIdxs (buildSampleIdxTree256 K totalSlots sampleIdxs) := by
  unfold buildSampleIdxTree256; dsimp only
  set numChunks := Nat.div (Nat.add totalSlots 255) 256
  have hNumLe : numChunks ≤ 2 ^ 16 := by change (totalSlots + 255) / 256 ≤ 2 ^ 16; omega
  have hTotLe : totalSlots ≤ 256 * numChunks := by change totalSlots ≤ 256 * ((totalSlots + 255) / 256); omega
  have hBounds : ∀ m ∈ sampleIdxs, 256 * 0 ≤ m + (K - 1) ∧ m + (K - 1) < 256 * (0 + numChunks) :=
    fun m hm => ⟨Nat.zero_le _, lt_of_lt_of_le (hMem m hm) (by simpa using hTotLe)⟩
  obtain ⟨outChunks, hEq, hLen, hFlat, hCov⟩ :=
    groupChunks256Aux_covers (K - 1) (Nat.add (Nat.add numChunks sampleIdxs.length) 1)
      0 numChunks [] sampleIdxs [] (fun _ => rfl) (by simp) hBounds hSort (by simp only [nat_add_eq]; omega)
  simp only [List.reverse_nil, List.nil_append, Nat.mul_zero] at hEq hFlat
  rw [nat_sub_eq, hEq]
  have hCov' : ∀ i, (hi : i < outChunks.length) →
      IdxTree.Covers256 (K - 1) (i * 256) 256 (outChunks[i]).1 (outChunks[i]).2 := by
    intro i hi; simpa [Nat.zero_add, Nat.mul_comm] using hCov i hi
  obtain ⟨W, hW⟩ := buildIdxTreeBottomUp_covers256 (K - 1) 16 256 outChunks (by omega) hCov'
  rw [hFlat] at hW
  exact ⟨W, hW⟩

/-! #### 5b. RS Lazy / Fallback Soundness, Shared Taylor/Sieve Bound & `checkOneSampleFallback` -/

private theorem peel_eq_fun_v53 {α : Type} {v x : α} (hx : x = v) (f : α → Bool)
    (h : f v = true) : f x = true := hx ▸ h

private theorem if_false_eq_true_v53 {c : Prop} [Decidable c] {e : Bool}
    (h : (if c then false else e) = true) : ¬c ∧ e = true := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; cases h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem not_bool_not_eq_true_v53 {b : Bool} (h : ¬((!b) = true)) : b = true := by
  cases b with
  | true => rfl
  | false => exfalso; exact h rfl

private theorem if_else_eq_true_v53 {c a b : Bool} (h : (if c then a else b) = true) :
    (c = true ∧ a = true) ∨ (c = false ∧ b = true) := by
  cases c with
  | true => exact .inl ⟨rfl, h⟩
  | false => exact .inr ⟨rfl, h⟩

open Lean Elab Tactic Meta in
local elab "peel_v53 " h:ident eqH:ident : tactic => withMainContext do
  let fvarId ← getFVarId h
  let eqId ← getFVarId eqH
  let ldecl ← fvarId.getDecl
  let ty := ldecl.type
  let some (_, lhs, _) := ty.eq? | throwError "not an equality: {ty}"
  match lhs.consumeMData with
  | .letE n t v b _ =>
    let eqTy := (← eqId.getDecl).type
    let some (_, x, _) := eqTy.eq? | throwError "not an eq: {eqTy}"
    let f := Expr.lam n t b .default
    let pf := mkApp6 (mkConst ``peel_eq_fun_v53 []) t v x (mkFVar eqId) f (mkFVar fvarId)
    let mvarId ← getMainGoal
    let (_, mvarId) ← mvarId.note h.getId pf
    let mvarId ← mvarId.clear fvarId
    replaceMainGoal [mvarId]
  | _ => throwError "lhs is not a let/have: {lhs.ctorName} : {lhs}"

private theorem B48_eq_4096_Q48_v53 : (B48 : ℝ) = 4096 * Q48R := by
  unfold B48 Q48R Q48; norm_num

private theorem n48Sub_val_of_abs_3000_v53 {x y : Nat} (hx : |n48Val x| ≤ 2500) (hy : |n48Val y| ≤ 1500) :
    n48Val (n48Sub x y) = n48Val x - n48Val y := by
  unfold n48Val B48R at hx hy
  have h1 : -(2500 * Q48R) ≤ (x : ℝ) - (B48 : ℝ) := by
    have := (le_div_iff₀ Q48R_pos).mp (abs_le.mp hx).1; linarith
  have h2 : (y : ℝ) - (B48 : ℝ) ≤ 1500 * Q48R := by
    have := (div_le_iff₀ Q48R_pos).mp (abs_le.mp hy).2; linarith
  have hleR : (y : ℝ) ≤ ((x + B48 : Nat) : ℝ) := by
    rw [Nat.cast_add]; linarith only [h1, h2, B48_eq_4096_Q48_v53, Q48R_pos]
  exact n48Sub_val (by exact_mod_cast hleR)

private theorem n48Add_val_of_abs_3000_v53 {x y : Nat} (hx : |n48Val x| ≤ 2500) (hy : |n48Val y| ≤ 1500) :
    n48Val (n48Add x y) = n48Val x + n48Val y := by
  unfold n48Val B48R at hx hy
  have h1 : -(2500 * Q48R) ≤ (x : ℝ) - (B48 : ℝ) := by
    have := (le_div_iff₀ Q48R_pos).mp (abs_le.mp hx).1; linarith
  have h2 : -(1500 * Q48R) ≤ (y : ℝ) - (B48 : ℝ) := by
    have := (le_div_iff₀ Q48R_pos).mp (abs_le.mp hy).1; linarith
  have hleR : (B48 : ℝ) ≤ ((x + y : Nat) : ℝ) := by
    rw [Nat.cast_add]; linarith only [h1, h2, B48_eq_4096_Q48_v53, Q48R_pos]
  exact n48Add_val (by exact_mod_cast hleR)

private theorem n48Val_abs_eq_v53 (x : Nat) :
    |n48Val x| = ((if Nat.blt x B48 then Nat.sub B48 x else Nat.sub x B48 : Nat) : ℝ) / Q48R := by
  unfold n48Val B48R
  rw [abs_div, abs_of_pos Q48R_pos]
  congr 1
  by_cases hlt : x < B48
  · simp only [Nat.blt_eq.mpr hlt, ite_true]; rw [nat_sub_eq, Nat.cast_sub hlt.le]
    have hltR : (x : ℝ) < (B48 : ℝ) := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]; ring
  · have hge : B48 ≤ x := Nat.le_of_not_lt hlt
    have hb : Nat.blt x B48 = false := Bool.eq_false_iff.mpr fun h => hlt (Nat.blt_eq.mp h)
    simp only [hb, Bool.false_eq_true, ite_false]; rw [nat_sub_eq, Nat.cast_sub hge]
    have hgeR : (B48 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hge
    rw [abs_of_nonneg (by linarith)]

private theorem sign_of_n48_bound_v53 {y : ℝ} {x err48 : Nat} {wantNeg : Bool}
    (hdist : |y - n48Val x| ≤ (err48 : ℝ) / Q48R)
    (hlt : err48 < (if Nat.blt x B48 then Nat.sub B48 x else Nat.sub x B48))
    (hsign : (Nat.blt x B48 == wantNeg) = true) :
    if wantNeg then y < 0 else 0 < y := by
  have hwant : Nat.blt x B48 = wantNeg := beq_iff_eq.mp hsign
  have hltR : (err48 : ℝ) / Q48R < |n48Val x| := by
    rw [n48Val_abs_eq_v53]
    exact div_lt_div_of_pos_right (by exact_mod_cast hlt) Q48R_pos
  have hstrict : |y - n48Val x| < |n48Val x| := lt_of_le_of_lt hdist hltR
  by_cases hneg : x < B48
  · have hb : Nat.blt x B48 = true := Nat.blt_eq.mpr hneg
    rw [hb] at hwant; subst hwant
    simp only [ite_true]
    have hxNeg : n48Val x < 0 := by
      unfold n48Val B48R
      exact div_neg_of_neg_of_pos (by linarith [show (x : ℝ) < B48 by exact_mod_cast hneg]) Q48R_pos
    rw [abs_of_neg hxNeg] at hstrict
    linarith [(abs_lt.mp hstrict).2]
  · have hb : Nat.blt x B48 = false := Bool.eq_false_iff.mpr fun hc => hneg (Nat.blt_eq.mp hc)
    rw [hb] at hwant; subst hwant
    simp only [Bool.false_eq_true, ite_false]
    have hgt : B48 < x := by
      simp only [hb, Bool.false_eq_true, ite_false] at hlt; rw [nat_sub_eq] at hlt; omega
    have hxPos : 0 < n48Val x := by
      unfold n48Val B48R
      exact div_pos (by linarith [show (B48 : ℝ) < x by exact_mod_cast hgt]) Q48R_pos
    rw [abs_of_pos hxPos] at hstrict
    linarith [(abs_lt.mp hstrict).1]

private theorem strictlySortedLt_sound_v53 (M : Nat) : ∀ (xs : List Nat),
    strictlySortedLt M xs = true → (∀ x ∈ xs, x < M) ∧ List.Pairwise (· < ·) xs
  | [], _ => ⟨by simp, .nil⟩
  | [x], h => by
    simp only [strictlySortedLt] at h
    exact ⟨fun y hy => by simp at hy; rw [hy]; exact Nat.blt_eq.mp h, by simp⟩
  | x :: y :: rest, h => by
    simp only [strictlySortedLt, Bool.and_eq_true] at h
    have hxy : x < y := Nat.blt_eq.mp h.1
    have ⟨hMem, hPair⟩ := strictlySortedLt_sound_v53 M (y :: rest) h.2
    refine ⟨fun z hz => by
      cases hz with
      | head => exact hxy.trans (hMem y (.head _))
      | tail _ hzt => exact hMem z hzt,
      List.pairwise_cons.mpr ⟨fun z hz => by
        cases hz with
        | head => exact hxy
        | tail _ hzt => exact hxy.trans ((List.pairwise_cons.mp hPair).1 z hzt), hPair⟩⟩

private theorem xor_even_odd_v53 (b : Bool) (i : Nat) :
    xor (!b) (i % 2 == 1) = xor b ((i + 1) % 2 == 1) := by
  have hmod : (i + 1) % 2 = 1 - i % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> cases b <;> simp [hmod, h]

private theorem xor_add_parity_v53 (b : Bool) (n i : Nat) :
    xor (xor b (n % 2 == 1)) (i % 2 == 1) = xor b ((n + i) % 2 == 1) := by
  have hmod : (n + i) % 2 = (n % 2 + i % 2) % 2 := Nat.add_mod n i 2
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
    cases b <;> simp [hmod, hn, hi]

private theorem sum_bins_eq_Icc_v53 {α : Type*} [AddCommMonoid α] {K ν : Nat} {bins : Nat → Finset Nat}
    (hPart : (∀ k < K, ∀ n ∈ bins k, 1 ≤ n ∧ n ≤ ν) ∧
      (∀ k1 < K, ∀ k2 < K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
      (∀ n, 1 ≤ n → n ≤ ν → ∃ k < K, n ∈ bins k))
    (f : Nat → α) :
    ∑ k ∈ range K, ∑ n ∈ bins k, f n = ∑ n ∈ Finset.Icc 1 ν, f n := by
  have hdisj : Set.PairwiseDisjoint (↑(range K) : Set Nat) bins := fun k1 hk1 k2 hk2 hne =>
    hPart.2.1 k1 (Finset.mem_range.mp hk1) k2 (Finset.mem_range.mp hk2) hne
  rw [← Finset.sum_biUnion hdisj]
  congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc]
  exact ⟨fun ⟨k, hk, hnk⟩ => hPart.1 k hk n hnk, fun ⟨h1, h2⟩ => hPart.2.2 n h1 h2⟩

/-- Linear-time zero-zeta-reduction destructor for `checkOneSampleFallback` (using `peel_v53`). -/
private theorem checkOneSampleFallback_destruct_eq {cIdx ν : Nat} {qp : WindowPhaseQuadPlan}
    {h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48 shBits : Nat}
    {dec132 : Chunks7} {wantNeg : Bool} {m : Nat}
    {dNeg : Bool} {dAbs δMag96 zMag48 : Nat} {rawC cs : CN48} {re1 msN48 : Nat} {msNeg : Bool}
    {msAbs rAbs iAbs amp48 phaseMulErr48 mainErr48 lazyBound : Nat}
    {tM96 T96 T48 s48 q48 invQ48 s96 p96 : Nat}
    (hdNeg : dNeg = Nat.blt m cIdx)
    (hdAbs : dAbs = if dNeg then Nat.sub cIdx m else Nat.sub m cIdx)
    (hδMag96 : δMag96 = Nat.mul h96 dAbs)
    (hzMag48 : zMag48 = Nat.shiftRight (Nat.mul δMag96 halfDu96) 144)
    (hrawC : rawC = combineDecoded7_132 shBits dNeg zMag48 dec132)
    (hcs : cs = evalPhaseCosSinV5 qp dNeg dAbs)
    (hre1 : re1 = n48Sub (n48Mul cs.re rawC.re) (n48Mul cs.im rawC.im))
    (hmsN48 : msN48 = n48Add re1 re1)
    (hmsNeg : msNeg = Nat.blt msN48 B48)
    (hmsAbs : msAbs = if msNeg then Nat.sub B48 msN48 else Nat.sub msN48 B48)
    (hrAbs : rAbs = if Nat.blt rawC.re B48 then Nat.sub B48 rawC.re else Nat.sub rawC.re B48)
    (hiAbs : iAbs = if Nat.blt rawC.im B48 then Nat.sub B48 rawC.im else Nat.sub rawC.im B48)
    (hamp48 : amp48 = Nat.add (Nat.add rAbs iAbs) Q48)
    (hphaseMulErr48 : phaseMulErr48 = Nat.add (Nat.shiftRight (Nat.mul amp48 (Nat.add qp.phaseErr48 256)) 47) 16)
    (hmainErr48 : mainErr48 = Nat.add baseErr48 phaseMulErr48)
    (hlazyBound : lazyBound = Nat.add (Nat.add mainErr48 (Nat.mul 3 tNegQuarterHi48)) errRS0_48)
    (htM96 : tM96 = if dNeg then Nat.sub qp.tc96 δMag96 else Nat.add qp.tc96 δMag96)
    (hT96 : T96 = Nat.shiftRight (Nat.mul tM96 invTwoPi96N) 96)
    (hT48 : T48 = Nat.shiftRight T96 48)
    (hs48 : s48 = Nat.sqrt (Nat.shiftLeft T48 48))
    (hq48 : q48 = Nat.sqrt (Nat.shiftLeft s48 48))
    (hinvQ48 : invQ48 = Nat.div (Nat.shiftLeft 1 96) q48)
    (hs96 : s96 = Nat.sqrt (Nat.shiftLeft T96 96))
    (hp96 : p96 = Nat.sub s96 (Nat.shiftLeft ν 96))
    (h : checkOneSampleFallback cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
      shBits dec132 wantNeg m = true) :
    amp48 ≤ 1024 * Q48 ∧
    ((lazyBound < msAbs ∧ (msNeg == wantNeg) = true) ∨
     (0 < q48 ∧ ∃ corrB termB zN48,
       correctionN48 p96 = some corrB ∧
       termB = n48Mul corrB (Nat.add B48 invQ48) ∧
       zN48 = (if Nat.beq (Nat.land ν 1) 0 then n48Sub msN48 termB else n48Add msN48 termB) ∧
       Nat.add (Nat.add mainErr48 (Nat.shiftLeft 1 30)) errRS0_48 <
         (if Nat.blt zN48 B48 then Nat.sub B48 zN48 else Nat.sub zN48 B48) ∧
       (Nat.blt zN48 B48 == wantNeg) = true)) := by
  unfold checkOneSampleFallback at h
  peel_v53 h hdNeg; peel_v53 h hdAbs; peel_v53 h hδMag96; peel_v53 h hzMag48
  peel_v53 h hrawC; peel_v53 h hcs; peel_v53 h hre1; peel_v53 h hmsN48
  peel_v53 h hmsNeg; peel_v53 h hmsAbs; peel_v53 h hrAbs; peel_v53 h hiAbs; peel_v53 h hamp48
  obtain ⟨hamp, h⟩ := if_false_eq_true_v53 h
  have hampLe : amp48 ≤ 1024 * Q48 := by
    have hnot : ¬ (Nat.shiftLeft 1024 48 < amp48) := fun hc => hamp (Nat.blt_eq.mpr hc)
    rw [nat_shiftLeft_mul] at hnot; unfold Q48; omega
  refine ⟨hampLe, ?_⟩
  peel_v53 h hphaseMulErr48; peel_v53 h hmainErr48; peel_v53 h hlazyBound
  rcases if_else_eq_true_v53 h with ⟨hlazy, hsign⟩ | ⟨_, hfb⟩
  · exact .inl ⟨Nat.blt_eq.mp hlazy, hsign⟩
  · right
    peel_v53 hfb htM96; peel_v53 hfb hT96; peel_v53 hfb hT48; peel_v53 hfb hs48; peel_v53 hfb hq48
    obtain ⟨hq0, hfb⟩ := if_false_eq_true_v53 hfb
    have hqPos : 0 < q48 := Nat.pos_of_ne_zero fun hc => hq0 (Nat.beq_eq.mpr hc)
    refine ⟨hqPos, ?_⟩
    peel_v53 hfb hinvQ48; peel_v53 hfb hs96; peel_v53 hfb hp96
    cases hcorr : correctionN48 p96 with
    | none => rw [hcorr] at hfb; cases hfb
    | some corrB =>
      rw [hcorr] at hfb; dsimp only at hfb
      rw [Bool.and_eq_true] at hfb
      exact ⟨corrB, _, _, rfl, rfl, rfl, Nat.blt_eq.mp hfb.1, hfb.2⟩

/-- Lazy Riemann–Siegel remainder bound: `|Z(t) - mainSum(t)| ≤ 3 * tNegQuarterHi48/Q48R + errRS0_48/Q48R`. -/
private theorem rs_lazy_dist_v53 {ν tNegQuarterHi48 errRS0_48 : Nat} {tR : ℝ}
    (hRS : let T := tR / (2 * Real.pi)
      16 ≤ T ∧ ⌊Real.sqrt T⌋₊ = ν ∧
      T ^ (-(1 / 4) : ℝ) ≤ (tNegQuarterHi48 : ℝ) / Q48R ∧
      hardyZErrorBoundRS₀ tR ≤ (errRS0_48 : ℝ) / Q48R) :
    |Zeta.hardyZ tR - mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR ν| ≤
      3 * ((tNegQuarterHi48 : ℝ) / Q48R) + (errRS0_48 : ℝ) / Q48R := by
  set T : ℝ := tR / (2 * Real.pi)
  have hT16 : 16 ≤ T := hRS.1
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT16
  have hfloor : ⌊Real.sqrt T⌋₊ = ν := hRS.2.1
  set pR : ℝ := Real.sqrt T - (ν : ℝ)
  have hp0 : 0 ≤ pR := by dsimp only [pR]; rw [← hfloor]; exact sub_nonneg.mpr (Nat.floor_le (Real.sqrt_nonneg _))
  have hp1 : pR ≤ 1 := by dsimp only [pR]; rw [← hfloor]; linarith [Nat.lt_floor_add_one (Real.sqrt T)]
  have hremLe : |Zeta.hardyZ tR - hardyZApproximantRS₀ tR| ≤ (errRS0_48 : ℝ) / Q48R :=
    (abs_hardyZRemainderRS₀_le hT16).trans hRS.2.2.2
  have hcorrTerm : |(-1 : ℝ) ^ ν * T ^ (-(1 / 4) : ℝ) * correction pR| ≤ 3 * ((tNegQuarterHi48 : ℝ) / Q48R) := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.rpow_pos_of_pos hTpos _)]
    calc T ^ (-(1 / 4) : ℝ) * |correction pR|
        ≤ ((tNegQuarterHi48 : ℝ) / Q48R) * (11 / 5) :=
          mul_le_mul hRS.2.2.1 (abs_correction_le' hp0 hp1) (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)
      _ ≤ 3 * ((tNegQuarterHi48 : ℝ) / Q48R) := by
          have : (0 : ℝ) ≤ (tNegQuarterHi48 : ℝ) / Q48R := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
          linarith
  have hdiff : hardyZApproximantRS₀ tR - mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR ν =
      -((-1 : ℝ) ^ ν * T ^ (-(1 / 4) : ℝ) * correction pR) := by
    unfold hardyZApproximantRS₀; rw [hfloor]; ring
  have h2 : |hardyZApproximantRS₀ tR - mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR ν| ≤
      3 * ((tNegQuarterHi48 : ℝ) / Q48R) := by rw [hdiff, abs_neg]; exact hcorrTerm
  exact (abs_sub_le (Zeta.hardyZ tR) (hardyZApproximantRS₀ tR) _).trans (by linarith only [hremLe, h2])

/-- Explicit RS correction branch soundness (mirror of `OSFFTBridge`). -/
private theorem rs_fallback_branch_sound {ν mainErr48 errRS0_48 tM96 T96 T48 s48 q48 invQ48 s96 p96
    msN48 corrB termB zN48 : Nat} {wantNeg : Bool} {tR : ℝ}
    (ht0 : 0 ≤ tR) (htRLe : tR ≤ 40000000000) (htM96R : (tM96 : ℝ) / Q96R = tR)
    (hT96 : T96 = Nat.shiftRight (Nat.mul tM96 invTwoPi96N) 96)
    (hT48 : T48 = Nat.shiftRight T96 48)
    (hs48 : s48 = Nat.sqrt (Nat.shiftLeft T48 48))
    (hq48 : q48 = Nat.sqrt (Nat.shiftLeft s48 48))
    (hinvQ48 : invQ48 = Nat.div (Nat.shiftLeft 1 96) q48)
    (hs96 : s96 = Nat.sqrt (Nat.shiftLeft T96 96))
    (hp96 : p96 = Nat.sub s96 (Nat.shiftLeft ν 96))
    (hRS : let T := tR / (2 * Real.pi)
      16 ≤ T ∧ ⌊Real.sqrt T⌋₊ = ν ∧ hardyZErrorBoundRS₀ tR ≤ (errRS0_48 : ℝ) / Q48R)
    (hmsAbs2080 : |n48Val msN48| ≤ 2080)
    (hmainErr : |n48Val msN48 - mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR ν| ≤ (mainErr48 : ℝ) / Q48R)
    (hq48Pos : 0 < q48) (hcorr : correctionN48 p96 = some corrB)
    (htermB : termB = n48Mul corrB (Nat.add B48 invQ48))
    (hzN48 : zN48 = if Nat.beq (Nat.land ν 1) 0 then n48Sub msN48 termB else n48Add msN48 termB)
    (hstrict : Nat.add (Nat.add mainErr48 (Nat.shiftLeft 1 30)) errRS0_48 <
      (if Nat.blt zN48 B48 then Nat.sub B48 zN48 else Nat.sub zN48 B48))
    (hsign : (Nat.blt zN48 B48 == wantNeg) = true) :
    if wantNeg then Zeta.hardyZ tR < 0 else 0 < Zeta.hardyZ tR := by
  set T : ℝ := tR / (2 * Real.pi)
  have hT16 : 16 ≤ T := hRS.1
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT16
  have hfloor : ⌊Real.sqrt T⌋₊ = ν := hRS.2.1
  set pR : ℝ := Real.sqrt T - (ν : ℝ)
  have hp0 : 0 ≤ pR := by dsimp only [pR]; rw [← hfloor]; exact sub_nonneg.mpr (Nat.floor_le (Real.sqrt_nonneg _))
  have hp1 : pR ≤ 1 := by dsimp only [pR]; rw [← hfloor]; linarith only [Nat.lt_floor_add_one (Real.sqrt T)]
  have hremLe : |Zeta.hardyZ tR - hardyZApproximantRS₀ tR| ≤ (errRS0_48 : ℝ) / Q48R :=
    (abs_hardyZRemainderRS₀_le hT16).trans hRS.2.2
  have hT96Err : |(T96 : ℝ) / Q96R - T| ≤ 1 / (2 ^ 55 : ℝ) := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul tM96 invTwoPi96N) 96
    rw [show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl, ← hT96] at hsh
    have h1 : |(T96 : ℝ) / Q96R - tR * ((invTwoPi96N : ℝ) / Q96R)| ≤ 1 / Q96R := by
      have heq : (T96 : ℝ) / Q96R - tR * ((invTwoPi96N : ℝ) / Q96R) =
          ((T96 : ℝ) - ((Nat.mul tM96 invTwoPi96N : Nat) : ℝ) / Q96R) / Q96R := by
        rw [← htM96R, nat_mul_eq, Nat.cast_mul]; ring
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hsh Q96R_pos.le
    have h2 : |tR * ((invTwoPi96N : ℝ) / Q96R) - T| ≤ 40000000000 / Q96R := by
      have heq : tR * ((invTwoPi96N : ℝ) / Q96R) - T = tR * ((invTwoPi96N : ℝ) / Q96R - 1 / (2 * Real.pi)) := by
        dsimp only [T]; ring
      rw [heq, abs_mul, abs_of_nonneg ht0]
      calc tR * |(invTwoPi96N : ℝ) / Q96R - 1 / (2 * Real.pi)|
          ≤ 40000000000 * (1 / Q96R) := mul_le_mul htRLe (by simpa only [one_div] using verifiedQ96Consts.invTwoPi) (abs_nonneg _) (by norm_num)
        _ = 40000000000 / Q96R := by ring
    have hnum : 1 / Q96R + 40000000000 / Q96R ≤ 1 / (2 ^ 55 : ℝ) := by
      rw [← add_div]; exact div_Q96R_le_of_le (by norm_num) (by norm_num)
    exact (abs_sub_le ((T96 : ℝ) / Q96R) (tR * ((invTwoPi96N : ℝ) / Q96R)) T).trans (by linarith only [h1, h2, hnum])
  have hT48Err : |(T48 : ℝ) / Q48R - T| ≤ 2 / Q48R := by
    have hsh := abs_nat_shiftRight_sub_le T96 48
    have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by rw [Nat.cast_pow, Nat.cast_ofNat, Q48R_eq_pow48]
    rw [h48, ← hT48] at hsh
    have h1 : |(T48 : ℝ) / Q48R - (T96 : ℝ) / Q96R| ≤ 1 / Q48R := by
      have heq : (T48 : ℝ) / Q48R - (T96 : ℝ) / Q96R = ((T48 : ℝ) - (T96 : ℝ) / Q48R) / Q48R := by
        rw [Q96R_eq_Q48R_sq, sub_div, div_div]
      rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hsh Q48R_pos.le
    have h2 : (1 : ℝ) / (2 ^ 55 : ℝ) ≤ 1 / Q48R := by
      rw [Q48R_eq_pow48]
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos zero_lt_two _) (pow_le_pow_right₀ (by norm_num) (by decide))
    exact (abs_sub_le ((T48 : ℝ) / Q48R) ((T96 : ℝ) / Q96R) T).trans (by linarith only [h1, h2, hT96Err])
  have hsqrtNatErr : ∀ (a k : Nat) (Q : ℝ) (hQpos : 0 < Q) (hQk : ((2 ^ k : Nat) : ℝ) = Q),
      |(Nat.sqrt (Nat.shiftLeft a k) : ℝ) / Q - Real.sqrt ((a : ℝ) / Q)| ≤ 1 / Q := by
    intro a k Q hQpos hQk
    have hlo : ((Nat.sqrt (Nat.shiftLeft a k) : ℝ)) ^ 2 ≤ (a : ℝ) * Q := by
      have h1 : (Nat.sqrt (Nat.shiftLeft a k)) ^ 2 ≤ a * 2 ^ k := by
        rw [sq, ← nat_shiftLeft_mul]; exact Nat.sqrt_le _
      rw [← hQk]; exact_mod_cast h1
    have hhi : (a : ℝ) * Q < ((Nat.sqrt (Nat.shiftLeft a k) : ℝ) + 1) ^ 2 := by
      have h1 : a * 2 ^ k < (Nat.sqrt (Nat.shiftLeft a k) + 1) ^ 2 := by
        rw [sq, ← nat_shiftLeft_mul]; exact Nat.lt_succ_sqrt _
      rw [← hQk]; exact_mod_cast h1
    have h1 : (Nat.sqrt (Nat.shiftLeft a k) : ℝ) / Q ≤ Real.sqrt ((a : ℝ) / Q) := by
      rw [Real.le_sqrt (div_nonneg (Nat.cast_nonneg _) hQpos.le) (div_nonneg (Nat.cast_nonneg _) hQpos.le),
        div_pow, div_le_div_iff₀ (sq_pos_of_pos hQpos) hQpos]; nlinarith only [hlo, hQpos]
    have h2 : Real.sqrt ((a : ℝ) / Q) < ((Nat.sqrt (Nat.shiftLeft a k) : ℝ) + 1) / Q := by
      rw [Real.sqrt_lt' (div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) hQpos),
        div_pow, div_lt_div_iff₀ hQpos (sq_pos_of_pos hQpos)]; nlinarith only [hhi, hQpos]
    rw [add_div] at h2; rw [abs_le]; constructor <;> linarith only [h1, h2]
  have hsqrtLip : ∀ {x y c : ℝ}, 0 ≤ x → 0 ≤ y → 0 < c → c ≤ Real.sqrt y →
      |Real.sqrt x - Real.sqrt y| ≤ |x - y| / c := by
    intro x y c hx hy hc hcy
    have hden : c ≤ Real.sqrt x + Real.sqrt y := by linarith only [hcy, Real.sqrt_nonneg x]
    have hmul : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
      nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy]
    have hdiv : Real.sqrt x - Real.sqrt y = (x - y) / (Real.sqrt x + Real.sqrt y) := by
      rw [eq_div_iff (by linarith only [hc, hden])]; exact hmul
    rw [hdiv, abs_div, abs_of_pos (show 0 < Real.sqrt x + Real.sqrt y by linarith only [hc, hden])]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc hden
  have h4 : 4 ≤ Real.sqrt T :=
    (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] : (4 : ℝ) = Real.sqrt (4 ^ 2)).le.trans (Real.sqrt_le_sqrt (by linarith only [hT16]))
  have h2 : 2 ≤ Real.sqrt (Real.sqrt T) :=
    (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] : (2 : ℝ) = Real.sqrt (2 ^ 2)).le.trans (Real.sqrt_le_sqrt (by linarith only [h4]))
  have hs96Err : |(s96 : ℝ) / Q96R - Real.sqrt T| ≤ 1 / Q48R := by
    have hA : |(s96 : ℝ) / Q96R - Real.sqrt ((T96 : ℝ) / Q96R)| ≤ 1 / Q96R := by
      rw [hs96]; exact hsqrtNatErr T96 96 Q96R Q96R_pos rfl
    have hB : |Real.sqrt ((T96 : ℝ) / Q96R) - Real.sqrt T| ≤ (1 / (2 ^ 55 : ℝ)) / 4 :=
      (hsqrtLip (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le) hTpos.le (by norm_num) h4).trans (div_le_div_of_nonneg_right hT96Err (by norm_num))
    have h1 : (1 : ℝ) / Q96R ≤ (1 / 2) / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    have h2' : (1 / (2 ^ 55 : ℝ)) / 4 ≤ (1 / 2) / Q48R := by rw [Q48R_eq_pow48]; norm_num
    exact (abs_sub_le ((s96 : ℝ) / Q96R) (Real.sqrt ((T96 : ℝ) / Q96R)) (Real.sqrt T)).trans (by linarith only [hA, hB, h1, h2'])
  have hp96Err : |(p96 : ℝ) / Q96R - pR| ≤ 1 / Q48R := by
    rw [hp96]; dsimp only [pR]
    by_cases hge : Nat.shiftLeft ν 96 ≤ s96
    · rw [nat_sub_eq, Nat.cast_sub hge, nat_shiftLeft_mul, Nat.cast_mul, sub_div,
        show ((ν : ℝ) * Q96R) / Q96R = (ν : ℝ) from mul_div_cancel_right₀ _ Q96R_pos.ne']
      simpa only [show (s96 : ℝ) / Q96R - (ν : ℝ) - (Real.sqrt T - (ν : ℝ)) = (s96 : ℝ) / Q96R - Real.sqrt T by ring] using hs96Err
    · have hlt : s96 < ν * 2 ^ 96 := by rw [nat_shiftLeft_mul] at hge; clear * - hge; omega
      have hp0N : Nat.sub s96 (Nat.shiftLeft ν 96) = 0 := by rw [nat_sub_eq, nat_shiftLeft_mul]; clear * - hlt; omega
      rw [hp0N, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg hp0]
      have hsLeNu : (s96 : ℝ) / Q96R ≤ (ν : ℝ) := by rw [div_le_iff₀ Q96R_pos]; unfold Q96R; exact_mod_cast hlt.le
      linarith only [(abs_le.mp hs96Err).1, hsLeNu]
  have hcorrSpec := correctionN48_spec hp0 hp1 hp96Err hcorr
  have h48Q : ((2 ^ 48 : Nat) : ℝ) = Q48R := by rw [Nat.cast_pow, Nat.cast_ofNat, Q48R_eq_pow48]
  have hs48Err : |(s48 : ℝ) / Q48R - Real.sqrt T| ≤ 2 / Q48R := by
    have hA : |(s48 : ℝ) / Q48R - Real.sqrt ((T48 : ℝ) / Q48R)| ≤ 1 / Q48R := by
      rw [hs48]; exact hsqrtNatErr T48 48 Q48R Q48R_pos h48Q
    have hB : |Real.sqrt ((T48 : ℝ) / Q48R) - Real.sqrt T| ≤ 1 / Q48R := by
      have h1 := (hsqrtLip (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) hTpos.le (by norm_num) h4).trans (div_le_div_of_nonneg_right hT48Err (by norm_num))
      have h2' : (2 / Q48R) / 4 ≤ 1 / Q48R := by
        rw [show (2 / Q48R) / 4 = (1 / 2) / Q48R by ring]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
      linarith only [h1, h2']
    exact (abs_sub_le ((s48 : ℝ) / Q48R) (Real.sqrt ((T48 : ℝ) / Q48R)) (Real.sqrt T)).trans (by linarith only [hA, hB])
  have hq48Err : |(q48 : ℝ) / Q48R - Real.sqrt (Real.sqrt T)| ≤ 2 / Q48R := by
    have hA : |(q48 : ℝ) / Q48R - Real.sqrt ((s48 : ℝ) / Q48R)| ≤ 1 / Q48R := by
      rw [hq48]; exact hsqrtNatErr s48 48 Q48R Q48R_pos h48Q
    have hB : |Real.sqrt ((s48 : ℝ) / Q48R) - Real.sqrt (Real.sqrt T)| ≤ 1 / Q48R := by
      have h1 := (hsqrtLip (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) (Real.sqrt_nonneg _) (by norm_num) h2).trans (div_le_div_of_nonneg_right hs48Err (by norm_num))
      have h2' : (2 / Q48R) / 2 = 1 / Q48R := by ring
      linarith only [h1, h2']
    exact (abs_sub_le ((q48 : ℝ) / Q48R) (Real.sqrt ((s48 : ℝ) / Q48R)) (Real.sqrt (Real.sqrt T))).trans (by linarith only [hA, hB])
  have hinvQErr : |(invQ48 : ℝ) / Q48R - T ^ (-(1 / 4) : ℝ)| ≤ 3 / Q48R := by
    have hTneg14 : T ^ (-(1 / 4) : ℝ) = (Real.sqrt (Real.sqrt T))⁻¹ := by
      rw [Real.rpow_neg hTpos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hTpos.le]; norm_num
    have hq48Ge : 1.9 ≤ (q48 : ℝ) / Q48R := by
      have hq : (2 : ℝ) / Q48R ≤ 0.1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
      linarith only [(abs_le.mp hq48Err).1, h2, hq]
    have hdiv := abs_nat_div_sub_le (Nat.shiftLeft 1 96) q48 hq48Pos
    have hinvQ48' : invQ48 = Nat.shiftLeft 1 96 / q48 := hinvQ48
    rw [← hinvQ48'] at hdiv
    have h1 : |(invQ48 : ℝ) / Q48R - ((q48 : ℝ) / Q48R)⁻¹| ≤ 1 / Q48R := by
      have h96 : ((Nat.shiftLeft 1 96 : Nat) : ℝ) = Q48R * Q48R := by
        rw [nat_shiftLeft_mul, one_mul, show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl, Q96R_eq_Q48R_sq]
      have heq : (invQ48 : ℝ) / Q48R - ((q48 : ℝ) / Q48R)⁻¹ = ((invQ48 : ℝ) - ((Nat.shiftLeft 1 96 : Nat) : ℝ) / (q48 : ℝ)) / Q48R := by
        rw [h96, inv_div, sub_div, div_right_comm _ (q48 : ℝ) Q48R, mul_div_cancel_right₀ _ Q48R_pos.ne']
      rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hdiv Q48R_pos.le
    have h2d : |((q48 : ℝ) / Q48R)⁻¹ - (Real.sqrt (Real.sqrt T))⁻¹| ≤ 2 / Q48R := by
      have heq : ((q48 : ℝ) / Q48R)⁻¹ - (Real.sqrt (Real.sqrt T))⁻¹ =
          -((q48 : ℝ) / Q48R - Real.sqrt (Real.sqrt T)) / (((q48 : ℝ) / Q48R) * Real.sqrt (Real.sqrt T)) := by
        rw [inv_sub_inv (by linarith only [hq48Ge]) (by linarith only [h2])]; ring
      rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos (show 0 < (q48 : ℝ) / Q48R by linarith only [hq48Ge]) (show 0 < Real.sqrt (Real.sqrt T) by linarith only [h2]))]
      calc _ ≤ (2 / Q48R) / (1.9 * 2) := div_le_div₀ (div_nonneg zero_le_two Q48R_pos.le) hq48Err (by norm_num) (mul_le_mul hq48Ge h2 (by norm_num) (by linarith only [hq48Ge]))
        _ = (2 / 3.8) / Q48R := by ring
        _ ≤ 2 / Q48R := div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    rw [hTneg14]; exact (abs_sub_le ((invQ48 : ℝ) / Q48R) (((q48 : ℝ) / Q48R)⁻¹) _).trans (by linarith only [h1, h2d])
  have hTneg14Le : T ^ (-(1 / 4) : ℝ) ≤ 1 / 2 := by
    have h4' : (2 : ℝ) ≤ T ^ (1 / 4 : ℝ) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ = (16 : ℝ) ^ (1 / 4 : ℝ) := by norm_num
        _ ≤ T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hT16 (by norm_num)
    rw [Real.rpow_neg hTpos.le, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]; exact (inv_le_inv₀ (by linarith only [h4']) (by norm_num)).mpr h4'
  have hinvQLe : (invQ48 : ℝ) / Q48R ≤ 0.6 := by
    have hq : (3 : ℝ) / Q48R ≤ 0.1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    linarith only [(abs_le.mp hinvQErr).2, hTneg14Le, hq]
  have hcorrAbs : |n48Val corrB| ≤ 3 := by
    have hq : ((2 ^ 28 : Nat) : ℝ) / Q48R ≤ 0.1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    linarith only [abs_sub_abs_le_abs_sub (n48Val corrB) (correction pR), hcorrSpec, abs_correction_le' hp0 hp1, hq]
  have hinvQVal : n48Val (Nat.add B48 invQ48) = (invQ48 : ℝ) / Q48R := by
    unfold n48Val B48R; rw [nat_add_eq, Nat.cast_add]; ring
  have htermMul := n48Mul_approx (n48Mul_noUnder_of_abs (x := corrB) (y := Nat.add B48 invQ48)
    (by rw [hinvQVal, abs_of_nonneg (div_nonneg (Nat.cast_nonneg invQ48) Q48R_pos.le)]
        exact (mul_le_mul hcorrAbs hinvQLe (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) (by norm_num)).trans (by norm_num)))
  rw [hinvQVal, ← htermB] at htermMul
  have htermErr : |n48Val termB - T ^ (-(1 / 4) : ℝ) * correction pR| ≤ ((Nat.shiftLeft 1 30 : Nat) : ℝ) / Q48R := by
    have hsp : n48Val corrB * ((invQ48 : ℝ) / Q48R) - T ^ (-(1 / 4) : ℝ) * correction pR =
        n48Val corrB * ((invQ48 : ℝ) / Q48R - T ^ (-(1 / 4) : ℝ)) + (n48Val corrB - correction pR) * T ^ (-(1 / 4) : ℝ) := by ring
    have hA : |n48Val corrB * ((invQ48 : ℝ) / Q48R - T ^ (-(1 / 4) : ℝ))| ≤ 9 / Q48R := by
      rw [abs_mul]; calc _ ≤ 3 * (3 / Q48R) := mul_le_mul hcorrAbs hinvQErr (abs_nonneg _) (by norm_num)
        _ = 9 / Q48R := by ring
    have hB : |(n48Val corrB - correction pR) * T ^ (-(1 / 4) : ℝ)| ≤ ((2 ^ 28 : Nat) : ℝ) / Q48R := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hTpos _)]
      have hnn : (0 : ℝ) ≤ ((2 ^ 28 : Nat) : ℝ) / Q48R := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
      calc _ ≤ (((2 ^ 28 : Nat) : ℝ) / Q48R) * (1 / 2) := mul_le_mul hcorrSpec hTneg14Le (Real.rpow_nonneg hTpos.le _) hnn
        _ ≤ ((2 ^ 28 : Nat) : ℝ) / Q48R := by linarith only [hnn]
    have h2 : |n48Val corrB * ((invQ48 : ℝ) / Q48R) - T ^ (-(1 / 4) : ℝ) * correction pR| ≤ 9 / Q48R + ((2 ^ 28 : Nat) : ℝ) / Q48R := by
      rw [hsp]; exact (abs_add_le _ _).trans (add_le_add hA hB)
    have hnum : 1 / Q48R + 9 / Q48R + ((2 ^ 28 : Nat) : ℝ) / Q48R ≤ ((Nat.shiftLeft 1 30 : Nat) : ℝ) / Q48R := by
      rw [nat_shiftLeft_mul, one_mul, ← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    exact (abs_sub_le (n48Val termB) (n48Val corrB * ((invQ48 : ℝ) / Q48R)) _).trans (by linarith only [htermMul, h2, hnum])
  have htermAbs : |n48Val termB| ≤ 3 := by
    have hq : (1 : ℝ) / Q48R ≤ 0.1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    have hm : |n48Val corrB * ((invQ48 : ℝ) / Q48R)| ≤ 1.8 := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)]
      exact (mul_le_mul hcorrAbs hinvQLe (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) (by norm_num)).trans (by norm_num)
    linarith only [abs_sub_abs_le_abs_sub (n48Val termB) (n48Val corrB * ((invQ48 : ℝ) / Q48R)), htermMul, hm, hq]
  have hzApproxErr : |n48Val zN48 - hardyZApproximantRS₀ tR| ≤ (mainErr48 : ℝ) / Q48R + ((Nat.shiftLeft 1 30 : Nat) : ℝ) / Q48R := by
    have hland : Nat.land ν 1 = ν % 2 := by rw [show (1 : Nat) = 2 ^ 1 - 1 by decide, nat_land_mask]; rfl
    unfold hardyZApproximantRS₀; rw [hfloor, hzN48, hland]
    by_cases hev : ν % 2 = 0
    · simp only [Nat.beq_eq.mpr hev, ite_true]
      rw [n48Sub_val_of_abs_3000_v53 (by linarith only [hmsAbs2080]) (by linarith only [htermAbs]), Even.neg_one_pow (Nat.even_iff.mpr hev), one_mul]
      rw [show (n48Val msN48 - n48Val termB) - (mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR ν - T ^ (-(1 / 4) : ℝ) * correction pR) =
          (n48Val msN48 - mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR ν) - (n48Val termB - T ^ (-(1 / 4) : ℝ) * correction pR) by ring]
      exact (abs_sub _ _).trans (add_le_add hmainErr htermErr)
    · have hb : Nat.beq (ν % 2) 0 = false := Bool.eq_false_iff.mpr fun hc => hev (Nat.eq_of_beq_eq_true hc)
      simp only [hb, Bool.false_eq_true, ite_false]
      rw [n48Add_val_of_abs_3000_v53 (by linarith only [hmsAbs2080]) (by linarith only [htermAbs]), Odd.neg_one_pow (Nat.odd_iff.mpr (by clear * - hev; omega))]
      rw [show (n48Val msN48 + n48Val termB) - (mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR ν - (-1) * T ^ (-(1 / 4) : ℝ) * correction pR) =
          (n48Val msN48 - mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR ν) + (n48Val termB - T ^ (-(1 / 4) : ℝ) * correction pR) by ring]
      exact (abs_add_le _ _).trans (add_le_add hmainErr htermErr)
  have hzDist : |Zeta.hardyZ tR - n48Val zN48| ≤ ((Nat.add (Nat.add mainErr48 (Nat.shiftLeft 1 30)) errRS0_48 : Nat) : ℝ) / Q48R := by
    simp only [nat_add_eq, Nat.cast_add, add_div]; rw [abs_sub_comm] at hzApproxErr
    exact (abs_sub_le (Zeta.hardyZ tR) (hardyZApproximantRS₀ tR) (n48Val zN48)).trans (by linarith only [hremLe, hzApproxErr])
  exact sign_of_n48_bound_v53 hzDist hstrict hsign

/-- Shared `R = 7` OS-FFT Taylor-tail, bin-sieve error, and coordinate conversion bundle for one sample `m < cert.M`. -/
private theorem taylor_headSum_bound_v53 {cert : OSWindowCert} {tp : WindowThetaPlan}
    {m : Nat} {bins : Nat → Finset Nat}
    (hm : m < cert.M) (hShift : cert.tShift ≤ 80) (hduShift : cert.duShift ≤ 80)
    (hcIdx : cert.cIdx < cert.M) (hνLe : cert.ν ≤ 80000)
    (hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
    (htp : ThetaPlanValid cert tp)
    (hBinsPart :
      (∀ k < cert.K, ∀ n ∈ bins k, 1 ≤ n ∧ n ≤ cert.ν) ∧
      (∀ k1 < cert.K, ∀ k2 < cert.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
      (∀ n, 1 ≤ n → n ≤ cert.ν → ∃ k < cert.K, n ∈ bins k))
    (hBinsGap : ∀ k < cert.K, ∀ n ∈ bins k,
      |Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)| ≤
        ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((n - 1 : Nat) : ℝ) / Q96R)
    (hmaxZ : Nat.add (Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
        (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)))
        (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)) 144) 2 ≤ Nat.shiftRight Q48 1) :
    let h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
    let du96 := Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)
    let halfDu96 := Nat.shiftRight du96 1
    let halfAlpha96 := Nat.shiftRight (Nat.shiftRight (Nat.mul du96 h96) 96) 1
    let maxGap96 := Nat.shiftLeft cert.maxGap80 16
    let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
    let maxGapZ48 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) maxGap96) 144) 2
    let taylorRad48 := Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) (zPow48Hi maxGapZ48 7 Q48)) 5040) 4
    let tcInt := Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift
    let sieveErr48 := Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
      (Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096
    let dNeg := Nat.blt m cert.cIdx
    let dAbs := if dNeg then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx
    let δMag96 := Nat.mul h96 dAbs
    let zMag48 := Nat.shiftRight (Nat.mul δMag96 halfDu96) 144
    let tM96 := if dNeg then Nat.sub tp.tc96 δMag96 else Nat.add tp.tc96 δMag96
    let tR : ℝ := gridPoint cert m
    let dInt : ℝ := (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ)
    let zR : ℝ := (dInt * hR cert) * (duR cert / 2)
    let betaR : ℝ := (halfAlpha96 : ℝ) / Q96R
    let sumTarget : ℂ := ∑ r ∈ range 7, ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) *
      (expI (betaR * dInt ^ 2) * ∑ k ∈ range cert.K, expI (-dInt * (k : ℝ) * (duR cert * hR cert)) *
        binTarget (tCenter cert) (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r)
    |zR| ≤ 1 / 2 ∧
    zMag48 ≤ Q48 / 2 ∧
    abs ((zMag48 : ℝ) / Q48R - |zR|) ≤ 1 / Q48R ∧
    zR = (if dNeg then -|zR| else |zR|) ∧
    (tM96 : ℝ) / Q96R = tR ∧
    2 * ‖BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1) - expI (-zR - betaR * dInt ^ 2) * sumTarget‖ ≤
      (taylorRad48 : ℝ) / Q48R ∧
    3.3 * ∑ k ∈ range cert.K, binSieveErr (tCenter cert) (bins k) ≤ (sieveErr48 : ℝ) / Q48R := by
  intro h96 du96 halfDu96 halfAlpha96 maxGap96 maxDeltaIdx maxGapZ48 taylorRad48 tcInt sieveErr48
    dNeg dAbs δMag96 zMag48 tM96 tR dInt zR betaR sumTarget
  set tcR : ℝ := tCenter cert
  set δR : ℝ := dInt * hR cert
  have htEq : tR = tcR + δR := gridPoint_eq_tCenter_add cert m
  have hh96R : (h96 : ℝ) / Q96R = hR cert := by
    dsimp only [h96]; unfold hR Q96R
    rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow]
    have hpow : ((2 ^ 96 : Nat) : ℝ) = (2 : ℝ) ^ cert.tShift * (2 : ℝ) ^ (96 - cert.tShift) := by
      rw [← pow_add, show cert.tShift + (96 - cert.tShift) = 96 by clear * - hShift; omega]; norm_cast
    rw [hpow, Nat.cast_ofNat, mul_div_mul_right _ _ (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  have hdu96R : (du96 : ℝ) / Q96R = duR cert := by
    dsimp only [du96]; unfold duR Q96R
    rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow]
    have hpow : ((2 ^ 96 : Nat) : ℝ) = (2 : ℝ) ^ cert.duShift * (2 : ℝ) ^ (96 - cert.duShift) := by
      rw [← pow_add, show cert.duShift + (96 - cert.duShift) = 96 by clear * - hduShift; omega]; norm_cast
    rw [hpow, Nat.cast_ofNat, mul_div_mul_right _ _ (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  have hduEven : du96 = 2 * halfDu96 := by
    dsimp only [halfDu96, du96]; rw [nat_shiftRight_div, pow_one, nat_shiftLeft_mul, nat_sub_eq]
    have h2 : 2 ^ (96 - cert.duShift) = 2 * 2 ^ (95 - cert.duShift) := by
      rw [← pow_succ', show 95 - cert.duShift + 1 = 96 - cert.duShift by clear * - hduShift; omega]
    rw [h2, ← mul_assoc, mul_comm cert.duNum 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hhalfDuR : (halfDu96 : ℝ) / Q96R = duR cert / 2 := by
    rw [← hdu96R, hduEven, Nat.cast_mul]; push_cast; ring
  have hdAbsR : (dAbs : ℝ) = |dInt| ∧ dInt = if dNeg then -|dInt| else |dInt| := by
    dsimp only [dAbs, dNeg, dInt]
    by_cases hlt : m < cert.cIdx
    · simp only [Nat.blt_eq.mpr hlt, ite_true]; rw [nat_sub_eq, Nat.cast_sub hlt.le]
      have h1 : (m : ℝ) < (cert.cIdx : ℝ) := by exact_mod_cast hlt
      have heq : (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) = (m : ℝ) - (cert.cIdx : ℝ) := by push_cast; ring
      rw [heq, abs_of_neg (by linarith)]; exact ⟨by ring, by ring⟩
    · have hge : cert.cIdx ≤ m := Nat.le_of_not_lt hlt
      have hb : Nat.blt m cert.cIdx = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
      simp only [hb, Bool.false_eq_true, ite_false]; rw [nat_sub_eq, Nat.cast_sub hge]
      have h1 : (cert.cIdx : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
      have heq : (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) = (m : ℝ) - (cert.cIdx : ℝ) := by push_cast; ring
      rw [heq, abs_of_nonneg (by linarith)]; exact ⟨rfl, rfl⟩
  have hδMagR : (δMag96 : ℝ) / Q96R = |δR| := by
    dsimp only [δMag96, δR]; rw [nat_mul_eq, Nat.cast_mul, mul_div_right_comm, hh96R, hdAbsR.1, abs_mul,
      abs_of_nonneg (show 0 ≤ hR cert by unfold hR; positivity)]; ring
  have hδSign : δR = if dNeg then -|δR| else |δR| := by
    dsimp only [δR]; rw [abs_mul, abs_of_nonneg (show 0 ≤ hR cert by unfold hR; positivity)]
    conv_lhs => rw [hdAbsR.2]
    cases dNeg <;> simp
  have hzSign : zR = if dNeg then -|zR| else |zR| := by
    change δR * (duR cert / 2) = if dNeg then -|δR * (duR cert / 2)| else |δR * (duR cert / 2)|
    rw [abs_mul, abs_of_nonneg (show 0 ≤ duR cert / 2 by unfold duR; positivity)]
    conv_lhs => rw [hδSign]
    cases dNeg <;> simp
  have hdAbsLeMax : dAbs ≤ maxDeltaIdx := by
    dsimp only [dAbs, dNeg, maxDeltaIdx]
    by_cases hlt : m < cert.cIdx
    · simp only [Nat.blt_eq.mpr hlt, ite_true, nat_sub_eq]; omega
    · have hb : Nat.blt m cert.cIdx = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
      simp only [hb, Bool.false_eq_true, ite_false, nat_sub_eq]; omega
  have hδMagMax : δMag96 ≤ Nat.mul h96 maxDeltaIdx := by
    dsimp only [δMag96]; simp only [nat_mul_eq]; exact Nat.mul_le_mul_left _ hdAbsLeMax
  have hzMagErr : abs ((zMag48 : ℝ) / Q48R - |zR|) ≤ 1 / Q48R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul δMag96 halfDu96) 144
    have hpow : ((2 ^ 144 : Nat) : ℝ) * Q48R = Q96R * Q96R := by
      rw [Q48R_eq_pow48, Q96R_eq_pow96, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← pow_add]
    have hzAbs : |zR| = ((Nat.mul δMag96 halfDu96 : Nat) : ℝ) / (Q96R * Q96R) := by
      dsimp only [zR]; rw [abs_mul, abs_of_nonneg (show 0 ≤ duR cert / 2 by unfold duR; positivity), ← hδMagR, ← hhalfDuR,
        nat_mul_eq, Nat.cast_mul]; ring
    have heq : (zMag48 : ℝ) / Q48R - |zR| = ((zMag48 : ℝ) - ((Nat.mul δMag96 halfDu96 : Nat) : ℝ) / ((2 ^ 144 : Nat) : ℝ)) / Q48R := by
      rw [hzAbs, ← hpow, sub_div, div_div]
    rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hsh Q48R_pos.le
  have hmaxZ' : Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96) 144) 2 ≤ Nat.shiftRight Q48 1 := hmaxZ
  have hzMagLeN : zMag48 + 2 ≤ Q48 / 2 := by
    have hle : zMag48 ≤ Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96) 144 := by
      dsimp only [zMag48]; rw [nat_shiftRight_div, nat_shiftRight_div]
      exact Nat.div_le_div_right (Nat.mul_le_mul_right _ hδMagMax)
    have hq : Nat.shiftRight Q48 1 = Q48 / 2 := by rw [nat_shiftRight_div, pow_one]
    rw [hq, nat_add_eq] at hmaxZ'; omega
  have hzLeHalf : |zR| ≤ 1 / 2 := by
    have h1 := (abs_le.mp hzMagErr).1
    have h2 : ((zMag48 : ℝ) + 1) / Q48R ≤ 1 / 2 := by
      rw [div_le_div_iff₀ Q48R_pos zero_lt_two, one_mul, show (Q48R : ℝ) = (Q48 : ℝ) from rfl]
      exact_mod_cast (show (zMag48 + 1) * 2 ≤ Q48 by unfold Q48 at hzMagLeN ⊢; omega)
    rw [add_div] at h2; linarith
  have htM96R : (tM96 : ℝ) / Q96R = tR := by
    dsimp only [tM96]
    cases hd : dNeg
    · simp only [Bool.false_eq_true, ite_false, nat_add_eq, Nat.cast_add, add_div, htp.htcEq, hδMagR]
      have hδ := hδSign; simp only [hd, Bool.false_eq_true, ite_false] at hδ; rw [← hδ, htEq]
    · simp only [ite_true]
      have hδ := hδSign; simp only [hd, ite_true] at hδ
      have ht0 : 0 ≤ tR := by dsimp only [tR]; unfold gridPoint; positivity
      have hleN : δMag96 ≤ tp.tc96 := by
        have : (δMag96 : ℝ) / Q96R ≤ (tp.tc96 : ℝ) / Q96R := by rw [hδMagR, htp.htcEq]; linarith
        exact_mod_cast (div_le_div_iff_of_pos_right Q96R_pos).mp this
      rw [nat_sub_eq, Nat.cast_sub hleN, sub_div, htp.htcEq, hδMagR]; linarith
  have hmaxDeltaLe : Nat.mul h96 maxDeltaIdx ≤ 2 ^ 114 := by
    have hmulLe : Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96 < (2 ^ 47) * (2 ^ 144) := by
      have hq : Nat.shiftRight Q48 1 = 2 ^ 47 := by unfold Q48; decide
      rw [hq, nat_add_eq, nat_shiftRight_div] at hmaxZ'
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mp (by omega)
    have hmul2 : Nat.mul (Nat.mul h96 maxDeltaIdx) (2 ^ 77) < 2 ^ 114 * 2 ^ 77 := by
      have h1 : Nat.mul (Nat.mul h96 maxDeltaIdx) (2 ^ 77) ≤ Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96 := by
        simp only [nat_mul_eq]; exact Nat.mul_le_mul_left _ hHalfDuLb
      have h2 : (2 ^ 47 : Nat) * 2 ^ 144 = 2 ^ 114 * 2 ^ 77 := by decide
      rw [← h2]; exact lt_of_le_of_lt h1 hmulLe
    simp only [nat_mul_eq] at hmul2; exact (Nat.lt_of_mul_lt_mul_right hmul2).le
  have htayBound : 2 * ‖BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1) -
      expI (-zR - betaR * dInt ^ 2) * sumTarget‖ ≤ (taylorRad48 : ℝ) / Q48R := by
    have hhalf : ‖BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1) -
        expI (-zR - betaR * dInt ^ 2) * sumTarget‖ ≤ (taylorRad48 : ℝ) / (2 * Q48R) := by
      rw [headSumC_eq_sum_dirTerm, ← sum_bins_eq_Icc_v53 hBinsPart]
      have hsumTargetEq : expI (-zR - betaR * dInt ^ 2) * sumTarget =
          ∑ k ∈ range cert.K, ∑ n ∈ bins k,
            dirTerm tcR n * expI (-δR * (duR cert / 2 + (k : ℝ) * duR cert)) *
              ∑ r ∈ range 7, (-Complex.I * ((δR * (Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ) := by
        dsimp only [sumTarget]; rw [Finset.mul_sum]
        have hstep1 : ∀ r ∈ range 7,
            expI (-zR - betaR * dInt ^ 2) * (((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) *
              (expI (betaR * dInt ^ 2) * ∑ k ∈ range cert.K, expI (-dInt * (k : ℝ) * (duR cert * hR cert)) *
                binTarget tcR (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r)) =
            ∑ k ∈ range cert.K, ∑ n ∈ bins k,
              dirTerm tcR n * expI (-δR * (duR cert / 2 + (k : ℝ) * duR cert)) *
                ((-Complex.I * ((δR * (Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ)) := by
          intro r _
          have hcancel : expI (-zR - betaR * dInt ^ 2) * expI (betaR * dInt ^ 2) = expI (-zR) := by
            rw [← expI_add]; exact congrArg expI (by ring)
          rw [show expI (-zR - betaR * dInt ^ 2) * (((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) *
              (expI (betaR * dInt ^ 2) * ∑ k ∈ range cert.K, expI (-dInt * (k : ℝ) * (duR cert * hR cert)) *
                binTarget tcR (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r)) =
              (expI (-zR - betaR * dInt ^ 2) * expI (betaR * dInt ^ 2)) *
                ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) *
                ∑ k ∈ range cert.K, expI (-dInt * (k : ℝ) * (duR cert * hR cert)) *
                  binTarget tcR (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r by ring,
            hcancel, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold binTarget; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          have hhdPosR : (duR cert / 2 : ℝ) ≠ 0 := by
            rw [← hhalfDuR]
            exact (div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hHalfDuLb)) Q96R_pos).ne'
          have hphase : expI (-zR) * expI (-dInt * (k : ℝ) * (duR cert * hR cert)) =
              expI (-δR * (duR cert / 2 + (k : ℝ) * duR cert)) := by
            rw [← expI_add]; exact congrArg expI (by dsimp only [zR, δR]; ring)
          have hpow : (-Complex.I * (zR : ℂ)) ^ r * (((Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) / (duR cert / 2) : ℝ) : ℂ) ^ r =
              (-Complex.I * ((δR * (Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) : ℝ) : ℂ)) ^ r := by
            rw [← mul_pow]; refine congrArg (· ^ r) ?_
            rw [mul_assoc, ← Complex.ofReal_mul]
            refine congrArg (-Complex.I * ·) (congrArg Complex.ofReal ?_)
            dsimp only [zR]; rw [mul_assoc, mul_div_cancel₀ _ hhdPosR]
          calc expI (-zR) * ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) *
                (expI (-dInt * (k : ℝ) * (duR cert * hR cert)) *
                  (dirTerm tcR n * (((Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) / (duR cert / 2) : ℝ) : ℂ) ^ r))
              = dirTerm tcR n * (expI (-zR) * expI (-dInt * (k : ℝ) * (duR cert * hR cert))) *
                  (((-Complex.I * (zR : ℂ)) ^ r * (((Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) / (duR cert / 2) : ℝ) : ℂ) ^ r) /
                    (Nat.factorial r : ℂ)) := by ring
            _ = _ := by rw [hphase, hpow]
        rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
      rw [hsumTargetEq, ← Finset.sum_sub_distrib]
      have htermB : ∀ k ∈ range cert.K,
          ‖∑ n ∈ bins k, dirTerm tR n - ∑ n ∈ bins k,
            dirTerm tcR n * expI (-δR * (duR cert / 2 + (k : ℝ) * duR cert)) *
              ∑ r ∈ range 7, (-Complex.I * ((δR * (Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ)‖ ≤
          ∑ n ∈ bins k, (1 / Real.sqrt n) * (((maxGapZ48 : ℝ) / Q48R) ^ 7 / (Nat.factorial 7 : ℝ)) := by
        intro k hk; have hkLt := Finset.mem_range.mp hk
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        have hnB := hBinsPart.1 k hkLt n hn
        set uk := duR cert / 2 + (k : ℝ) * duR cert
        set ξ := Real.log n - uk
        have hdirSplit : dirTerm tR n = dirTerm tcR n * expI (-δR * uk) * expI (-δR * ξ) := by
          unfold dirTerm; rw [htEq, mul_assoc, mul_assoc, ← expI_add, ← expI_add]
          exact congrArg (((1 / Real.sqrt n : ℝ) : ℂ) * ·) (congrArg expI (by dsimp only [ξ]; ring))
        rw [hdirSplit, ← mul_sub, norm_mul, norm_mul, norm_dirTerm tcR hnB.1, norm_expI, mul_one]
        have hargLe : |δR * ξ| ≤ (maxGapZ48 : ℝ) / Q48R := by
          rw [abs_mul]
          have hδLe : |δR| ≤ ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) / Q96R := by
            rw [← hδMagR]; exact div_le_div_of_nonneg_right (by exact_mod_cast hδMagMax) Q96R_pos.le
          have hδ18 : |δR| ≤ ((2 ^ 114 : Nat) : ℝ) / Q96R :=
            hδLe.trans (div_le_div_of_nonneg_right (by exact_mod_cast hmaxDeltaLe) Q96R_pos.le)
          have hA : |δR| * ((maxGap96 : ℝ) / Q96R) ≤
              (((Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) maxGap96) 144 : Nat) : ℝ) + 1) / Q48R := by
            have hsh := (nat_shiftRight_bounds (Nat.mul (Nat.mul h96 maxDeltaIdx) maxGap96) 144).2
            have hpow : ((2 ^ 144 : Nat) : ℝ) * Q48R = Q96R * Q96R := by
              rw [Q48R_eq_pow48, Q96R_eq_pow96, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← pow_add]
            have h1 : |δR| * ((maxGap96 : ℝ) / Q96R) ≤ ((Nat.mul (Nat.mul h96 maxDeltaIdx) maxGap96 : Nat) : ℝ) / (Q96R * Q96R) := by
              rw [nat_mul_eq, Nat.cast_mul, mul_div_mul_comm]
              exact mul_le_mul_of_nonneg_right hδLe (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le)
            rw [← hpow, ← div_div] at h1; exact h1.trans (div_le_div_of_nonneg_right hsh.le Q48R_pos.le)
          have hB : |δR| * (64 * ((n - 1 : Nat) : ℝ) / Q96R) ≤ 1 / Q48R := by
            have hnR : ((n - 1 : Nat) : ℝ) ≤ 80000 := by exact_mod_cast (show n - 1 ≤ 80000 by clear * - hnB hνLe; omega)
            calc |δR| * (64 * ((n - 1 : Nat) : ℝ) / Q96R)
                ≤ (((2 ^ 114 : Nat) : ℝ) / Q96R) * (64 * 80000 / Q96R) :=
                  mul_le_mul hδ18 (div_le_div_of_nonneg_right (by linarith) Q96R_pos.le)
                    (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) Q96R_pos.le)
                    (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le)
              _ = (((2 : ℝ) ^ 18) * (64 * 80000)) / Q96R := by
                  rw [Q96R_eq_pow96, Nat.cast_pow, Nat.cast_ofNat, show (114 : Nat) = 18 + 96 by rfl, pow_add,
                    mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]; ring
              _ ≤ 1 / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
          have hsum : |δR| * |ξ| ≤ |δR| * ((maxGap96 : ℝ) / Q96R) + |δR| * (64 * ((n - 1 : Nat) : ℝ) / Q96R) := by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hBinsGap k hkLt n hn) (abs_nonneg _)
          have hmgEq : (maxGapZ48 : ℝ) / Q48R =
              (((Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) maxGap96) 144 : Nat) : ℝ) + 1) / Q48R + 1 / Q48R := by
            dsimp only [maxGapZ48]; rw [nat_add_eq, Nat.cast_add, Nat.cast_ofNat]; ring
          linarith
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hrew : expI (-δR * ξ) = Complex.exp (-Complex.I * ((δR * ξ : ℝ) : ℂ)) := by
          unfold expI; exact congrArg Complex.exp (by push_cast; ring)
        rw [hrew]
        exact (exp_neg_I_taylor_bound 7 (δR * ξ)).trans
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hargLe 7) (Nat.cast_nonneg _))
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum htermB).trans ?_)
      rw [sum_bins_eq_Icc_v53 hBinsPart, ← Finset.sum_mul]
      have hsumSq : ∑ n ∈ Finset.Icc 1 cert.ν, (1 : ℝ) / Real.sqrt n ≤ 2 * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) := by
        have hlt : cert.ν < (Nat.sqrt cert.ν + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt cert.ν
        have hR : (cert.ν : ℝ) ≤ (((Nat.sqrt cert.ν + 1 : Nat) : ℝ)) ^ 2 := by exact_mod_cast hlt.le
        have h2 : Real.sqrt cert.ν ≤ ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) := by
          rw [nat_add_eq]; exact (Real.sqrt_le_sqrt hR).trans (by rw [Real.sqrt_sq (Nat.cast_nonneg _)])
        linarith [sum_inv_sqrt_le cert.ν]
      have hzPow : ((maxGapZ48 : ℝ) / Q48R) ^ 7 ≤ (zPow48Hi maxGapZ48 7 Q48 : ℝ) / Q48R := by
        simpa only [one_mul] using zPow48Hi_ge maxGapZ48 7 Q48 1 ((maxGapZ48 : ℝ) / Q48R)
          (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) le_rfl (by norm_num) (by rw [show (Q48 : ℝ) / Q48R = 1 from div_self Q48R_pos.ne'])
      calc (∑ n ∈ Finset.Icc 1 cert.ν, (1 : ℝ) / Real.sqrt n) * (((maxGapZ48 : ℝ) / Q48R) ^ 7 / (Nat.factorial 7 : ℝ))
          ≤ (2 * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ)) * (((zPow48Hi maxGapZ48 7 Q48 : ℝ) / Q48R) / (Nat.factorial 7 : ℝ)) :=
            mul_le_mul hsumSq (div_le_div_of_nonneg_right hzPow (Nat.cast_nonneg _))
              (div_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) _) (Nat.cast_nonneg _))
              (mul_nonneg zero_le_two (Nat.cast_nonneg _))
        _ = ((4 * (Nat.add (Nat.sqrt cert.ν) 1 : ℝ) * (zPow48Hi maxGapZ48 7 Q48 : ℝ)) / ((5040 : Nat) : ℝ)) / (2 * Q48R) := by
            rw [show Nat.factorial 7 = 5040 by decide]; ring
        _ ≤ (taylorRad48 : ℝ) / (2 * Q48R) := by
            refine div_le_div_of_nonneg_right ?_ (mul_nonneg zero_le_two Q48R_pos.le)
            set numTay := Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) (zPow48Hi maxGapZ48 7 Q48)
            have hd := (abs_le.mp (abs_nat_div_sub_le numTay 5040 (by decide))).1
            have hnum : (numTay : ℝ) = 4 * (Nat.add (Nat.sqrt cert.ν) 1 : ℝ) * (zPow48Hi maxGapZ48 7 Q48 : ℝ) := by
              dsimp only [numTay]; simp only [nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat]
            have htay2 : taylorRad48 = numTay / 5040 + 4 := rfl
            rw [← hnum, htay2, Nat.cast_add, show ((4 : Nat) : ℝ) = 4 from Nat.cast_ofNat]; linarith only [hd]
    linarith [mul_le_mul_of_nonneg_left hhalf (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * ((taylorRad48 : ℝ) / (2 * Q48R)) = (taylorRad48 : ℝ) / Q48R by ring]
  have hsieveBound : 3.3 * ∑ k ∈ range cert.K, binSieveErr tcR (bins k) ≤ (sieveErr48 : ℝ) / Q48R := by
    have hsum : ∑ k ∈ range cert.K, binSieveErr tcR (bins k) =
        ∑ n ∈ Finset.Icc 1 cert.ν, (920 / Q48R + 130 * (tcR + 1) * Real.sqrt n / Q96R) := by
      unfold binSieveErr; exact sum_bins_eq_Icc_v53 hBinsPart _
    rw [hsum]
    have hsqNu : ∀ n ∈ Finset.Icc 1 cert.ν, Real.sqrt n ≤ ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) := fun n hn => by
      have hnLe : (n : ℝ) ≤ (cert.ν : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      have hlt : cert.ν < (Nat.sqrt cert.ν + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt cert.ν
      have hR : (cert.ν : ℝ) ≤ (((Nat.sqrt cert.ν + 1 : Nat) : ℝ)) ^ 2 := by exact_mod_cast hlt.le
      rw [nat_add_eq]; exact (Real.sqrt_le_sqrt (hnLe.trans hR)).trans (by rw [Real.sqrt_sq (Nat.cast_nonneg _)])
    have htcGe100 : 100 ≤ tcR := htp.ht0Ge100.trans (gridPoint_mono cert (Nat.zero_le _))
    have htcInt : tcR < (tcInt : ℝ) + 1 ∧ (tcInt : ℝ) ≤ tcR := by
      have hb := nat_shiftRight_bounds (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift
      have htcD : tcR = ((Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum) : Nat) : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ) := by
        dsimp only [tcR]; unfold tCenter gridPoint; simp only [nat_add_eq, nat_mul_eq]
      rw [htcD]; exact ⟨hb.2, hb.1⟩
    have htc1 : tcR + 1 ≤ 1.03 * (tcInt : ℝ) := by linarith
    have htermLe : ∑ n ∈ Finset.Icc 1 cert.ν, (920 / Q48R + 130 * (tcR + 1) * Real.sqrt n / Q96R) ≤
        (cert.ν : ℝ) * (920 / Q48R) + (cert.ν : ℝ) * (130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R) := by
      calc _ ≤ ∑ _n ∈ Finset.Icc 1 cert.ν, (920 / Q48R + 130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R) :=
            Finset.sum_le_sum fun n hn => add_le_add le_rfl (div_le_div_of_nonneg_right
              (mul_le_mul (by linarith) (hsqNu n hn) (Real.sqrt_nonneg _) (by positivity)) Q96R_pos.le)
        _ = (cert.ν : ℝ) * (920 / Q48R + 130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ = _ := by ring
    have h1 : 3.3 * ((cert.ν : ℝ) * (920 / Q48R)) ≤ ((Nat.mul cert.ν (Nat.shiftLeft 1 12) : Nat) : ℝ) / Q48R := by
      rw [nat_mul_eq, nat_shiftLeft_mul, one_mul, Nat.cast_mul, mul_div_assoc,
        show (3.3 : ℝ) * ((cert.ν : ℝ) * (920 / Q48R)) = (cert.ν : ℝ) * (3036 / Q48R) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le) (Nat.cast_nonneg _)
    have h2 : 3.3 * ((cert.ν : ℝ) * (130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R)) ≤
        ((Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38 : Nat) : ℝ) / Q48R + 1 / Q48R := by
      have hsh := (nat_shiftRight_bounds (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38).2
      have hpow : ((2 ^ 38 : Nat) : ℝ) * Q48R * 1024 = Q96R := by
        rw [Q48R_eq_pow48, Q96R_eq_pow96, Nat.cast_pow, Nat.cast_ofNat, show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num, ← pow_add, ← pow_add]
      have hle : 3.3 * ((cert.ν : ℝ) * (130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R)) ≤
          ((Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1) : Nat) : ℝ) / ((2 ^ 38 : Nat) : ℝ) / Q48R := by
        rw [div_div, show ((2 ^ 38 : Nat) : ℝ) * Q48R = Q96R / 1024 by linarith, div_div_eq_mul_div,
          nat_mul_eq, nat_mul_eq, Nat.cast_mul, Nat.cast_mul,
          show 3.3 * ((cert.ν : ℝ) * (130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R)) =
            441.87 * ((tcInt : ℝ) * (cert.ν : ℝ) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ)) / Q96R by ring]
        refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
        have hnn : 0 ≤ (tcInt : ℝ) * (cert.ν : ℝ) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) := by positivity
        linarith
      have hshD := div_le_div_of_nonneg_right hsh.le Q48R_pos.le; rw [add_div] at hshD; linarith
    dsimp only [sieveErr48]; simp only [nat_add_eq, Nat.cast_add, add_div, Nat.cast_ofNat]
    have h4096 : (1 : ℝ) / Q48R ≤ 4096 / Q48R := div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    linarith only [htermLe, h1, h2, h4096]
  exact ⟨hzLeHalf, by omega, hzMagErr, hzSign, htM96R, htayBound, hsieveBound⟩

/-- Soundness of `checkOneSampleFallback` for a single valid sample `m < cert.M`. -/
private theorem checkOneSampleFallback_sound {cert : OSWindowCert} {tp : WindowThetaPlan}
    {qp : WindowPhaseQuadPlan} {tNegQuarterHi48 baseErr48 errRS0_48 d m : Nat}
    {dec132 : Chunks7} {wantNeg : Bool} {bins : Nat → Finset Nat}
    {maxL1 maxConvErr48 : Nat} {c : Nat → ℂ}
    (hm : m < cert.M) (hShift : cert.tShift ≤ 80) (hduShift : cert.duShift ≤ 80)
    (hcIdx : cert.cIdx < cert.M) (hνLe : cert.ν ≤ 80000)
    (hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
    (htp : ThetaPlanValid cert tp) (hqpTc : qp.tc96 = tp.tc96)
    (hqpM :
      let dNeg := Nat.blt m cert.cIdx
      let dAbs := if dNeg then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx
      let lin := Nat.mul qp.c1T96 dAbs
      let quad := Nat.mul qp.c2T96 (Nat.mul dAbs dAbs)
      let turns96 :=
        if dNeg then Nat.land (Nat.sub qp.c0TBias (Nat.add lin quad)) MASK96
        else Nat.land (Nat.sub (Nat.add qp.c0TBias lin) quad) MASK96
      let dInt : ℝ := (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ)
      let halfAlpha96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      let φEx : ℝ := riemannSiegelThetaApproximant 2 0 (gridPoint cert m) -
        (dInt * hR cert) * (duR cert / 2) - ((halfAlpha96 : ℝ) / Q96R) * dInt ^ 2
      turns96 < 2 ^ 96 ∧
      ∃ k : ℤ, |2 * Real.pi * ((turns96 : ℝ) / Q96R) - (φEx - 2 * Real.pi * (k : ℝ))| ≤
        (qp.phaseErr48 : ℝ) / Q48R)
    (hRS :
      let tR := gridPoint cert m
      let T := tR / (2 * Real.pi)
      16 ≤ T ∧ ⌊Real.sqrt T⌋₊ = cert.ν ∧
      T ^ (-(1 / 4) : ℝ) ≤ (tNegQuarterHi48 : ℝ) / Q48R ∧
      hardyZErrorBoundRS₀ tR ≤ (errRS0_48 : ℝ) / Q48R)
    (hBinsPart :
      (∀ k < cert.K, ∀ n ∈ bins k, 1 ≤ n ∧ n ≤ cert.ν) ∧
      (∀ k1 < cert.K, ∀ k2 < cert.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
      (∀ n, 1 ≤ n → n ≤ cert.ν → ∃ k < cert.K, n ∈ bins k))
    (hBinsGap : ∀ k < cert.K, ∀ n ∈ bins k,
      |Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)| ≤
        ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((n - 1 : Nat) : ℝ) / Q96R)
    (hmaxL1 : maxL1 ≤ Nat.shiftLeft 1000 30)
    (hmaxZ : Nat.add (Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
        (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)))
        (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)) 144) 2 ≤ Nat.shiftRight Q48 1)
    (hBaseEq :
      let h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
      let maxGap96 := Nat.shiftLeft cert.maxGap80 16
      let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
      let maxGapZ48 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) maxGap96) 144) 2
      let taylorRad48 := Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) (zPow48Hi maxGapZ48 7 Q48)) 5040) 4
      let tcInt := Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift
      let sieveErr48 := Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
        (Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096
      baseErr48 = Nat.add (Nat.add (Nat.add taylorRad48 (Nat.mul 6 maxConvErr48)) sieveErr48) 256)
    (hConvGe : 524288 ≤ maxConvErr48)
    (hcEq : ∀ r < 7,
      (c r).re = (((getSlot 132 (2 * d) (chunks7Get dec132 r) : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R ∧
      (c r).im = (((getSlot 132 (2 * d + 1) (chunks7Get dec132 r) : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R)
    (hcSpec : ∀ r < 7,
      let halfAlpha96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      let betaR := (halfAlpha96 : ℝ) / Q96R
      let target := expI (betaR * (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) ^ 2) *
        ∑ k ∈ range cert.K, expI (-(((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) * (k : ℝ) * (duR cert * hR cert)) *
          binTarget (tCenter cert) (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r
      ‖c r - target‖ ≤ (maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range cert.K, binSieveErr (tCenter cert) (bins k) ∧
      ‖c r‖ ≤ 1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R)
    (hCheck : checkOneSampleFallback cert.cIdx cert.ν qp
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
      (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
      tNegQuarterHi48 baseErr48 errRS0_48 (Nat.mul d KRON_SLOT) dec132 wantNeg m = true) :
    if wantNeg then Zeta.hardyZ (gridPoint cert m) < 0 else 0 < Zeta.hardyZ (gridPoint cert m) := by
  let h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
  let du96 := Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)
  let halfDu96 := Nat.shiftRight du96 1
  let halfAlpha96 := Nat.shiftRight (Nat.shiftRight (Nat.mul du96 h96) 96) 1
  let dNeg := Nat.blt m cert.cIdx
  let dAbs := if dNeg then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx
  let δMag96 := Nat.mul h96 dAbs
  let zMag48 := Nat.shiftRight (Nat.mul δMag96 halfDu96) 144
  let rawC := combineDecoded7_132 (Nat.mul d KRON_SLOT) dNeg zMag48 dec132
  let cs := evalPhaseCosSinV5 qp dNeg dAbs
  let re1 := n48Sub (n48Mul cs.re rawC.re) (n48Mul cs.im rawC.im)
  let msN48 := n48Add re1 re1
  let msNeg := Nat.blt msN48 B48
  let msAbs := if msNeg then Nat.sub B48 msN48 else Nat.sub msN48 B48
  let rAbs := if Nat.blt rawC.re B48 then Nat.sub B48 rawC.re else Nat.sub rawC.re B48
  let iAbs := if Nat.blt rawC.im B48 then Nat.sub B48 rawC.im else Nat.sub rawC.im B48
  let amp48 := Nat.add (Nat.add rAbs iAbs) Q48
  let phaseMulErr48 := Nat.add (Nat.shiftRight (Nat.mul amp48 (Nat.add qp.phaseErr48 256)) 47) 16
  let mainErr48 := Nat.add baseErr48 phaseMulErr48
  let lazyBound := Nat.add (Nat.add mainErr48 (Nat.mul 3 tNegQuarterHi48)) errRS0_48
  let tM96 := if dNeg then Nat.sub qp.tc96 δMag96 else Nat.add qp.tc96 δMag96
  let T96 := Nat.shiftRight (Nat.mul tM96 invTwoPi96N) 96
  let T48 := Nat.shiftRight T96 48
  let s48 := Nat.sqrt (Nat.shiftLeft T48 48)
  let q48 := Nat.sqrt (Nat.shiftLeft s48 48)
  let invQ48 := Nat.div (Nat.shiftLeft 1 96) q48
  let s96 := Nat.sqrt (Nat.shiftLeft T96 96)
  let p96 := Nat.sub s96 (Nat.shiftLeft cert.ν 96)
  have ⟨hampLe, hBranch⟩ := checkOneSampleFallback_destruct_eq
    (dNeg := dNeg) (dAbs := dAbs) (δMag96 := δMag96) (zMag48 := zMag48)
    (rawC := rawC) (cs := cs) (re1 := re1) (msN48 := msN48) (msNeg := msNeg) (msAbs := msAbs)
    (rAbs := rAbs) (iAbs := iAbs) (amp48 := amp48) (phaseMulErr48 := phaseMulErr48)
    (mainErr48 := mainErr48) (lazyBound := lazyBound) (tM96 := tM96) (T96 := T96)
    (T48 := T48) (s48 := s48) (q48 := q48) (invQ48 := invQ48) (s96 := s96) (p96 := p96)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hCheck
  let turns96 := if dNeg then Nat.land (Nat.sub qp.c0TBias (Nat.add (Nat.mul qp.c1T96 dAbs) (Nat.mul qp.c2T96 (Nat.mul dAbs dAbs)))) MASK96
                 else Nat.land (Nat.sub (Nat.add qp.c0TBias (Nat.mul qp.c1T96 dAbs)) (Nat.mul qp.c2T96 (Nat.mul dAbs dAbs))) MASK96
  have hcsDef : cs = cosSinTurns48 turns96 := rfl
  have ⟨hzLeHalf, hzMagLe, hzMagErr, hzSign, htM96R', htayBound, hsieveBound⟩ :=
    taylor_headSum_bound_v53 hm hShift hduShift hcIdx hνLe hHalfDuLb htp hBinsPart hBinsGap hmaxZ
  have htM96R : (tM96 : ℝ) / Q96R = gridPoint cert m := by dsimp only [tM96]; rw [hqpTc]; exact htM96R'
  let tR : ℝ := gridPoint cert m
  let dInt : ℝ := (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ)
  let zR : ℝ := (dInt * hR cert) * (duR cert / 2)
  let betaR : ℝ := (halfAlpha96 : ℝ) / Q96R
  let targets : Nat → ℂ := fun r => expI (betaR * dInt ^ 2) *
    ∑ k ∈ range cert.K, expI (-dInt * (k : ℝ) * (duR cert * hR cert)) *
      binTarget (tCenter cert) (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r
  let sumTarget : ℂ := ∑ r ∈ range 7, ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * targets r
  have hc1011 : ∀ r < 7, ‖c r‖ ≤ 1011 := fun r hr => by
    have hL : (maxL1 : ℝ) / Q30R ≤ 1000 := by
      rw [div_le_iff₀ Q30R_pos]; unfold Q30R
      have h1 : maxL1 ≤ 1000 * 2 ^ 30 := by simpa [nat_shiftLeft_mul] using hmaxL1
      exact_mod_cast h1
    have hq2 : (2 : ℝ) / Q48R ≤ 1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    linarith only [(hcSpec r hr).2, hL, hq2]
  have hcombErr := combineDecoded7_132_spec hzSign hzLeHalf hzMagErr hzMagLe hc1011 hcEq
  have hpolyErr : ‖(∑ r ∈ range 7, ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c r) - sumTarget‖ ≤
      1.65 * ((maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range cert.K, binSieveErr (tCenter cert) (bins k)) := by
    dsimp only [sumTarget]; rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have ht : ∀ r ∈ range 7, ‖((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c r -
        ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * targets r‖ ≤
        ((1 / 2 : ℝ) ^ r / (Nat.factorial r : ℝ)) * ((maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range cert.K, binSieveErr (tCenter cert) (bins k)) := by
      intro r hr; rw [← mul_sub, norm_mul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hzLeHalf r) (Nat.cast_nonneg _))
        (hcSpec r (Finset.mem_range.mp hr)).1 (norm_nonneg _) (by positivity)
    calc _ ≤ (∑ r ∈ range 7, (1 / 2 : ℝ) ^ r / (Nat.factorial r : ℝ)) *
          ((maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range cert.K, binSieveErr (tCenter cert) (bins k)) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum ht
      _ ≤ 1.65 * ((maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range cert.K, binSieveErr (tCenter cert) (bins k)) := by
          refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) (Finset.sum_nonneg fun k _ => by unfold binSieveErr; exact Finset.sum_nonneg fun n _ => add_nonneg (div_nonneg (by norm_num) Q48R_pos.le) (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [show 0 ≤ tCenter cert by unfold tCenter gridPoint; positivity])) (Real.sqrt_nonneg _)) Q96R_pos.le)))
          simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have hbaseBound : 2 * ‖cn48Val rawC - sumTarget‖ +
      2 * ‖BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1) - expI (-zR - betaR * dInt ^ 2) * sumTarget‖ ≤
      (baseErr48 : ℝ) / Q48R := by
    have hrawErr : ‖cn48Val rawC - sumTarget‖ ≤ 30000 / Q48R +
        1.65 * ((maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range cert.K, binSieveErr (tCenter cert) (bins k)) :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hcombErr hpolyErr)
    have hslack : 60000 / Q48R ≤ 2.7 * ((maxConvErr48 : ℝ) / Q48R) := by
      have hconvR : (524288 : ℝ) ≤ (maxConvErr48 : ℝ) := by exact_mod_cast hConvGe
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith only [hconvR]) Q48R_pos.le
    let maxGap96 := Nat.shiftLeft cert.maxGap80 16
    let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
    let maxGapZ48 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) maxGap96) 144) 2
    let taylorRad48 := Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) (zPow48Hi maxGapZ48 7 Q48)) 5040) 4
    let tcInt := Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift
    let sieveErr48 := Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
      (Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096
    have htayB : 2 * ‖BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1) - expI (-zR - betaR * dInt ^ 2) * sumTarget‖ ≤
        (taylorRad48 : ℝ) / Q48R := htayBound
    have hsieveB : 3.3 * ∑ k ∈ range cert.K, binSieveErr (tCenter cert) (bins k) ≤ (sieveErr48 : ℝ) / Q48R := hsieveBound
    have hbaseSplit : (baseErr48 : ℝ) / Q48R = (taylorRad48 : ℝ) / Q48R + 6 * ((maxConvErr48 : ℝ) / Q48R) +
        (sieveErr48 : ℝ) / Q48R + 256 / Q48R := by
      have hbN : baseErr48 = taylorRad48 + 6 * maxConvErr48 + sieveErr48 + 256 := hBaseEq
      rw [hbN, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
        show ((6 : Nat) : ℝ) = 6 from Nat.cast_ofNat, show ((256 : Nat) : ℝ) = 256 from Nat.cast_ofNat]
      ring
    rw [hbaseSplit]
    have h256 : (0 : ℝ) ≤ 256 / Q48R := div_nonneg (by norm_num) Q48R_pos.le
    linarith only [hrawErr, hslack, htayB, hsieveB, h256]
  -- Phase error for `cosSinTurns48 turns96` vs `φEx`:
  let φEx : ℝ := riemannSiegelThetaApproximant 2 0 tR - zR - betaR * dInt ^ 2
  have hcsSpec : |n48Val cs.re - Real.cos (2 * Real.pi * ((turns96 : ℝ) / Q96R))| ≤ 96 / Q48R ∧
      |n48Val cs.im - Real.sin (2 * Real.pi * ((turns96 : ℝ) / Q96R))| ≤ 96 / Q48R := by
    rw [hcsDef]; exact cosSinTurns48_spec (turns96 := turns96) hqpM.1
  obtain ⟨kInt, hkErr⟩ := hqpM.2
  have hcsExRe : |n48Val cs.re - Real.cos φEx| ≤ ((qp.phaseErr48 : ℝ) + 256) / Q48R := by
    have hper : Real.cos (φEx - 2 * Real.pi * (kInt : ℝ)) = Real.cos φEx := by
      rw [sub_eq_add_neg, show -(2 * Real.pi * (kInt : ℝ)) = ((-kInt : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
      exact Real.cos_add_int_mul_two_pi φEx (-kInt)
    have h1 := (Real.abs_cos_sub_cos_le (2 * Real.pi * ((turns96 : ℝ) / Q96R)) (φEx - 2 * Real.pi * (kInt : ℝ))).trans hkErr
    rw [hper] at h1
    have htri := abs_sub_le (n48Val cs.re) (Real.cos (2 * Real.pi * ((turns96 : ℝ) / Q96R))) (Real.cos φEx)
    have h96 : (96 : ℝ) / Q48R ≤ 256 / Q48R := div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    rw [add_div]; linarith only [htri, h1, hcsSpec.1, h96]
  have hcsExIm : |n48Val cs.im - Real.sin φEx| ≤ ((qp.phaseErr48 : ℝ) + 256) / Q48R := by
    have hper : Real.sin (φEx - 2 * Real.pi * (kInt : ℝ)) = Real.sin φEx := by
      rw [sub_eq_add_neg, show -(2 * Real.pi * (kInt : ℝ)) = ((-kInt : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
      exact Real.sin_add_int_mul_two_pi φEx (-kInt)
    have h1 := (Real.abs_sin_sub_sin_le (2 * Real.pi * ((turns96 : ℝ) / Q96R)) (φEx - 2 * Real.pi * (kInt : ℝ))).trans hkErr
    rw [hper] at h1
    have htri := abs_sub_le (n48Val cs.im) (Real.sin (2 * Real.pi * ((turns96 : ℝ) / Q96R))) (Real.sin φEx)
    have h96 : (96 : ℝ) / Q48R ≤ 256 / Q48R := div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    rw [add_div]; linarith only [htri, h1, hcsSpec.2, h96]
  have hcsB : |n48Val cs.re| ≤ 1.01 ∧ |n48Val cs.im| ≤ 1.01 := by
    have hq : (96 : ℝ) / Q48R ≤ 0.01 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    exact ⟨by linarith only [abs_sub_abs_le_abs_sub (n48Val cs.re) (Real.cos (2 * Real.pi * ((turns96 : ℝ) / Q96R))), Real.abs_cos_le_one (2 * Real.pi * ((turns96 : ℝ) / Q96R)), hcsSpec.1, hq],
           by linarith only [abs_sub_abs_le_abs_sub (n48Val cs.im) (Real.sin (2 * Real.pi * ((turns96 : ℝ) / Q96R))), Real.abs_sin_le_one (2 * Real.pi * ((turns96 : ℝ) / Q96R)), hcsSpec.2, hq]⟩
  have hrAbsEq : |n48Val rawC.re| = (rAbs : ℝ) / Q48R := n48Val_abs_eq_v53 rawC.re
  have hiAbsEq : |n48Val rawC.im| = (iAbs : ℝ) / Q48R := n48Val_abs_eq_v53 rawC.im
  have hrLe1024 : |n48Val rawC.re| ≤ 1024 := by
    rw [hrAbsEq, div_le_iff₀ Q48R_pos]; unfold Q48R Q48
    exact_mod_cast (show rAbs ≤ 1024 * 2 ^ 48 by
      have h : rAbs + iAbs + Q48 ≤ 1024 * Q48 := by simpa only [amp48, nat_add_eq] using hampLe
      unfold Q48 at h; omega)
  have hiLe1024 : |n48Val rawC.im| ≤ 1024 := by
    rw [hiAbsEq, div_le_iff₀ Q48R_pos]; unfold Q48R Q48
    exact_mod_cast (show iAbs ≤ 1024 * 2 ^ 48 by
      have h : rAbs + iAbs + Q48 ≤ 1024 * Q48 := by simpa only [amp48, nat_add_eq] using hampLe
      unfold Q48 at h; omega)
  have hm1 := n48Mul_approx (n48Mul_noUnder_of_abs (x := cs.re) (y := rawC.re) ((mul_le_mul hcsB.1 hrLe1024 (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have hm2 := n48Mul_approx (n48Mul_noUnder_of_abs (x := cs.im) (y := rawC.im) ((mul_le_mul hcsB.2 hiLe1024 (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have hre1Eq : n48Val re1 = n48Val (n48Mul cs.re rawC.re) - n48Val (n48Mul cs.im rawC.im) := by
    have hq1 : (1 : ℝ) / Q48R ≤ 1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    have hp1 : |n48Val (n48Mul cs.re rawC.re)| ≤ 1036 := by
      have hmul := mul_le_mul hcsB.1 hrLe1024 (abs_nonneg _) (by norm_num); rw [← abs_mul] at hmul
      linarith only [abs_sub_abs_le_abs_sub (n48Val (n48Mul cs.re rawC.re)) (n48Val cs.re * n48Val rawC.re), hm1, hmul, hq1]
    have hp2 : |n48Val (n48Mul cs.im rawC.im)| ≤ 1036 := by
      have hmul := mul_le_mul hcsB.2 hiLe1024 (abs_nonneg _) (by norm_num); rw [← abs_mul] at hmul
      linarith only [abs_sub_abs_le_abs_sub (n48Val (n48Mul cs.im rawC.im)) (n48Val cs.im * n48Val rawC.im), hm2, hmul, hq1]
    exact n48Sub_val_of_abs_3000_v53 (by linarith only [hp1]) (by linarith only [hp2])
  have hre1Abs : |n48Val re1| ≤ 1038 := by
    have hq1 : (1 : ℝ) / Q48R ≤ 1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    have h1 : |n48Val cs.re * n48Val rawC.re - n48Val cs.im * n48Val rawC.im| ≤ 1035 := by
      have hsum : |n48Val rawC.re| + |n48Val rawC.im| ≤ 1024 := by
        rw [hrAbsEq, hiAbsEq, ← add_div, div_le_iff₀ Q48R_pos]; unfold Q48R Q48
        exact_mod_cast (show rAbs + iAbs ≤ 1024 * 2 ^ 48 by
          have h : rAbs + iAbs + Q48 ≤ 1024 * Q48 := by simpa only [amp48, nat_add_eq] using hampLe
          unfold Q48 at h; omega)
      have hA : |n48Val cs.re * n48Val rawC.re| ≤ 1.01 * |n48Val rawC.re| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hcsB.1 (abs_nonneg _)
      have hB : |n48Val cs.im * n48Val rawC.im| ≤ 1.01 * |n48Val rawC.im| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hcsB.2 (abs_nonneg _)
      exact (abs_sub _ _).trans (by linarith only [hA, hB, hsum])
    have h2 : |n48Val re1 - (n48Val cs.re * n48Val rawC.re - n48Val cs.im * n48Val rawC.im)| ≤ 2 / Q48R := by
      rw [hre1Eq, show (n48Val (n48Mul cs.re rawC.re) - n48Val (n48Mul cs.im rawC.im)) - (n48Val cs.re * n48Val rawC.re - n48Val cs.im * n48Val rawC.im) =
          (n48Val (n48Mul cs.re rawC.re) - n48Val cs.re * n48Val rawC.re) - (n48Val (n48Mul cs.im rawC.im) - n48Val cs.im * n48Val rawC.im) by ring]
      exact (abs_sub _ _).trans (by linarith only [hm1, hm2])
    linarith only [abs_sub_abs_le_abs_sub (n48Val re1) (n48Val cs.re * n48Val rawC.re - n48Val cs.im * n48Val rawC.im), h1, h2, hq1]
  have hmsVal : n48Val msN48 = 2 * n48Val re1 := by
    have := n48Add_val_of_abs_3000_v53 (x := re1) (y := re1) (by linarith only [hre1Abs]) (by linarith only [hre1Abs])
    dsimp only [msN48]; linarith only [this]
  have hmsAbs2080 : |n48Val msN48| ≤ 2080 := by rw [hmsVal, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hre1Abs]
  have hphaseErr : |n48Val msN48 - 2 * (expI φEx * cn48Val rawC).re| ≤ (phaseMulErr48 : ℝ) / Q48R := by
    have hexRe : (expI φEx * cn48Val rawC).re = Real.cos φEx * n48Val rawC.re - Real.sin φEx * n48Val rawC.im := by
      unfold expI cn48Val; rw [Complex.mul_re, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [hmsVal, hre1Eq, hexRe, show 2 * (n48Val (n48Mul cs.re rawC.re) - n48Val (n48Mul cs.im rawC.im)) -
        2 * (Real.cos φEx * n48Val rawC.re - Real.sin φEx * n48Val rawC.im) =
        2 * ((n48Val (n48Mul cs.re rawC.re) - n48Val cs.re * n48Val rawC.re) - (n48Val (n48Mul cs.im rawC.im) - n48Val cs.im * n48Val rawC.im)) +
        2 * ((n48Val cs.re - Real.cos φEx) * n48Val rawC.re - (n48Val cs.im - Real.sin φEx) * n48Val rawC.im) by ring]
    have h1 : |2 * ((n48Val (n48Mul cs.re rawC.re) - n48Val cs.re * n48Val rawC.re) - (n48Val (n48Mul cs.im rawC.im) - n48Val cs.im * n48Val rawC.im))| ≤ 4 / Q48R := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [abs_sub (n48Val (n48Mul cs.re rawC.re) - n48Val cs.re * n48Val rawC.re) (n48Val (n48Mul cs.im rawC.im) - n48Val cs.im * n48Val rawC.im), hm1, hm2]
    have h2 : |2 * ((n48Val cs.re - Real.cos φEx) * n48Val rawC.re - (n48Val cs.im - Real.sin φEx) * n48Val rawC.im)| ≤
        2 * ((amp48 : ℝ) / Q48R) * (((qp.phaseErr48 : ℝ) + 256) / Q48R) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri : |(n48Val cs.re - Real.cos φEx) * n48Val rawC.re - (n48Val cs.im - Real.sin φEx) * n48Val rawC.im| ≤
          (((qp.phaseErr48 : ℝ) + 256) / Q48R) * (|n48Val rawC.re| + |n48Val rawC.im|) := by
        rw [mul_add]
        exact (abs_sub _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hcsExRe (abs_nonneg _))
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hcsExIm (abs_nonneg _)))
      have hampGe : |n48Val rawC.re| + |n48Val rawC.im| ≤ (amp48 : ℝ) / Q48R := by
        rw [hrAbsEq, hiAbsEq]; dsimp only [amp48]; simp only [nat_add_eq, Nat.cast_add, add_div]
        linarith only [div_nonneg (Nat.cast_nonneg Q48) Q48R_pos.le]
      calc _ ≤ 2 * ((((qp.phaseErr48 : ℝ) + 256) / Q48R) * (|n48Val rawC.re| + |n48Val rawC.im|)) :=
            mul_le_mul_of_nonneg_left htri (by norm_num)
        _ ≤ 2 * ((((qp.phaseErr48 : ℝ) + 256) / Q48R) * ((amp48 : ℝ) / Q48R)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hampGe (div_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) Q48R_pos.le)) (by norm_num)
        _ = _ := by ring
    have h3 : 2 * ((amp48 : ℝ) / Q48R) * (((qp.phaseErr48 : ℝ) + 256) / Q48R) + 4 / Q48R ≤ (phaseMulErr48 : ℝ) / Q48R := by
      have hsh := (nat_shiftRight_bounds (Nat.mul amp48 (Nat.add qp.phaseErr48 256)) 47).2
      have hpow : 2 * ((2 ^ 47 : Nat) : ℝ) = Q48R := by rw [Q48R_eq_pow48, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ']
      have heq : 2 * ((amp48 : ℝ) / Q48R) * (((qp.phaseErr48 : ℝ) + 256) / Q48R) =
          (((Nat.mul amp48 (Nat.add qp.phaseErr48 256) : Nat) : ℝ) / ((2 ^ 47 : Nat) : ℝ)) / Q48R := by
        simp only [nat_mul_eq, nat_add_eq, Nat.cast_mul, Nat.cast_add]
        rw [show ((256 : Nat) : ℝ) = 256 from Nat.cast_ofNat]
        rw [show (2 : ℝ) * ((amp48 : ℝ) / Q48R) = (amp48 : ℝ) / ((2 ^ 47 : Nat) : ℝ) by rw [← hpow, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num)]]; ring
      rw [heq]; dsimp only [phaseMulErr48]; rw [← add_div]; refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
      have h16 : ((Nat.add (Nat.shiftRight (Nat.mul amp48 (Nat.add qp.phaseErr48 256)) 47) 16 : Nat) : ℝ) =
          ((Nat.shiftRight (Nat.mul amp48 (Nat.add qp.phaseErr48 256)) 47 : Nat) : ℝ) + 16 := by
        rw [nat_add_eq, Nat.cast_add, show ((16 : Nat) : ℝ) = 16 from Nat.cast_ofNat]
      rw [h16]; linarith only [hsh]
    exact (abs_add_le _ _).trans (by linarith only [h1, h2, h3])
  have hmainErr : |n48Val msN48 - mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR cert.ν| ≤ (mainErr48 : ℝ) / Q48R := by
    rw [mainSumOfPhase_eq_two_re_headSumC]
    have hmid : |2 * (expI φEx * cn48Val rawC).re -
        2 * (Complex.exp (Complex.I * (riemannSiegelThetaApproximant 2 0 tR : ℂ)) *
          BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1)).re| ≤ (baseErr48 : ℝ) / Q48R := by
      have hφSplit : expI φEx = expI (riemannSiegelThetaApproximant 2 0 tR) * expI (-zR - betaR * dInt ^ 2) := by
        dsimp only [φEx]; rw [← expI_add]; exact congrArg expI (by ring)
      change |2 * (expI φEx * cn48Val rawC).re - 2 * (expI (riemannSiegelThetaApproximant 2 0 tR) *
          BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1)).re| ≤ _
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Complex.sub_re]
      refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)).trans ?_
      rw [hφSplit, mul_assoc, ← mul_sub, norm_mul, norm_expI, one_mul]
      have htri := norm_sub_le_norm_sub_add_norm_sub (expI (-zR - betaR * dInt ^ 2) * cn48Val rawC)
        (expI (-zR - betaR * dInt ^ 2) * sumTarget) (BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1))
      rw [← mul_sub, norm_mul, norm_expI, one_mul, norm_sub_rev (expI (-zR - betaR * dInt ^ 2) * sumTarget)] at htri
      linarith only [htri, hbaseBound]
    dsimp only [mainErr48]; rw [nat_add_eq, Nat.cast_add, add_div]
    exact (abs_sub_le _ (2 * (expI φEx * cn48Val rawC).re) _).trans (by linarith only [hphaseErr, hmid])
  rcases hBranch with ⟨hlazy, hsignLazy⟩ | ⟨hq48Pos, corrB, termB, zN48, hcorr, htermB, hzN48, hstrict, hsign⟩
  · have hRSdist := rs_lazy_dist_v53 hRS
    have hzDist : |Zeta.hardyZ tR - n48Val msN48| ≤ ((Nat.add (Nat.add mainErr48 (Nat.mul 3 tNegQuarterHi48)) errRS0_48 : Nat) : ℝ) / Q48R := by
      simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
      rw [show ((3 : Nat) : ℝ) = 3 from Nat.cast_ofNat]
      rw [abs_sub_comm] at hmainErr
      exact (abs_sub_le (Zeta.hardyZ tR) (mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR cert.ν) (n48Val msN48)).trans (by linarith only [hRSdist, hmainErr])
    exact sign_of_n48_bound_v53 hzDist hlazy hsignLazy
  · exact rs_fallback_branch_sound
      (ν := cert.ν) (mainErr48 := mainErr48) (errRS0_48 := errRS0_48)
      (tM96 := tM96) (T96 := T96) (T48 := T48) (s48 := s48) (q48 := q48)
      (invQ48 := invQ48) (s96 := s96) (p96 := p96) (msN48 := msN48)
      (corrB := corrB) (termB := termB) (zN48 := zN48) (wantNeg := wantNeg) (tR := tR)
      (by dsimp only [tR]; unfold gridPoint; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      ((gridPoint_mono cert (Nat.le_sub_one_of_lt hm)).trans htp.htEndLe) htM96R
      rfl rfl rfl rfl rfl rfl rfl
      ⟨hRS.1, hRS.2.1, hRS.2.2.2⟩ hmsAbs2080 hmainErr hq48Pos hcorr htermB hzN48 hstrict hsign

/-! #### 5c. Fast-Path `checkOneSampleV53` Destructor & Soundness -/

private theorem checkOneSampleV53_destruct_eq {cIdx ν m0 : Nat} {qp : WindowPhaseQuadPlan}
    {h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48 negThresh posThresh t0Bias omega0 curRaw : Nat}
    {dec132 : Chunks7} {wantNeg : Bool} {m : Nat}
    {raw rawRe rawIm d turns96 quad idx f48 r48 entry tabRe tabIm c s re1 : Nat}
    (hraw : raw = Nat.land curRaw MASK128)
    (hrawRe : rawRe = Nat.land raw MASK64)
    (hrawIm : rawIm = Nat.shiftRight raw 64)
    (hd : d = Nat.sub m m0)
    (hturns : turns96 = Nat.land (Nat.sub (Nat.add t0Bias (Nat.mul d omega0)) (Nat.mul (Nat.mul d d) qp.c2T96)) MASK96)
    (hquad : quad = Nat.shiftRight turns96 94)
    (hidx : idx = Nat.land (Nat.shiftRight turns96 83) 2047)
    (hf48 : f48 = Nat.land (Nat.shiftRight turns96 35) MASK48)
    (hr48 : r48 = Nat.shiftRight (Nat.mul f48 twoPi48N) 61)
    (hentry : entry = Nat.land (Nat.shiftRight cosSinTab2048Q (Nat.shiftLeft idx 7)) MASK128)
    (htabRe : tabRe = Nat.land entry MASK64)
    (htabIm : tabIm = Nat.shiftRight entry 64)
    (hc : c = Nat.sub tabRe (Nat.shiftRight (Nat.mul tabIm r48) 48))
    (hs : s = Nat.add tabIm (Nat.shiftRight (Nat.mul tabRe r48) 48))
    (hre1 : re1 = v53Re1 quad rawRe rawIm c s)
    (hCheck : checkOneSampleV53 cIdx ν m0 qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
      negThresh posThresh t0Bias omega0 curRaw dec132 wantNeg m = true) :
    (if wantNeg then Nat.blt re1 negThresh else Nat.blt posThresh re1) = true ∨
    checkOneSampleFallback cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
      (Nat.mul d KRON_SLOT) dec132 wantNeg m = true := by
  unfold checkOneSampleV53 at hCheck
  peel_v53 hCheck hraw
  peel_v53 hCheck hrawRe
  peel_v53 hCheck hrawIm
  peel_v53 hCheck hd
  peel_v53 hCheck hturns
  peel_v53 hCheck hquad
  peel_v53 hCheck hidx
  peel_v53 hCheck hf48
  peel_v53 hCheck hr48
  peel_v53 hCheck hentry
  peel_v53 hCheck htabRe
  peel_v53 hCheck htabIm
  peel_v53 hCheck hc
  peel_v53 hCheck hs
  peel_v53 hCheck hre1
  rcases if_else_eq_true_v53 hCheck with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

private theorem abs_re_add_abs_im_le_v53 (z : ℂ) : |z.re| + |z.im| ≤ 1.5 * ‖z‖ := by
  have hsq : (|z.re| + |z.im|) ^ 2 ≤ (1.5 * ‖z‖) ^ 2 := by
    have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith only [hnorm, sq_abs z.re, sq_abs z.im, sq_nonneg (|z.re| - |z.im|)]
  nlinarith only [hsq, abs_nonneg z.re, abs_nonneg z.im, norm_nonneg z]

private theorem p0_p1_norm_le_v53 {c : Nat → ℂ} {z0 B : ℝ}
    (hB : 0 ≤ B) (hz0 : |z0| ≤ 5 / 8) (hc : ∀ r < 7, ‖c r‖ ≤ B) :
    ‖∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c r‖ ≤ 1.87 * B ∧
    ‖∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c (r + 1)‖ ≤ 1.87 * B := by
  have hterm : ∀ r < 7, ‖((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ))‖ ≤ (5 / 8 : ℝ) ^ r / (Nat.factorial r : ℝ) := by
    intro r _
    rw [norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz0 r) (Nat.cast_nonneg _)
  have hsum7 : ∑ r ∈ range 7, (5 / 8 : ℝ) ^ r / (Nat.factorial r : ℝ) ≤ 1.87 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have hsum6 : ∑ r ∈ range 6, (5 / 8 : ℝ) ^ r / (Nat.factorial r : ℝ) ≤ 1.87 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  constructor
  · calc _ ≤ ∑ r ∈ range 7, ‖((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c r‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ range 7, ((5 / 8 : ℝ) ^ r / (Nat.factorial r : ℝ)) * B := Finset.sum_le_sum fun r hr => by
          rw [norm_mul]; exact mul_le_mul (hterm r (Finset.mem_range.mp hr)) (hc r (Finset.mem_range.mp hr))
            (norm_nonneg _) (div_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
      _ = (∑ r ∈ range 7, (5 / 8 : ℝ) ^ r / (Nat.factorial r : ℝ)) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ 1.87 * B := mul_le_mul_of_nonneg_right hsum7 hB
  · calc _ ≤ ∑ r ∈ range 6, ‖(-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c (r + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ range 6, ((5 / 8 : ℝ) ^ r / (Nat.factorial r : ℝ)) * B := Finset.sum_le_sum fun r hr => by
          have hr6 := Finset.mem_range.mp hr
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
          exact mul_le_mul (hterm r (by omega)) (hc (r + 1) (by omega))
            (norm_nonneg _) (div_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
      _ = (∑ r ∈ range 6, (5 / 8 : ℝ) ^ r / (Nat.factorial r : ℝ)) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ 1.87 * B := mul_le_mul_of_nonneg_right hsum6 hB

private theorem h96_halfDu96_R_v53 {cert : OSWindowCert} (hShift : cert.tShift ≤ 80) (hduShift : cert.duShift ≤ 80) :
    ((Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift) : Nat) : ℝ) / Q96R = hR cert ∧
    ((Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1 : Nat) : ℝ) / Q96R = duR cert / 2 := by
  have hh : ((Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift) : Nat) : ℝ) / Q96R = hR cert := by
    unfold hR Q96R; rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow]
    have hpow : ((2 ^ 96 : Nat) : ℝ) = (2 : ℝ) ^ cert.tShift * (2 : ℝ) ^ (96 - cert.tShift) := by
      rw [← pow_add, show cert.tShift + (96 - cert.tShift) = 96 by omega]; norm_cast
    rw [hpow, Nat.cast_ofNat, mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), Nat.cast_pow, Nat.cast_ofNat]
  have hdu : ((Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) : Nat) : ℝ) / Q96R = duR cert := by
    unfold duR Q96R; rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow]
    have hpow : ((2 ^ 96 : Nat) : ℝ) = (2 : ℝ) ^ cert.duShift * (2 : ℝ) ^ (96 - cert.duShift) := by
      rw [← pow_add, show cert.duShift + (96 - cert.duShift) = 96 by omega]; norm_cast
    rw [hpow, Nat.cast_ofNat, mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), Nat.cast_pow, Nat.cast_ofNat]
  have hduEven : Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) =
      2 * Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1 := by
    rw [nat_shiftRight_div, pow_one, nat_shiftLeft_mul, nat_sub_eq]
    have h2 : 2 ^ (96 - cert.duShift) = 2 * 2 ^ (95 - cert.duShift) := by
      rw [← pow_succ', show 95 - cert.duShift + 1 = 96 - cert.duShift by omega]
    rw [h2, ← mul_assoc, mul_comm cert.duNum 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨hh, ?_⟩
  calc ((Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1 : Nat) : ℝ) / Q96R
      = (2 * ((Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1 : Nat) : ℝ)) / Q96R / 2 := by ring
    _ = ((2 * Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1 : Nat) : ℝ) / Q96R / 2 := by
        rw [Nat.cast_mul, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat]
    _ = duR cert / 2 := by rw [← hduEven, hdu]

private theorem v53_z_lin_quad_bounds {cert : OSWindowCert} {m0 m dz48 zMid48 : Nat}
    (hm0 : m0 ≤ m) (hdLt : m - m0 < 256)
    (hNoCross : (Nat.blt m0 cert.cIdx && Nat.ble cert.cIdx (Nat.add m0 255)) = false)
    (hShift : cert.tShift ≤ 80) (hduShift : cert.duShift ≤ 80)
    (hdzEq : dz48 = Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
      (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)) 144)
    (hdzGuard : 128 * dz48 + 2 ≤ Q48 / 16)
    (hzMidEq :
      let dNeg0 := Nat.blt m0 cert.cIdx
      let dMidAbs := if dNeg0 then Nat.sub cert.cIdx (Nat.add m0 128) else Nat.sub (Nat.add m0 128) cert.cIdx
      zMid48 = Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)) dMidAbs)
        (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)) 144) :
    let dInt : ℝ := (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ)
    let zR : ℝ := (dInt * hR cert) * (duR cert / 2)
    let z0 : ℝ := if Nat.blt m0 cert.cIdx then -((zMid48 : ℝ) / Q48R) else (zMid48 : ℝ) / Q48R
    let Δ : ℝ := (((m - m0 : Nat) : ℝ) - 128) * ((dz48 : ℝ) / Q48R)
    let maxDz128 := Nat.add (Nat.shiftLeft dz48 7) 2
    let dzSq48 := Nat.shiftRight (Nat.mul maxDz128 maxDz128) 48
    |(zR - z0) - Δ| ≤ 129 / Q48R ∧
    (zR - z0) ^ 2 ≤ (dzSq48 : ℝ) / Q48R + 18 / Q48R ∧
    |Δ| ≤ 1 / 16 := by
  intro dInt zR z0 Δ maxDz128 dzSq48
  let h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
  let halfDu96 := Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1
  let dNeg0 := Nat.blt m0 cert.cIdx
  let dMidAbs := if dNeg0 then Nat.sub cert.cIdx (Nat.add m0 128) else Nat.sub (Nat.add m0 128) cert.cIdx
  have ⟨hhR, hhdR⟩ := h96_halfDu96_R_v53 hShift hduShift
  let dzR : ℝ := hR cert * (duR cert / 2)
  have hpow144 : ((2 ^ 144 : Nat) : ℝ) * Q48R = Q96R * Q96R := by
    rw [Q48R_eq_pow48, Q96R_eq_pow96, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← pow_add]
  have hdzErr : |(dz48 : ℝ) / Q48R - dzR| ≤ 1 / Q48R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul h96 halfDu96) 144
    rw [← hdzEq] at hsh
    have hdzEqR : dzR = ((Nat.mul h96 halfDu96 : Nat) : ℝ) / (Q96R * Q96R) := by
      dsimp only [dzR]; rw [← hhR, ← hhdR, nat_mul_eq, Nat.cast_mul]; ring
    have heq : (dz48 : ℝ) / Q48R - dzR = ((dz48 : ℝ) - ((Nat.mul h96 halfDu96 : Nat) : ℝ) / ((2 ^ 144 : Nat) : ℝ)) / Q48R := by
      rw [hdzEqR, ← hpow144, sub_div, div_div]
    rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hsh Q48R_pos.le
  have hzMidErr : |(zMid48 : ℝ) / Q48R - (dMidAbs : ℝ) * dzR| ≤ 1 / Q48R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul (Nat.mul h96 dMidAbs) halfDu96) 144
    rw [← hzMidEq] at hsh
    have hmEqR : (dMidAbs : ℝ) * dzR = ((Nat.mul (Nat.mul h96 dMidAbs) halfDu96 : Nat) : ℝ) / (Q96R * Q96R) := by
      dsimp only [dzR]; rw [← hhR, ← hhdR, nat_mul_eq, nat_mul_eq, Nat.cast_mul, Nat.cast_mul]; ring
    have heq : (zMid48 : ℝ) / Q48R - (dMidAbs : ℝ) * dzR =
        ((zMid48 : ℝ) - ((Nat.mul (Nat.mul h96 dMidAbs) halfDu96 : Nat) : ℝ) / ((2 ^ 144 : Nat) : ℝ)) / Q48R := by
      rw [hmEqR, ← hpow144, sub_div, div_div]
    rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hsh Q48R_pos.le
  have hdAbs128 : |((m - m0 : Nat) : ℝ) - 128| ≤ 128 := by
    have hlt : ((m - m0 : Nat) : ℝ) ≤ 256 := by exact_mod_cast hdLt.le
    rw [abs_le]; constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) (m - m0), hlt]
  have hlin : |(zR - z0) - Δ| ≤ 129 / Q48R := by
    have hsplit : (zR - z0) - Δ =
        (if dNeg0 then (zMid48 : ℝ) / Q48R - (dMidAbs : ℝ) * dzR else (dMidAbs : ℝ) * dzR - (zMid48 : ℝ) / Q48R) +
        (((m - m0 : Nat) : ℝ) - 128) * (dzR - (dz48 : ℝ) / Q48R) := by
      dsimp only [zR, z0, Δ, dInt, dzR, dMidAbs, dNeg0]
      by_cases hlt : m0 < cert.cIdx
      · have hblt : Nat.blt m0 cert.cIdx = true := Nat.blt_eq.mpr hlt
        simp only [hblt, Bool.true_and, ite_true] at hNoCross ⊢
        have hcGt : m0 + 255 < cert.cIdx := by
          have : ¬(cert.cIdx ≤ m0 + 255) := fun hc => by
            have := Nat.ble_eq.mpr hc; rw [nat_add_eq] at hNoCross; rw [this] at hNoCross; cases hNoCross
          omega
        have h1 : ((Nat.sub cert.cIdx (Nat.add m0 128) : Nat) : ℝ) = (cert.cIdx : ℝ) - ((m0 : ℝ) + 128) := by
          rw [nat_sub_eq, nat_add_eq, Nat.cast_sub (by omega), Nat.cast_add, show ((128 : Nat) : ℝ) = 128 from Nat.cast_ofNat]
        have h2 : ((m - m0 : Nat) : ℝ) = (m : ℝ) - (m0 : ℝ) := Nat.cast_sub hm0
        rw [h1, h2]; push_cast; ring
      · have hblt : Nat.blt m0 cert.cIdx = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
        simp only [hblt, Bool.false_eq_true, ite_false]
        have hge : cert.cIdx ≤ m0 := Nat.le_of_not_lt hlt
        have h1 : ((Nat.sub (Nat.add m0 128) cert.cIdx : Nat) : ℝ) = ((m0 : ℝ) + 128) - (cert.cIdx : ℝ) := by
          rw [nat_sub_eq, nat_add_eq, Nat.cast_sub (by omega), Nat.cast_add, show ((128 : Nat) : ℝ) = 128 from Nat.cast_ofNat]
        have h2 : ((m - m0 : Nat) : ℝ) = (m : ℝ) - (m0 : ℝ) := Nat.cast_sub hm0
        rw [h1, h2]; push_cast; ring
    rw [hsplit]
    have hA : |if dNeg0 then (zMid48 : ℝ) / Q48R - (dMidAbs : ℝ) * dzR else (dMidAbs : ℝ) * dzR - (zMid48 : ℝ) / Q48R| ≤ 1 / Q48R := by
      cases dNeg0 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · rw [abs_sub_comm]; exact hzMidErr
      · exact hzMidErr
    have hB : |(((m - m0 : Nat) : ℝ) - 128) * (dzR - (dz48 : ℝ) / Q48R)| ≤ 128 / Q48R := by
      rw [abs_mul, abs_sub_comm dzR]
      calc _ ≤ 128 * (1 / Q48R) := mul_le_mul hdAbs128 hdzErr (abs_nonneg _) (by norm_num)
        _ = 128 / Q48R := by ring
    exact (abs_add_le _ _).trans (by rw [show (129 : ℝ) / Q48R = 1 / Q48R + 128 / Q48R by ring]; linarith only [hA, hB])
  have hmaxDzEq : maxDz128 = 128 * dz48 + 2 := by
    dsimp only [maxDz128]; rw [nat_add_eq, nat_shiftLeft_mul]; ring
  have hmaxDz16 : (maxDz128 : ℝ) / Q48R ≤ 1 / 16 := by
    rw [div_le_div_iff₀ Q48R_pos (by norm_num : (0 : ℝ) < 16), one_mul, show (Q48R : ℝ) = (Q48 : ℝ) from rfl, hmaxDzEq]
    exact_mod_cast (show (128 * dz48 + 2) * 16 ≤ Q48 by unfold Q48 at hdzGuard ⊢; omega)
  have hΔLe : |Δ| ≤ 1 / 16 := by
    have h1 : |Δ| ≤ 128 * ((dz48 : ℝ) / Q48R) := by
      dsimp only [Δ]; rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)]
      exact mul_le_mul_of_nonneg_right hdAbs128 (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)
    have h2 : 128 * ((dz48 : ℝ) / Q48R) ≤ (maxDz128 : ℝ) / Q48R := by
      rw [hmaxDzEq, Nat.cast_add, Nat.cast_mul, show ((128 : Nat) : ℝ) = 128 from Nat.cast_ofNat,
        show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat, add_div, mul_div_assoc]
      linarith only [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) Q48R_pos.le]
    linarith only [h1, h2, hmaxDz16]
  have hquad : (zR - z0) ^ 2 ≤ (dzSq48 : ℝ) / Q48R + 18 / Q48R := by
    have hzAbs : |zR - z0| ≤ (maxDz128 : ℝ) / Q48R + 127 / Q48R := by
      have h1 : |zR - z0| ≤ |Δ| + 129 / Q48R := by
        have := abs_sub_abs_le_abs_sub (zR - z0) Δ; linarith only [this, hlin]
      have h2 : |Δ| ≤ 128 * ((dz48 : ℝ) / Q48R) := by
        dsimp only [Δ]; rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)]
        exact mul_le_mul_of_nonneg_right hdAbs128 (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)
      have h3 : (maxDz128 : ℝ) / Q48R = 128 * ((dz48 : ℝ) / Q48R) + 2 / Q48R := by
        rw [hmaxDzEq, Nat.cast_add, Nat.cast_mul, show ((128 : Nat) : ℝ) = 128 from Nat.cast_ofNat,
          show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat]; ring
      linarith only [h1, h2, h3, show (129 : ℝ) / Q48R = 2 / Q48R + 127 / Q48R by ring]
    have hsq1 : (zR - z0) ^ 2 ≤ ((maxDz128 : ℝ) / Q48R) ^ 2 + 17 / Q48R := by
      have h1 : (zR - z0) ^ 2 ≤ ((maxDz128 : ℝ) / Q48R + 127 / Q48R) ^ 2 := by
        rw [← sq_abs (zR - z0)]; exact pow_le_pow_left₀ (abs_nonneg _) hzAbs 2
      have h2 : 2 * ((maxDz128 : ℝ) / Q48R) * (127 / Q48R) ≤ 16 / Q48R := by
        have := mul_le_mul_of_nonneg_right hmaxDz16 (div_nonneg (by norm_num : (0 : ℝ) ≤ 127) Q48R_pos.le)
        have h16 : (2 : ℝ) * (1 / 16) * (127 / Q48R) ≤ 16 / Q48R := by
          rw [show (2 : ℝ) * (1 / 16) * (127 / Q48R) = (127 / 8) / Q48R by ring]
          exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
        linarith only [this, h16]
      have h3 : (127 / Q48R) ^ 2 ≤ 1 / Q48R := by
        rw [div_pow, sq Q48R, ← div_div]
        exact div_le_div_of_nonneg_right (div_Q48R_le_of_le (by norm_num) (by norm_num)) Q48R_pos.le
      nlinarith only [h1, h2, h3]
    have hsh := (nat_shiftRight_bounds (Nat.mul maxDz128 maxDz128) 48).2
    have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by rw [Nat.cast_pow, Nat.cast_ofNat, Q48R_eq_pow48]
    have hdzSq : ((maxDz128 : ℝ) / Q48R) ^ 2 ≤ (dzSq48 : ℝ) / Q48R + 1 / Q48R := by
      have heq : ((maxDz128 : ℝ) / Q48R) ^ 2 = (((Nat.mul maxDz128 maxDz128 : Nat) : ℝ) / ((2 ^ 48 : Nat) : ℝ)) / Q48R := by
        rw [h48, nat_mul_eq, Nat.cast_mul]; ring
      rw [heq, ← add_div]; exact div_le_div_of_nonneg_right hsh.le Q48R_pos.le
    linarith only [hsq1, hdzSq, show (18 : ℝ) / Q48R = 17 / Q48R + 1 / Q48R by ring]
  exact ⟨hlin, hquad, hΔLe⟩

/-- Soundness of the fast-path `checkOneSampleV53` (2-mul 4-quadrant `re1` + `buildRawPack256` +
    scalar fallback) for a single valid sample `m < cert.M` in a non-crossing `256`-slot leaf. -/
private theorem checkOneSampleV53_sound {cert : OSWindowCert} {tp : WindowThetaPlan}
    {qp : WindowPhaseQuadPlan} {tNegQuarterHi48 baseErr48 errRS0_48 dz48
    leafPolyErr48 maxAmp48 phaseErrTotal48 phaseMulErr48 fastBound halfBound negThresh posThresh
    m0 t0Bias omega0 curRaw zMid48 m : Nat}
    {dec132 : Chunks7} {wantNeg : Bool} {bins : Nat → Finset Nat}
    {maxL1 maxConvErr48 : Nat} {c : Nat → ℂ}
    (hm : m < cert.M) (hm0 : m0 ≤ m) (hdLt : m - m0 < 256)
    (hNoCross : (Nat.blt m0 cert.cIdx && Nat.ble cert.cIdx (Nat.add m0 255)) = false)
    (hShift : cert.tShift ≤ 80) (hduShift : cert.duShift ≤ 80)
    (hcIdx : cert.cIdx < cert.M) (hνLe : cert.ν ≤ 80000)
    (hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
    (htp : ThetaPlanValid cert tp) (hqpTc : qp.tc96 = tp.tc96)
    (hqpM :
      let dNeg := Nat.blt m cert.cIdx
      let dAbs := if dNeg then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx
      let lin := Nat.mul qp.c1T96 dAbs
      let quad := Nat.mul qp.c2T96 (Nat.mul dAbs dAbs)
      let turns96 :=
        if dNeg then Nat.land (Nat.sub qp.c0TBias (Nat.add lin quad)) MASK96
        else Nat.land (Nat.sub (Nat.add qp.c0TBias lin) quad) MASK96
      let dInt : ℝ := (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ)
      let halfAlpha96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      let φEx : ℝ := riemannSiegelThetaApproximant 2 0 (gridPoint cert m) -
        (dInt * hR cert) * (duR cert / 2) - ((halfAlpha96 : ℝ) / Q96R) * dInt ^ 2
      turns96 < 2 ^ 96 ∧
      ∃ k : ℤ, |2 * Real.pi * ((turns96 : ℝ) / Q96R) - (φEx - 2 * Real.pi * (k : ℝ))| ≤
        (qp.phaseErr48 : ℝ) / Q48R)
    (hturnsRec :
      let d := Nat.sub m m0
      let turnsLeaf := Nat.land (Nat.sub (Nat.add t0Bias (Nat.mul d omega0)) (Nat.mul (Nat.mul d d) qp.c2T96)) MASK96
      let dNegM := Nat.blt m cert.cIdx
      let dAbsM := if dNegM then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx
      let turnsDirect :=
        if dNegM then Nat.land (Nat.sub qp.c0TBias (Nat.add (Nat.mul qp.c1T96 dAbsM) (Nat.mul qp.c2T96 (Nat.mul dAbsM dAbsM)))) MASK96
        else Nat.land (Nat.sub (Nat.add qp.c0TBias (Nat.mul qp.c1T96 dAbsM)) (Nat.mul qp.c2T96 (Nat.mul dAbsM dAbsM))) MASK96
      turnsLeaf = turnsDirect ∧ dNegM = Nat.blt m0 cert.cIdx)
    (hRS :
      let tR := gridPoint cert m
      let T := tR / (2 * Real.pi)
      16 ≤ T ∧ ⌊Real.sqrt T⌋₊ = cert.ν ∧
      T ^ (-(1 / 4) : ℝ) ≤ (tNegQuarterHi48 : ℝ) / Q48R ∧
      hardyZErrorBoundRS₀ tR ≤ (errRS0_48 : ℝ) / Q48R)
    (hBinsPart :
      (∀ k < cert.K, ∀ n ∈ bins k, 1 ≤ n ∧ n ≤ cert.ν) ∧
      (∀ k1 < cert.K, ∀ k2 < cert.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
      (∀ n, 1 ≤ n → n ≤ cert.ν → ∃ k < cert.K, n ∈ bins k))
    (hBinsGap : ∀ k < cert.K, ∀ n ∈ bins k,
      |Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)| ≤
        ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((n - 1 : Nat) : ℝ) / Q96R)
    (hmaxL1 : maxL1 ≤ Nat.shiftLeft 1000 30)
    (hmaxZ : Nat.add (Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
        (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)))
        (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)) 144) 2 ≤ Nat.shiftRight Q48 1)
    (hBaseEq :
      let h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
      let maxGap96 := Nat.shiftLeft cert.maxGap80 16
      let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
      let maxGapZ48 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) maxGap96) 144) 2
      let taylorRad48 := Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) (zPow48Hi maxGapZ48 7 Q48)) 5040) 4
      let tcInt := Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift
      let sieveErr48 := Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
        (Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096
      baseErr48 = Nat.add (Nat.add (Nat.add taylorRad48 (Nat.mul 6 maxConvErr48)) sieveErr48) 256)
    (hConvGe : 524288 ≤ maxConvErr48)
    (hdzEq : dz48 = Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
      (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)) 144)
    (hdzGuard : 128 * dz48 + 2 ≤ Q48 / 16)
    (hzMidEq :
      let dNeg0 := Nat.blt m0 cert.cIdx
      let dMidAbs := if dNeg0 then Nat.sub cert.cIdx (Nat.add m0 128) else Nat.sub (Nat.add m0 128) cert.cIdx
      zMid48 = Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)) dMidAbs)
        (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)) 144)
    (hzMidLe : zMid48 ≤ 5 * 2 ^ 45)
    (hFastEq :
      let maxDz128 := Nat.add (Nat.shiftLeft dz48 7) 2
      let dzSq48 := Nat.shiftRight (Nat.mul maxDz128 maxDz128) 48
      leafPolyErr48 = Nat.add (Nat.shiftRight (Nat.mul dzSq48 (Nat.add maxL1 (Nat.shiftLeft 1 30))) 29) 512 ∧
      maxAmp48 = Nat.add (Nat.shiftLeft maxL1 20) Q48 ∧
      phaseErrTotal48 = Nat.add qp.phaseErr48 (Nat.shiftLeft 1 27) ∧
      phaseMulErr48 = Nat.add (Nat.shiftRight (Nat.mul maxAmp48 phaseErrTotal48) 47) 16 ∧
      fastBound = Nat.add (Nat.add (Nat.add baseErr48 leafPolyErr48) phaseMulErr48)
        (Nat.add (Nat.mul 3 tNegQuarterHi48) errRS0_48) ∧
      halfBound = Nat.add (Nat.shiftRight fastBound 1) 2 ∧
      halfBound < VB ∧
      negThresh = Nat.sub VB halfBound ∧
      posThresh = Nat.add VB halfBound)
    (hcEq : ∀ r < 7,
      (c r).re = (((getSlot 132 (2 * (m - m0)) (chunks7Get dec132 r) : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R ∧
      (c r).im = (((getSlot 132 (2 * (m - m0) + 1) (chunks7Get dec132 r) : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R)
    (hcSpec : ∀ r < 7,
      let halfAlpha96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      let betaR := (halfAlpha96 : ℝ) / Q96R
      let target := expI (betaR * (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) ^ 2) *
        ∑ k ∈ range cert.K, expI (-(((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) * (k : ℝ) * (duR cert * hR cert)) *
          binTarget (tCenter cert) (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r
      ‖c r - target‖ ≤ (maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range cert.K, binSieveErr (tCenter cert) (bins k) ∧
      ‖c r‖ ≤ 1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R)
    (hrawApprox :
      let raw := Nat.land curRaw MASK128
      let rawRe := Nat.land raw MASK64
      let rawIm := Nat.shiftRight raw 64
      let rawC : ℂ := ⟨(((rawRe : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R, (((rawIm : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R⟩
      let z0 : ℝ := if Nat.blt m0 cert.cIdx then -((zMid48 : ℝ) / Q48R) else (zMid48 : ℝ) / Q48R
      let P0 : ℂ := ∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c r
      let P1 : ℂ := ∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c (r + 1)
      ‖rawC - (P0 + (((((m - m0 : Nat) : ℝ) - 128) * ((dz48 : ℝ) / Q48R) : ℝ) : ℂ) * P1)‖ ≤
        1.42 * (10 * 1011 + 15) / Q48R ∧
      ‖P0 + (((((m - m0 : Nat) : ℝ) - 128) * ((dz48 : ℝ) / Q48R) : ℝ) : ℂ) * P1‖ ≤ 820)
    (hCheck : checkOneSampleV53 cert.cIdx cert.ν m0 qp
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
      (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
      tNegQuarterHi48 baseErr48 errRS0_48 negThresh posThresh t0Bias omega0 curRaw dec132 wantNeg m = true) :
    if wantNeg then Zeta.hardyZ (gridPoint cert m) < 0 else 0 < Zeta.hardyZ (gridPoint cert m) := by
  let raw := Nat.land curRaw MASK128
  let rawRe := Nat.land raw MASK64
  let rawIm := Nat.shiftRight raw 64
  let d := Nat.sub m m0
  let turns96 := Nat.land (Nat.sub (Nat.add t0Bias (Nat.mul d omega0)) (Nat.mul (Nat.mul d d) qp.c2T96)) MASK96
  let quad := Nat.shiftRight turns96 94
  let idx := Nat.land (Nat.shiftRight turns96 83) 2047
  let f48 := Nat.land (Nat.shiftRight turns96 35) MASK48
  let r48 := Nat.shiftRight (Nat.mul f48 twoPi48N) 61
  let entry := Nat.land (Nat.shiftRight cosSinTab2048Q (Nat.shiftLeft idx 7)) MASK128
  let tabRe := Nat.land entry MASK64
  let tabIm := Nat.shiftRight entry 64
  let cQ := Nat.sub tabRe (Nat.shiftRight (Nat.mul tabIm r48) 48)
  let sQ := Nat.add tabIm (Nat.shiftRight (Nat.mul tabRe r48) 48)
  let re1 := v53Re1 quad rawRe rawIm cQ sQ
  rcases checkOneSampleV53_destruct_eq (raw := raw) (rawRe := rawRe) (rawIm := rawIm) (d := d)
      (turns96 := turns96) (quad := quad) (idx := idx) (f48 := f48) (r48 := r48) (entry := entry)
      (tabRe := tabRe) (tabIm := tabIm) (c := cQ) (s := sQ) (re1 := re1)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hCheck with hfast | hfb
  swap
  · exact checkOneSampleFallback_sound hm hShift hduShift hcIdx hνLe hHalfDuLb htp hqpTc hqpM hRS
      hBinsPart hBinsGap hmaxL1 hmaxZ hBaseEq hConvGe hcEq hcSpec hfb
  let h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
  let du96 := Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)
  let halfDu96 := Nat.shiftRight du96 1
  let halfAlpha96 := Nat.shiftRight (Nat.shiftRight (Nat.mul du96 h96) 96) 1
  let tR : ℝ := gridPoint cert m
  let dInt : ℝ := (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ)
  let zR : ℝ := (dInt * hR cert) * (duR cert / 2)
  let betaR : ℝ := (halfAlpha96 : ℝ) / Q96R
  let z0 : ℝ := if Nat.blt m0 cert.cIdx then -((zMid48 : ℝ) / Q48R) else (zMid48 : ℝ) / Q48R
  let Δ : ℝ := (((m - m0 : Nat) : ℝ) - 128) * ((dz48 : ℝ) / Q48R)
  let rawC : ℂ := ⟨(((rawRe : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R, (((rawIm : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R⟩
  let P0 : ℂ := ∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c r
  let P1 : ℂ := ∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c (r + 1)
  let PzR : ℂ := ∑ r ∈ range 7, ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c r
  let targets : Nat → ℂ := fun r => expI (betaR * dInt ^ 2) *
    ∑ k ∈ range cert.K, expI (-dInt * (k : ℝ) * (duR cert * hR cert)) *
      binTarget (tCenter cert) (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r
  let sumTarget : ℂ := ∑ r ∈ range 7, ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * targets r
  have ⟨hLeafPolyEq, hMaxAmpEq, hPhaseTotEq, hPhaseMulEq, hFastBEq, hHalfBEq, hhb, hNegEq, hPosEq⟩ := hFastEq
  have ⟨hzLeHalf, _, _, _, _, htayBound, hsieveBound⟩ :=
    taylor_headSum_bound_v53 hm hShift hduShift hcIdx hνLe hHalfDuLb htp hBinsPart hBinsGap hmaxZ
  have ⟨hlinZ, hquadZ, hΔLe⟩ := v53_z_lin_quad_bounds hm0 hdLt hNoCross hShift hduShift hdzEq hdzGuard hzMidEq
  have hz0Le : |z0| ≤ 5 / 8 := by
    have h1 : (zMid48 : ℝ) / Q48R ≤ 5 / 8 := by
      rw [div_le_div_iff₀ Q48R_pos (by norm_num : (0 : ℝ) < 8), show (Q48R : ℝ) = (Q48 : ℝ) from rfl]
      exact_mod_cast (show zMid48 * 8 ≤ 5 * Q48 by unfold Q48; omega)
    dsimp only [z0]; cases Nat.blt m0 cert.cIdx <;> simp only [Bool.false_eq_true, ite_false, ite_true, abs_neg]
    · rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)]; exact h1
    · rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)]; exact h1
  let L : ℝ := (maxL1 : ℝ) / Q30R
  let B : ℝ := 1.01 * L + 2 / Q48R
  have hL0 : 0 ≤ L := div_nonneg (Nat.cast_nonneg _) Q30R_pos.le
  have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (by norm_num) hL0) (div_nonneg (by norm_num) Q48R_pos.le)
  have hLLe : L ≤ 1000 := by
    dsimp only [L]; rw [div_le_iff₀ Q30R_pos]; unfold Q30R
    exact_mod_cast (show maxL1 ≤ 1000 * 2 ^ 30 by simpa [nat_shiftLeft_mul] using hmaxL1)
  have hBLe : B ≤ 1011 := by
    have hq2 : (2 : ℝ) / Q48R ≤ 1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    dsimp only [B]; linarith only [hLLe, hq2]
  have ⟨hP0Le, hP1Le⟩ := p0_p1_norm_le_v53 hB0 hz0Le (fun r hr => (hcSpec r hr).2)
  have hrawDiff : ‖rawC - (P0 + (Δ : ℂ) * P1)‖ ≤ 1.42 * (10 * 1011 + 15) / Q48R := hrawApprox.1
  have hlin820 : ‖P0 + (Δ : ℂ) * P1‖ ≤ 820 := hrawApprox.2
  have hraw900 : ‖rawC‖ ≤ 900 := by
    have hq : 1.42 * (10 * 1011 + 15) / Q48R ≤ 1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    linarith only [norm_sub_norm_le rawC (P0 + (Δ : ℂ) * P1), hrawDiff, hlin820, hq]
  have hrawAmp : |rawC.re| + |rawC.im| ≤ (maxAmp48 : ℝ) / Q48R := by
    have hlinB : ‖P0 + (Δ : ℂ) * P1‖ ≤ 1.99 * B := by
      have h1 : ‖(Δ : ℂ) * P1‖ ≤ (1 / 16 : ℝ) * (1.87 * B) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hΔLe hP1Le (norm_nonneg _) (by norm_num)
      exact (norm_add_le _ _).trans (by linarith only [hP0Le, h1, hB0])
    have hq1 : 1.42 * (10 * 1011 + 15) / Q48R ≤ 0.01 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    have hq2 : (2 : ℝ) / Q48R ≤ 0.01 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    have hrawB : ‖rawC‖ ≤ 2.01 * L + 0.03 := by
      have := norm_sub_norm_le rawC (P0 + (Δ : ℂ) * P1)
      dsimp only [B] at hlinB; linarith only [this, hrawDiff, hlinB, hq1, hq2, hL0]
    have hampEq : (maxAmp48 : ℝ) / Q48R = 4 * L + 1 := by
      rw [hMaxAmpEq, nat_add_eq, nat_shiftLeft_mul, Nat.cast_add, Nat.cast_mul, add_div,
        show (Q48 : ℝ) / Q48R = 1 from div_self Q48R_pos.ne']
      dsimp only [L]; rw [show Q30R = (2 : ℝ) ^ 30 by unfold Q30R; norm_num, Q48R_eq_pow48, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hampEq]; linarith only [abs_re_add_abs_im_le_v53 rawC, hrawB, hL0]
  have hbaseLeaf : 2 * ‖rawC - sumTarget‖ +
      2 * ‖BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1) - expI (-zR - betaR * dInt ^ 2) * sumTarget‖ ≤
      (baseErr48 : ℝ) / Q48R + (leafPolyErr48 : ℝ) / Q48R := by
    let maxDz128 := Nat.add (Nat.shiftLeft dz48 7) 2
    let dzSq48 := Nat.shiftRight (Nat.mul maxDz128 maxDz128) 48
    have hquadRem : ‖PzR - (P0 + ((zR - z0 : ℝ) : ℂ) * P1)‖ ≤ 0.94 * (zR - z0) ^ 2 * B :=
      taylor_deg6_quad_rem hB0 (fun r hr => (hcSpec r hr).2) hz0Le (hzLeHalf.trans (by norm_num))
    have hstepDiff : ‖(P0 + ((zR - z0 : ℝ) : ℂ) * P1) - (P0 + (Δ : ℂ) * P1)‖ ≤ 245100 / Q48R := by
      rw [show (P0 + ((zR - z0 : ℝ) : ℂ) * P1) - (P0 + (Δ : ℂ) * P1) = (((zR - z0) - Δ : ℝ) : ℂ) * P1 by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (129 / Q48R) * 1900 := mul_le_mul hlinZ (by linarith only [hP1Le, hBLe]) (norm_nonneg _) (div_nonneg (by norm_num) Q48R_pos.le)
        _ = 245100 / Q48R := by ring
    have hpolyErr : ‖PzR - sumTarget‖ ≤
        1.65 * ((maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range cert.K, binSieveErr (tCenter cert) (bins k)) := by
      dsimp only [PzR, sumTarget]; rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have ht : ∀ r ∈ range 7, ‖((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c r -
          ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * targets r‖ ≤
          ((1 / 2 : ℝ) ^ r / (Nat.factorial r : ℝ)) * ((maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range cert.K, binSieveErr (tCenter cert) (bins k)) := by
        intro r hr; rw [← mul_sub, norm_mul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
        exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hzLeHalf r) (Nat.cast_nonneg _))
          (hcSpec r (Finset.mem_range.mp hr)).1 (norm_nonneg _) (div_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
      calc _ ≤ (∑ r ∈ range 7, (1 / 2 : ℝ) ^ r / (Nat.factorial r : ℝ)) *
            ((maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range cert.K, binSieveErr (tCenter cert) (bins k)) := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum ht
        _ ≤ 1.65 * _ := mul_le_mul_of_nonneg_right (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
            (add_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) (Finset.sum_nonneg fun k _ => by
              unfold binSieveErr; exact Finset.sum_nonneg fun n _ => add_nonneg (div_nonneg (by norm_num) Q48R_pos.le)
                (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [show 0 ≤ tCenter cert by unfold tCenter gridPoint; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)])) (Real.sqrt_nonneg _)) Q96R_pos.le)))
    have hleafPolyB : 2 * (0.94 * ((dzSq48 : ℝ) / Q48R) * B) ≤ (leafPolyErr48 : ℝ) / Q48R := by
      have hsh := (nat_shiftRight_bounds (Nat.mul dzSq48 (Nat.add maxL1 (Nat.shiftLeft 1 30))) 29).2
      have hB2 : 2 * 0.94 * B ≤ 2 * (L + 1) := by
        have hq2 : (2 : ℝ) / Q48R ≤ 0.01 := div_Q48R_le_of_le (by norm_num) (by norm_num)
        dsimp only [B]; linarith only [hL0, hq2]
      have h2L : 2 * (L + 1) = ((Nat.add maxL1 (Nat.shiftLeft 1 30) : Nat) : ℝ) / ((2 ^ 29 : Nat) : ℝ) := by
        dsimp only [L]; rw [nat_add_eq, nat_shiftLeft_mul, one_mul, Nat.cast_add,
          show Q30R = (2 : ℝ) ^ 30 by unfold Q30R; norm_num, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
        ring
      calc 2 * (0.94 * ((dzSq48 : ℝ) / Q48R) * B)
          = ((dzSq48 : ℝ) / Q48R) * (2 * 0.94 * B) := by ring
        _ ≤ ((dzSq48 : ℝ) / Q48R) * (2 * (L + 1)) := mul_le_mul_of_nonneg_left hB2 (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)
        _ = (((Nat.mul dzSq48 (Nat.add maxL1 (Nat.shiftLeft 1 30)) : Nat) : ℝ) / ((2 ^ 29 : Nat) : ℝ)) / Q48R := by
            rw [h2L, nat_mul_eq, Nat.cast_mul]; ring
        _ ≤ (leafPolyErr48 : ℝ) / Q48R := by
            refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
            have hlpN : leafPolyErr48 = Nat.shiftRight (Nat.mul dzSq48 (Nat.add maxL1 (Nat.shiftLeft 1 30))) 29 + 512 := hLeafPolyEq
            rw [hlpN, Nat.cast_add, show ((512 : Nat) : ℝ) = 512 from Nat.cast_ofNat]
            linarith only [hsh]
    have hquadTot : 2 * (0.94 * (zR - z0) ^ 2 * B) ≤ (leafPolyErr48 : ℝ) / Q48R + 35000 / Q48R := by
      have hquadZ' : (zR - z0) ^ 2 ≤ (dzSq48 : ℝ) / Q48R + 18 / Q48R := hquadZ
      have h1 : 2 * (0.94 * (zR - z0) ^ 2 * B) ≤ 2 * (0.94 * ((dzSq48 : ℝ) / Q48R) * B) + 2 * (0.94 * (18 / Q48R) * B) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquadZ' (by norm_num : (0 : ℝ) ≤ 0.94)) hB0
        linarith only [this]
      have h2 : 2 * (0.94 * (18 / Q48R) * B) ≤ 35000 / Q48R := by
        rw [show 2 * (0.94 * (18 / Q48R) * B) = (33.84 * B) / Q48R by ring]
        exact div_le_div_of_nonneg_right (by linarith only [hBLe]) Q48R_pos.le
      linarith only [h1, h2, hleafPolyB]
    have hrawSum : ‖rawC - sumTarget‖ ≤ ‖rawC - (P0 + (Δ : ℂ) * P1)‖ +
        ‖(P0 + ((zR - z0 : ℝ) : ℂ) * P1) - (P0 + (Δ : ℂ) * P1)‖ +
        ‖PzR - (P0 + ((zR - z0 : ℝ) : ℂ) * P1)‖ + ‖PzR - sumTarget‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub rawC (P0 + (Δ : ℂ) * P1) (P0 + ((zR - z0 : ℝ) : ℂ) * P1)
      have h2 := norm_sub_le_norm_sub_add_norm_sub rawC (P0 + ((zR - z0 : ℝ) : ℂ) * P1) PzR
      have h3 := norm_sub_le_norm_sub_add_norm_sub rawC PzR sumTarget
      rw [norm_sub_rev (P0 + (Δ : ℂ) * P1)] at h1
      rw [norm_sub_rev (P0 + ((zR - z0 : ℝ) : ℂ) * P1)] at h2
      linarith only [h1, h2, h3]
    let maxGap96 := Nat.shiftLeft cert.maxGap80 16
    let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
    let maxGapZ48 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) maxGap96) 144) 2
    let taylorRad48 := Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) (zPow48Hi maxGapZ48 7 Q48)) 5040) 4
    let tcInt := Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift
    let sieveErr48 := Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
      (Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096
    have htayB : 2 * ‖BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1) - expI (-zR - betaR * dInt ^ 2) * sumTarget‖ ≤
        (taylorRad48 : ℝ) / Q48R := htayBound
    have hsieveB : 3.3 * ∑ k ∈ range cert.K, binSieveErr (tCenter cert) (bins k) ≤ (sieveErr48 : ℝ) / Q48R := hsieveBound
    have hbaseSplit : (baseErr48 : ℝ) / Q48R = (taylorRad48 : ℝ) / Q48R + 6 * ((maxConvErr48 : ℝ) / Q48R) +
        (sieveErr48 : ℝ) / Q48R + 256 / Q48R := by
      have hbN : baseErr48 = taylorRad48 + 6 * maxConvErr48 + sieveErr48 + 256 := hBaseEq
      rw [hbN, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
        show ((6 : Nat) : ℝ) = 6 from Nat.cast_ofNat, show ((256 : Nat) : ℝ) = 256 from Nat.cast_ofNat]; ring
    have hslack : 2 * (1.42 * (10 * 1011 + 15) / Q48R) + 2 * (245100 / Q48R) + 35000 / Q48R ≤
        2.7 * ((maxConvErr48 : ℝ) / Q48R) := by
      have hconvR : (524288 : ℝ) ≤ (maxConvErr48 : ℝ) := by exact_mod_cast hConvGe
      rw [show 2 * (1.42 * (10 * 1011 + 15) / Q48R) + 2 * (245100 / Q48R) + 35000 / Q48R = 553955 / Q48R by ring,
        ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hconvR]) Q48R_pos.le
    rw [hbaseSplit]
    linarith only [hrawSum, hrawDiff, hstepDiff, hquadRem, hquadTot, hpolyErr, htayB, hsieveB, hslack,
      div_nonneg (by norm_num : (0 : ℝ) ≤ 256) Q48R_pos.le]
  let φEx : ℝ := riemannSiegelThetaApproximant 2 0 tR - zR - betaR * dInt ^ 2
  have hre1Phase : |2 * ((((re1 : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R) - 2 * (expI φEx * rawC).re| ≤ (phaseMulErr48 : ℝ) / Q48R := by
    have hturnsLt : turns96 < 2 ^ 96 := by dsimp only [turns96, d]; rw [hturnsRec.1]; exact hqpM.1
    have hraw900' : ‖(⟨(((rawRe : Int) - (VB : Int)) : ℝ) / Q48R, (((rawIm : Int) - (VB : Int)) : ℝ) / Q48R⟩ : ℂ)‖ ≤ 900 := by
      simpa only [rawC, Int.cast_sub] using hraw900
    have hq : |(((re1 : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R - (expI (2 * Real.pi * ((turns96 : ℝ) / Q96R)) * rawC).re| ≤
        (|rawC.re| + |rawC.im|) * (((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R) + 1 / Q48R := by
      simpa only [rawC, Int.cast_sub] using
        quad_re1_v53_of_turns (turns96 := turns96) (rawRe := rawRe) (rawIm := rawIm) hturnsLt hraw900'
    obtain ⟨kInt, hkErr⟩ := hqpM.2
    have hturnsEq' : turns96 = if Nat.blt m cert.cIdx then
        Nat.land (Nat.sub qp.c0TBias (Nat.add (Nat.mul qp.c1T96 (if Nat.blt m cert.cIdx then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx))
          (Nat.mul qp.c2T96 (Nat.mul (if Nat.blt m cert.cIdx then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx)
            (if Nat.blt m cert.cIdx then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx))))) MASK96
      else Nat.land (Nat.sub (Nat.add qp.c0TBias (Nat.mul qp.c1T96 (if Nat.blt m cert.cIdx then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx)))
          (Nat.mul qp.c2T96 (Nat.mul (if Nat.blt m cert.cIdx then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx)
            (if Nat.blt m cert.cIdx then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx)))) MASK96 := hturnsRec.1
    rw [← hturnsEq'] at hkErr
    have hcosE : |Real.cos (2 * Real.pi * ((turns96 : ℝ) / Q96R)) - Real.cos φEx| ≤ (qp.phaseErr48 : ℝ) / Q48R := by
      have hper : Real.cos (φEx - 2 * Real.pi * (kInt : ℝ)) = Real.cos φEx := by
        rw [sub_eq_add_neg, show -(2 * Real.pi * (kInt : ℝ)) = ((-kInt : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
        exact Real.cos_add_int_mul_two_pi φEx (-kInt)
      rw [← hper]; exact (Real.abs_cos_sub_cos_le _ _).trans hkErr
    have hsinE : |Real.sin (2 * Real.pi * ((turns96 : ℝ) / Q96R)) - Real.sin φEx| ≤ (qp.phaseErr48 : ℝ) / Q48R := by
      have hper : Real.sin (φEx - 2 * Real.pi * (kInt : ℝ)) = Real.sin φEx := by
        rw [sub_eq_add_neg, show -(2 * Real.pi * (kInt : ℝ)) = ((-kInt : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
        exact Real.sin_add_int_mul_two_pi φEx (-kInt)
      rw [← hper]; exact (Real.abs_sin_sub_sin_le _ _).trans hkErr
    have hrot : |(expI (2 * Real.pi * ((turns96 : ℝ) / Q96R)) * rawC).re - (expI φEx * rawC).re| ≤
        (|rawC.re| + |rawC.im|) * ((qp.phaseErr48 : ℝ) / Q48R) := by
      have hre : ∀ θ : ℝ, (expI θ * rawC).re = Real.cos θ * rawC.re - Real.sin θ * rawC.im := fun θ => by
        unfold expI; rw [Complex.mul_re, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      rw [hre, hre, show Real.cos (2 * Real.pi * ((turns96 : ℝ) / Q96R)) * rawC.re - Real.sin (2 * Real.pi * ((turns96 : ℝ) / Q96R)) * rawC.im -
          (Real.cos φEx * rawC.re - Real.sin φEx * rawC.im) =
          (Real.cos (2 * Real.pi * ((turns96 : ℝ) / Q96R)) - Real.cos φEx) * rawC.re -
          (Real.sin (2 * Real.pi * ((turns96 : ℝ) / Q96R)) - Real.sin φEx) * rawC.im by ring, add_mul]
      exact (abs_sub _ _).trans (add_le_add
        (by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hcosE (abs_nonneg _))
        (by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hsinE (abs_nonneg _)))
    have htri : |(((re1 : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R - (expI φEx * rawC).re| ≤
        (|rawC.re| + |rawC.im|) * ((phaseErrTotal48 : ℝ) / Q48R) + 1 / Q48R := by
      have htot : (((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) / Q48R) + ((qp.phaseErr48 : ℝ) / Q48R) ≤ (phaseErrTotal48 : ℝ) / Q48R := by
        rw [← add_div, hPhaseTotEq, nat_add_eq, nat_shiftLeft_mul, one_mul, Nat.cast_add]
        refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
        have hlt : ((2 ^ 27 - 2 ^ 25 : Nat) : ℝ) ≤ ((2 ^ 27 : Nat) : ℝ) := by exact_mod_cast Nat.sub_le _ _
        linarith only [hlt]
      have hmul := mul_le_mul_of_nonneg_left htot (add_nonneg (abs_nonneg rawC.re) (abs_nonneg rawC.im))
      rw [mul_add] at hmul
      have h1 := abs_sub_le ((((re1 : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R) (expI (2 * Real.pi * ((turns96 : ℝ) / Q96R)) * rawC).re (expI φEx * rawC).re
      linarith only [h1, hq, hrot, hmul]
    have hsh := (nat_shiftRight_bounds (Nat.mul maxAmp48 phaseErrTotal48) 47).2
    have hpow47 : 2 * ((2 ^ 47 : Nat) : ℝ) = Q48R := by rw [Q48R_eq_pow48, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ']
    have h2amp : 2 * ((|rawC.re| + |rawC.im|) * ((phaseErrTotal48 : ℝ) / Q48R)) ≤
        (((Nat.mul maxAmp48 phaseErrTotal48 : Nat) : ℝ) / ((2 ^ 47 : Nat) : ℝ)) / Q48R := by
      have heq : 2 * (((maxAmp48 : ℝ) / Q48R) * ((phaseErrTotal48 : ℝ) / Q48R)) =
          (((Nat.mul maxAmp48 phaseErrTotal48 : Nat) : ℝ) / ((2 ^ 47 : Nat) : ℝ)) / Q48R := by
        rw [nat_mul_eq, Nat.cast_mul, ← mul_assoc, show (2 : ℝ) * ((maxAmp48 : ℝ) / Q48R) = (maxAmp48 : ℝ) / ((2 ^ 47 : Nat) : ℝ) by
          rw [← hpow47, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num)]]; ring
      rw [← heq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrawAmp (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)) (by norm_num)
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h16 : (((Nat.mul maxAmp48 phaseErrTotal48 : Nat) : ℝ) / ((2 ^ 47 : Nat) : ℝ)) / Q48R + 2 / Q48R ≤ (phaseMulErr48 : ℝ) / Q48R := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
      rw [hPhaseMulEq, nat_add_eq, Nat.cast_add, show ((16 : Nat) : ℝ) = 16 from Nat.cast_ofNat]
      linarith only [hsh]
    linarith only [htri, h2amp, h16]
  have hzDist : |Zeta.hardyZ tR - 2 * ((((re1 : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R)| ≤ (fastBound : ℝ) / Q48R := by
    have hRSdist := rs_lazy_dist_v53 hRS
    have hmid : |2 * (expI φEx * rawC).re - mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR cert.ν| ≤
        (baseErr48 : ℝ) / Q48R + (leafPolyErr48 : ℝ) / Q48R := by
      rw [mainSumOfPhase_eq_two_re_headSumC]
      have hφSplit : expI φEx = expI (riemannSiegelThetaApproximant 2 0 tR) * expI (-zR - betaR * dInt ^ 2) := by
        dsimp only [φEx]; rw [← expI_add]; exact congrArg expI (by ring)
      change |2 * (expI φEx * rawC).re - 2 * (expI (riemannSiegelThetaApproximant 2 0 tR) *
          BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1)).re| ≤ _
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Complex.sub_re]
      refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)).trans ?_
      rw [hφSplit, mul_assoc, ← mul_sub, norm_mul, norm_expI, one_mul]
      have htri := norm_sub_le_norm_sub_add_norm_sub (expI (-zR - betaR * dInt ^ 2) * rawC)
        (expI (-zR - betaR * dInt ^ 2) * sumTarget) (BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1))
      rw [← mul_sub, norm_mul, norm_expI, one_mul, norm_sub_rev (expI (-zR - betaR * dInt ^ 2) * sumTarget)] at htri
      linarith only [htri, hbaseLeaf]
    have hfbSplit : (fastBound : ℝ) / Q48R = (baseErr48 : ℝ) / Q48R + (leafPolyErr48 : ℝ) / Q48R +
        (phaseMulErr48 : ℝ) / Q48R + 3 * ((tNegQuarterHi48 : ℝ) / Q48R) + (errRS0_48 : ℝ) / Q48R := by
      rw [hFastBEq]; simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul,
        show ((3 : Nat) : ℝ) = 3 from Nat.cast_ofNat]; ring
    rw [hfbSplit]
    have h1 := abs_sub_le (Zeta.hardyZ tR) (mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR cert.ν) (2 * (expI φEx * rawC).re)
    have h2 := abs_sub_le (Zeta.hardyZ tR) (2 * (expI φEx * rawC).re) (2 * ((((re1 : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R))
    rw [abs_sub_comm] at hmid hre1Phase
    linarith only [h1, h2, hRSdist, hmid, hre1Phase]
  cases wantNeg with
  | true =>
    simp only [ite_true] at hfast ⊢
    rw [hNegEq, hHalfBEq] at hfast
    have hltI : 2 * ((re1 : ℤ) - (VB : ℤ)) < -(fastBound : ℤ) :=
      branchless_thresh_neg_sound (hHalfBEq ▸ hhb) hfast
    have hltR : 2 * ((((re1 : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R) < -((fastBound : ℝ) / Q48R) := by
      rw [← mul_div_assoc, ← neg_div, div_lt_div_iff_of_pos_right Q48R_pos]
      exact_mod_cast hltI
    linarith only [(abs_le.mp hzDist).2, hltR]
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hfast ⊢
    rw [hPosEq, hHalfBEq] at hfast
    have hltI : (fastBound : ℤ) < 2 * ((re1 : ℤ) - (VB : ℤ)) :=
      branchless_thresh_pos_sound hfast
    have hltR : (fastBound : ℝ) / Q48R < 2 * ((((re1 : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R) := by
      rw [← mul_div_assoc, div_lt_div_iff_of_pos_right Q48R_pos]
      exact_mod_cast hltI
    linarith only [(abs_le.mp hzDist).1, hltR]

/-! #### 5d. `Chunks7` Tree Splitting, `checkLeafScalar132`, `checkLeafFastItemsV53`, & `extAndCheckTreeV53` -/

private theorem chunks7Get_splitHi (sh : Nat) (ch : Chunks7) (r : Nat) (hr : r < 7) :
    chunks7Get (splitChunks7Hi sh ch) r = Nat.shiftRight (chunks7Get ch r) sh := by
  interval_cases r <;> rfl

private theorem chunks7Get_splitLo (sh : Nat) (ch : Chunks7) (r : Nat) (hr : r < 7) :
    chunks7Get (splitChunks7Lo sh ch (splitChunks7Hi sh ch)) r =
      Nat.sub (chunks7Get ch r) (Nat.shiftLeft (Nat.shiftRight (chunks7Get ch r) sh) sh) := by
  interval_cases r <;> rfl

private theorem getSlot_slice_lo (x wL j : Nat) (hj : j < wL) :
    getSlot 264 j (Nat.sub x (Nat.shiftLeft (Nat.shiftRight x (wL * KRON_SLOT)) (wL * KRON_SLOT))) =
      getSlot 264 j x := by
  rw [getSlot_264_eq_land_shiftRight, getSlot_264_eq_land_shiftRight]
  exact shift_slice_lo x (wL * KRON_SLOT) (j * KRON_SLOT) (by unfold KRON_SLOT; omega)

private theorem getSlot_slice_hi (x wL j : Nat) :
    getSlot 264 j (Nat.shiftRight x (wL * KRON_SLOT)) = getSlot 264 (wL + j) x := by
  rw [getSlot_264_eq_land_shiftRight, getSlot_264_eq_land_shiftRight, add_mul]
  exact shift_slice_hi x (wL * KRON_SLOT) (j * KRON_SLOT)

private theorem listHasAtLeast4_nonempty {ms : List Nat} (h : listHasAtLeast4 ms = true) :
    ∃ m, m ∈ ms := by
  match ms with
  | m :: _ :: _ :: _ :: _ => exact ⟨m, .head _⟩
  | [] | [_] | [_, _] | [_, _, _] => cases h

private theorem xor_succ_parity_v53 (b : Bool) (n : Nat) :
    xor (!b) (n % 2 == 1) = xor b ((n + 1) % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> cases b <;>
    simp [h, show (n + 1) % 2 = 1 - n % 2 by omega]

private theorem ite_some_eq_some_v53 {α : Type} {c : Bool} {a : Option α} {x : α}
    (h : (if c then a else none) = some x) : c = true ∧ a = some x := by
  cases c with
  | true => exact ⟨rfl, h⟩
  | false => cases h

private theorem checkLeafScalar132_sound {kM1 cIdx ν : Nat} {qp : WindowPhaseQuadPlan}
    {h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48 lo : Nat} {dec132 : Chunks7}
    {P : Bool → Nat → Prop} :
    ∀ (ms : List Nat) (wantNeg wantOut : Bool),
      (∀ m ∈ ms, ∀ wn,
        checkOneSampleFallback cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
          (Nat.mul (Nat.sub (Nat.add m kM1) lo) KRON_SLOT) dec132 wn m = true → P wn m) →
      checkLeafScalar132 kM1 cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
        lo dec132 wantNeg ms = some wantOut →
      wantOut = xor wantNeg (ms.length % 2 == 1) ∧
      ∀ (i : Nat) (hi : i < ms.length), P (xor wantNeg (i % 2 == 1)) ms[i] := by
  intro ms
  induction ms with
  | nil =>
    intro wantNeg wantOut _ h
    simp only [checkLeafScalar132, Option.some.injEq] at h
    exact ⟨by cases wantNeg <;> simp [h], fun _ hi => by simp at hi⟩
  | cons m rest ih =>
    intro wantNeg wantOut hOne h
    have hstep : checkLeafScalar132 kM1 cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
          lo dec132 wantNeg (m :: rest) =
        if checkOneSampleFallback cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
            (Nat.mul (Nat.sub (Nat.add m kM1) lo) KRON_SLOT) dec132 wantNeg m then
          checkLeafScalar132 kM1 cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
            lo dec132 (!wantNeg) rest
        else none := rfl
    rw [hstep] at h
    have ⟨hok, hrest⟩ := ite_some_eq_some_v53 h
    have hPm := hOne m (.head _) wantNeg hok
    have ⟨hOut, hRest⟩ := ih (!wantNeg) wantOut (fun x hx => hOne x (.tail _ hx)) hrest
    refine ⟨by rw [hOut, List.length_cons, xor_succ_parity_v53], fun i hi => ?_⟩
    cases i with
    | zero => simpa [xor_even_odd_v53] using hPm
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      have hRj := hRest j hj
      rwa [xor_succ_parity_v53] at hRj

private theorem checkLeafFastItemsV53_sound {cIdx ν m0 : Nat} {qp : WindowPhaseQuadPlan}
    {h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48 negThresh posThresh t0Bias omega0 rawPack : Nat}
    {dec132 : Chunks7} {P : Bool → Nat → Prop} :
    ∀ (ms : List Nat) (prevM curRaw : Nat) (wantNeg wantOut : Bool),
      m0 ≤ prevM →
      curRaw = Nat.shiftRight rawPack ((prevM - m0) * KRON_SLOT) →
      (∀ m ∈ ms, prevM ≤ m) →
      List.Pairwise (· < ·) ms →
      (∀ m ∈ ms, ∀ wn,
        checkOneSampleV53 cIdx ν m0 qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
          negThresh posThresh t0Bias omega0 (Nat.shiftRight rawPack ((m - m0) * KRON_SLOT)) dec132 wn m = true →
        P wn m) →
      checkLeafFastItemsV53 cIdx ν m0 qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
        negThresh posThresh t0Bias omega0 dec132 prevM curRaw wantNeg ms = some wantOut →
      wantOut = xor wantNeg (ms.length % 2 == 1) ∧
      ∀ (i : Nat) (hi : i < ms.length), P (xor wantNeg (i % 2 == 1)) ms[i]
  | [], _, _, wantNeg, wantOut, _, _, _, _, _, h => by
    simp only [checkLeafFastItemsV53, Option.some.injEq] at h
    exact ⟨by cases wantNeg <;> simp [h], fun _ hi => by simp at hi⟩
  | m :: rest, prevM, curRaw, wantNeg, wantOut, hprevGe, hcurEq, hGe, hPair, hOne, h => by
    unfold checkLeafFastItemsV53 at h
    have hpm : prevM ≤ m := hGe m (.head _)
    have hcur1Eq : Nat.shiftRight curRaw (Nat.mul (Nat.sub m prevM) KRON_SLOT) =
        Nat.shiftRight rawPack ((m - m0) * KRON_SLOT) := by
      rw [hcurEq, nat_shiftRight_div, nat_shiftRight_div, nat_shiftRight_div, Nat.div_div_eq_div_mul,
        ← pow_add, nat_mul_eq, nat_sub_eq, ← add_mul, show prevM - m0 + (m - prevM) = m - m0 by omega]
    have ⟨hok, hrest⟩ := ite_some_eq_some_v53 h
    rw [hcur1Eq] at hok
    have hPm := hOne m (.head _) wantNeg hok
    have ⟨hpairM, hpairR⟩ := List.pairwise_cons.mp hPair
    have ⟨hOut, hRest⟩ := checkLeafFastItemsV53_sound rest m
      (Nat.shiftRight curRaw (Nat.mul (Nat.sub m prevM) KRON_SLOT)) (!wantNeg) wantOut
      (hprevGe.trans hpm) hcur1Eq (fun x hx => (hpairM x hx).le) hpairR
      (fun x hx => hOne x (.tail _ hx)) hrest
    refine ⟨by rw [hOut, List.length_cons, xor_succ_parity_v53], fun i hi => ?_⟩
    cases i with
    | zero => simpa [xor_even_odd_v53] using hPm
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      have hRj := hRest j hj
      rwa [xor_succ_parity_v53] at hRj

private theorem extAndCheckTreeV53_sound {kM1 cIdx ν : Nat} {qp : WindowPhaseQuadPlan}
    {h96 halfDu96 dz48 biasCorrVec tNegQuarterHi48 baseErr48 errRS0_48 negThresh posThresh : Nat}
    {sv : Sums7Vec} {wOrig : Nat} {origCh : Chunks7} {Q : Nat → Prop} {P : Bool → Nat → Prop}
    (hLeaf : ∀ (lo : Nat) (ms : List Nat) (wChunk : Nat) (ch : Chunks7) (wantNeg wantOut : Bool),
      (∀ m ∈ ms, Q m) →
      (∀ m ∈ ms, lo ≤ m + kM1 ∧ m + kM1 < lo + 256) →
      List.Pairwise (· < ·) ms →
      (∀ j < 256,
        getSlot 264 j wChunk = getSlot 264 (lo + j) wOrig ∧
        ∀ r < 7, getSlot 264 j (chunks7Get ch r) = getSlot 264 (lo + j) (chunks7Get origCh r)) →
      extAndCheckTreeV53 kM1 cIdx ν qp h96 halfDu96 dz48 biasCorrVec tNegQuarterHi48 baseErr48 errRS0_48
        negThresh posThresh sv (.leaf lo ms) wChunk ch wantNeg = some wantOut →
      wantOut = xor wantNeg (ms.length % 2 == 1) ∧
      ∀ (i : Nat) (hi : i < ms.length), P (xor wantNeg (i % 2 == 1)) ms[i]) :
    ∀ {lo w : Nat} {ms : List Nat} {t : IdxTree},
      IdxTree.Covers256 kM1 lo w ms t →
      (∀ m ∈ ms, Q m) →
      List.Pairwise (· < ·) ms →
      ∀ {wBig : Nat} {ch : Chunks7} {wantNeg wantOut : Bool},
      (∀ j < w,
        getSlot 264 j wBig = getSlot 264 (lo + j) wOrig ∧
        ∀ r < 7, getSlot 264 j (chunks7Get ch r) = getSlot 264 (lo + j) (chunks7Get origCh r)) →
      extAndCheckTreeV53 kM1 cIdx ν qp h96 halfDu96 dz48 biasCorrVec tNegQuarterHi48 baseErr48 errRS0_48
        negThresh posThresh sv t wBig ch wantNeg = some wantOut →
      wantOut = xor wantNeg (ms.length % 2 == 1) ∧
      ∀ (i : Nat) (hi : i < ms.length), P (xor wantNeg (i % 2 == 1)) ms[i] := by
  intro lo w ms t hCov
  induction hCov with
  | empty lo w =>
    intro _ _ wBig ch wantNeg wantOut _ h
    simp only [extAndCheckTreeV53, Option.some.injEq] at h
    exact ⟨by cases wantNeg <;> simp [h], fun _ hi => by simp at hi⟩
  | leaf lo w ms hw hB =>
    intro hQ hPair wBig ch wantNeg wantOut hSlice h
    exact hLeaf lo ms wBig ch wantNeg wantOut hQ hB hPair (fun j hj => hSlice j (hj.trans_le hw)) h
  | node lo wL wR msL msR l r hl hr ihL ihR =>
    intro hQ hPair wBig ch wantNeg wantOut hSlice h
    have hQL : ∀ m ∈ msL, Q m := fun m hm => hQ m (List.mem_append_left _ hm)
    have hQR : ∀ m ∈ msR, Q m := fun m hm => hQ m (List.mem_append_right _ hm)
    have ⟨hPairL, hPairR, _⟩ := List.pairwise_append.mp hPair
    let sh := wL * KRON_SLOT
    have hSliceL : ∀ j < wL,
        getSlot 264 j (Nat.sub wBig (Nat.shiftLeft (Nat.shiftRight wBig sh) sh)) = getSlot 264 (lo + j) wOrig ∧
        ∀ r < 7, getSlot 264 j (chunks7Get (splitChunks7Lo sh ch (splitChunks7Hi sh ch)) r) =
          getSlot 264 (lo + j) (chunks7Get origCh r) := fun j hj =>
      ⟨(getSlot_slice_lo wBig wL j hj).trans (hSlice j (by omega)).1, fun r hr => by
        rw [chunks7Get_splitLo sh ch r hr]; exact (getSlot_slice_lo (chunks7Get ch r) wL j hj).trans ((hSlice j (by omega)).2 r hr)⟩
    have hSliceR : ∀ j < wR,
        getSlot 264 j (Nat.shiftRight wBig sh) = getSlot 264 (lo + wL + j) wOrig ∧
        ∀ r < 7, getSlot 264 j (chunks7Get (splitChunks7Hi sh ch) r) =
          getSlot 264 (lo + wL + j) (chunks7Get origCh r) := fun j hj =>
      ⟨(getSlot_slice_hi wBig wL j).trans (by rw [Nat.add_assoc]; exact (hSlice (wL + j) (by omega)).1), fun r hr => by
        rw [chunks7Get_splitHi sh ch r hr]
        exact (getSlot_slice_hi (chunks7Get ch r) wL j).trans (by rw [Nat.add_assoc]; exact (hSlice (wL + j) (by omega)).2 r hr)⟩
    have hBoth : ∀ (hEq : (match extAndCheckTreeV53 kM1 cIdx ν qp h96 halfDu96 dz48 biasCorrVec tNegQuarterHi48
          baseErr48 errRS0_48 negThresh posThresh sv l
          (Nat.sub wBig (Nat.shiftLeft (Nat.shiftRight wBig sh) sh))
          (splitChunks7Lo sh ch (splitChunks7Hi sh ch)) wantNeg with
        | none => none
        | some wantMid => extAndCheckTreeV53 kM1 cIdx ν qp h96 halfDu96 dz48 biasCorrVec tNegQuarterHi48
            baseErr48 errRS0_48 negThresh posThresh sv r
            (Nat.shiftRight wBig sh) (splitChunks7Hi sh ch) wantMid) = some wantOut),
        wantOut = xor wantNeg ((msL ++ msR).length % 2 == 1) ∧
        ∀ (i : Nat) (hi : i < (msL ++ msR).length), P (xor wantNeg (i % 2 == 1)) (msL ++ msR)[i] := by
      intro hEq
      cases hLres : extAndCheckTreeV53 kM1 cIdx ν qp h96 halfDu96 dz48 biasCorrVec tNegQuarterHi48
          baseErr48 errRS0_48 negThresh posThresh sv l
          (Nat.sub wBig (Nat.shiftLeft (Nat.shiftRight wBig sh) sh))
          (splitChunks7Lo sh ch (splitChunks7Hi sh ch)) wantNeg with
      | none => rw [hLres] at hEq; cases hEq
      | some wantMid =>
        rw [hLres] at hEq; dsimp only at hEq
        have ⟨hMid, hP1⟩ := ihL hQL hPairL hSliceL hLres
        have ⟨hOut, hP2⟩ := ihR hQR hPairR hSliceR hEq
        refine ⟨by rw [hOut, hMid, List.length_append, xor_add_parity_v53], fun i hi => ?_⟩
        by_cases hlt : i < msL.length
        · rw [List.getElem_append_left hlt]; exact hP1 i hlt
        · have hge : msL.length ≤ i := Nat.le_of_not_lt hlt
          have hj : i - msL.length < msR.length := by simp at hi; omega
          rw [List.getElem_append_right hge]
          have h2 := hP2 (i - msL.length) hj
          rwa [hMid, xor_add_parity_v53, show msL.length + (i - msL.length) = i by omega] at h2
    cases l with
    | empty =>
      have hnil := hl.eq_nil_of_empty; subst hnil
      simp only [List.nil_append]; unfold extAndCheckTreeV53 at h; exact ihR hQR hPairR hSliceR h
    | leaf lLo lMs =>
      cases r with
      | empty =>
        have hnil := hr.eq_nil_of_empty; subst hnil
        simp only [List.append_nil]; unfold extAndCheckTreeV53 at h; dsimp only at h; exact ihL hQL hPairL hSliceL h
      | leaf _ _ => unfold extAndCheckTreeV53 at h; dsimp only at h; exact hBoth h
      | node _ _ _ => unfold extAndCheckTreeV53 at h; dsimp only at h; exact hBoth h
    | node lSh lL lR =>
      cases r with
      | empty =>
        have hnil := hr.eq_nil_of_empty; subst hnil
        simp only [List.append_nil]; unfold extAndCheckTreeV53 at h; dsimp only at h; exact ihL hQL hPairL hSliceL h
      | leaf _ _ => unfold extAndCheckTreeV53 at h; dsimp only at h; exact hBoth h
      | node _ _ _ => unfold extAndCheckTreeV53 at h; dsimp only at h; exact hBoth h

/-! #### 5e. `V53CertGuards`, `256`-Slot Leaf Decode Bridge, & Top-Level End-to-End Theorems -/

/-- Two tiny `decide`-verifiable arithmetic guards required by the `256`-slot MegaLeaf `v5.3`
    verifier (`hDz`: leaf half-width step `≤ 1/16`; `hPad`: boundary padding amplitude bound). -/
structure V53CertGuards (cert : OSWindowCert) : Prop where
  hDz : 128 * Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
      (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)) 144 + 2 ≤ Q48 / 16
  hPad : 256 * cert.duNum ≤ 5 * 2 ^ cert.duShift ∨ cert.ν ≤ 5625

private theorem orderPackState_finish_good_v53 {tcR halfDuR betaR : ℝ} {r kCount slotInChunk : Nat}
    {bins : Nat → Finset Nat} {st : OrderPackState}
    (hkLe : kCount ≤ 65536) (hst : st.Good tcR halfDuR betaR r kCount slotInChunk bins) :
    let (pkA, sR, sI, l1) := st.finish (!Nat.beq slotInChunk 0)
    ∃ aRe aIm : Nat → Nat,
      (∀ k < kCount, aRe k ≤ KRON_BA2 ∧ aIm k ≤ KRON_BA2) ∧
      sR = ∑ k ∈ range kCount, aRe k ∧ sI = ∑ k ∈ range kCount, aIm k ∧
      l1 = ∑ k ∈ range kCount,
        ((if Nat.ble KRON_BA (aRe k) then Nat.sub (aRe k) KRON_BA else Nat.sub KRON_BA (aRe k)) +
         (if Nat.ble KRON_BA (aIm k) then Nat.sub (aIm k) KRON_BA else Nat.sub KRON_BA (aIm k))) ∧
      pkA = ∑ k ∈ range kCount, (aRe k + aIm k * 2 ^ 88) * (2 ^ 264) ^ k ∧
      (∀ k < kCount,
        ‖aRealOf (aRe k) (aIm k) -
          expI (-betaR * (k : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ ≤
          ‖aRealOf (aRe k) (aIm k)‖ * (2.64 / Q30R) + 1.43 / Q30R + binSieveErr tcR (bins k)) := by
  have hpolyApp : ∀ (B : Nat) (xs : List Nat) (x : Nat),
      polyVal B (xs ++ [x]) = polyVal B xs + x * B ^ xs.length := by
    intro B xs x; induction xs with
    | nil => simp [polyVal]
    | cons a as ih => simp only [List.cons_append, polyVal, ih, List.length_cons, pow_succ']; ring
  have hpowK : ∀ i c : Nat, (2 ^ 264) ^ i * (2 ^ (64 * KRON_SLOT)) ^ c = (2 ^ 264) ^ (64 * c + i) := by
    intro i c; unfold KRON_SLOT; rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  obtain ⟨aRe, aIm, hlen, hkEq, hslLt, hba, hsR, hsI, hl1, hcur, hpoly, herr⟩ := hst
  unfold OrderPackState.finish; dsimp only
  refine ⟨aRe, aIm, hba, hsR, hsI, hl1, ?_, herr⟩
  by_cases hs0 : slotInChunk = 0
  · have hb : (!Nat.beq slotInChunk 0) = false := by rw [Nat.beq_eq.mpr hs0]; rfl
    simp only [hb, Bool.false_eq_true, ite_false]
    have hchLen : st.chunksRev.reverse.length ≤ 2 ^ 16 := by rw [List.length_reverse, hlen]; omega
    rw [packBottomUpAux_eq 16 (Nat.mul 64 KRON_SLOT) st.chunksRev.reverse hchLen, nat_mul_eq, hpoly,
      show 64 * st.chunksRev.length = kCount by omega]
  · have hb : (!Nat.beq slotInChunk 0) = true := by
      rw [Bool.eq_false_iff.mpr fun h => hs0 (Nat.eq_of_beq_eq_true h)]; rfl
    simp only [hb, ite_true]
    have hchLen : (st.curChunk :: st.chunksRev).reverse.length ≤ 2 ^ 16 := by
      rw [List.length_reverse, List.length_cons, hlen]; omega
    rw [packBottomUpAux_eq 16 (Nat.mul 64 KRON_SLOT) (st.curChunk :: st.chunksRev).reverse hchLen, nat_mul_eq,
      List.reverse_cons, hpolyApp, List.length_reverse, hpoly, hcur]
    conv_rhs => rw [hkEq, Finset.sum_range_add]
    refine congrArg (_ + ·) ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, hpowK]

private theorem l1A_sum_norm_le_v53 {K l1A : Nat} {aRe aIm : Nat → Nat}
    (hl1 : l1A = ∑ k ∈ range K,
      ((if Nat.ble KRON_BA (aRe k) then Nat.sub (aRe k) KRON_BA else Nat.sub KRON_BA (aRe k)) +
       (if Nat.ble KRON_BA (aIm k) then Nat.sub (aIm k) KRON_BA else Nat.sub KRON_BA (aIm k)))) :
    ∑ k ∈ range K, ‖aRealOf (aRe k) (aIm k)‖ ≤ (l1A : ℝ) / Q30R := by
  have hcoord : ∀ x : Nat, |((x : ℝ) - (KRON_BA : ℝ)) / Q30R| =
      ((if Nat.ble KRON_BA x then Nat.sub x KRON_BA else Nat.sub KRON_BA x : Nat) : ℝ) / Q30R := fun x => by
    rw [abs_div, abs_of_pos Q30R_pos]; congr 1
    by_cases hle : KRON_BA ≤ x
    · simp only [Nat.ble_eq.mpr hle, ↓reduceIte]
      rw [nat_sub_eq, Nat.cast_sub hle, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
    · have hlt : x < KRON_BA := Nat.lt_of_not_le hle
      simp only [Bool.eq_false_iff.mpr fun h => hle (Nat.le_of_ble_eq_true h), Bool.false_eq_true, ↓reduceIte]
      rw [nat_sub_eq, Nat.cast_sub hlt.le, abs_of_neg (sub_neg.mpr (by exact_mod_cast hlt))]; ring
  rw [hl1, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun k _ => (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Nat.cast_add, add_div]; exact add_le_add (hcoord (aRe k)).le (hcoord (aIm k)).le

/-- Connects one valid decoded slot (`lo + j = m + (K - 1)`, `m < M`) of `decodeOrder256_132`
    directly to `cn48Val (decodeSlotCN48 ...)`! -/
private theorem decodeLeaf_slot_eq_cn48 {K M cIdx j lo m sumARe sumAIm raw wRaw cRe80 cIm80 : Nat}
    {betaR : ℝ} {aRe aIm cRe cIm : Nat → Nat}
    (hKLe : K ≤ 65536) (hm : m < M) (hloEq : lo + j = m + (K - 1))
    (hrawLt : raw < 2 ^ 264) (hwReEq : wRaw % 2 ^ 88 = ∑ k ∈ range K, cRe (m + (K - 1) - k))
    (hwImEq : wRaw / 2 ^ 88 = ∑ k ∈ range K, cIm (m + (K - 1) - k))
    (hcBound : ∀ i < K + M - 1, cRe i ≤ KRON_BC2 ∧ cIm i ≤ KRON_BC2)
    (hcErr : ∀ i < K + M - 1,
      ‖cRealOf (cRe i) (cIm i) - expI (betaR * (((i : ℤ) - ((cIdx + K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2)‖ ≤ 4.05 / Q30R)
    (haSum : ∑ k ∈ range K, ‖aRealOf (aRe k) (aIm k)‖ ≤ 1000)
    (hreLe : (raw / 2 ^ 176) % 2 ^ 88 + (wRaw % 2 ^ 88) * 2 ^ 36 + sumARe * 2 ^ 31 ≤
      raw % 2 ^ 88 + ((wRaw / 2 ^ 88) % 2 ^ 88) * 2 ^ 36 + (sumAIm * 2 ^ 31 + BIAS_Q92))
    (himLe : ((wRaw % 2 ^ 88) * 2 ^ 36 + ((wRaw / 2 ^ 88) % 2 ^ 88) * 2 ^ 36) + (sumARe * 2 ^ 31 + sumAIm * 2 ^ 31) ≤
      (raw / 2 ^ 88) % 2 ^ 88 + (Nat.mul (Nat.mul (Nat.mul 2 K) KRON_BA) KRON_BC + BIAS_Q92))
    (hcReEq : cRe80 = ((raw % 2 ^ 88 + ((wRaw / 2 ^ 88) % 2 ^ 88) * 2 ^ 36 + (sumAIm * 2 ^ 31 + BIAS_Q92)) -
      ((raw / 2 ^ 176) % 2 ^ 88 + (wRaw % 2 ^ 88) * 2 ^ 36 + sumARe * 2 ^ 31)) / 2 ^ 12)
    (hcImEq : cIm80 = (((raw / 2 ^ 88) % 2 ^ 88 + (Nat.mul (Nat.mul (Nat.mul 2 K) KRON_BA) KRON_BC + BIAS_Q92)) -
      (((wRaw % 2 ^ 88) * 2 ^ 36 + ((wRaw / 2 ^ 88) % 2 ^ 88) * 2 ^ 36) + (sumARe * 2 ^ 31 + sumAIm * 2 ^ 31))) / 2 ^ 12)
    (hcaRe : |(((cRe80 : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R -
      (∑ k ∈ range K, aRealOf (aRe k) (aIm k) *
        cRealOf (if lo + j - k < K + M - 1 then cRe (lo + j - k) else 0)
                (if lo + j - k < K + M - 1 then cIm (lo + j - k) else 0)).re| ≤ 1 / Q48R)
    (hcaIm : |(((cIm80 : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R -
      (∑ k ∈ range K, aRealOf (aRe k) (aIm k) *
        cRealOf (if lo + j - k < K + M - 1 then cRe (lo + j - k) else 0)
                (if lo + j - k < K + M - 1 then cIm (lo + j - k) else 0)).im| ≤ 1 / Q48R) :
    (⟨(((cRe80 : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R,
      (((cIm80 : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R⟩ : ℂ) =
    cn48Val (decodeSlotCN48 (Nat.mul (Nat.mul (Nat.mul 2 K) KRON_BA) KRON_BC) sumARe sumAIm
      (∑ k ∈ range K, cRe (m + (K - 1) - k)) (∑ k ∈ range K, cIm (m + (K - 1) - k)) raw) := by
  have hiiLt : raw / 2 ^ 176 < 2 ^ 88 := Nat.div_lt_of_lt_mul (hrawLt.trans_eq (by decide))
  have hwImLt : wRaw / 2 ^ 88 < 2 ^ 88 := by
    rw [hwImEq]; calc _ ≤ ∑ _k ∈ range K, KRON_BC2 := Finset.sum_le_sum fun k hk => (hcBound _ (by have := Finset.mem_range.mp hk; omega)).2
      _ = K * KRON_BC2 := by simp
      _ ≤ 65536 * KRON_BC2 := Nat.mul_le_mul_right _ hKLe
      _ < 2 ^ 88 := by unfold KRON_BC2; decide
  have hexNorm : ‖∑ k ∈ range K, aRealOf (aRe k) (aIm k) *
      cRealOf (if lo + j - k < K + M - 1 then cRe (lo + j - k) else 0)
              (if lo + j - k < K + M - 1 then cIm (lo + j - k) else 0)‖ ≤ 1010 := by
    have hc101 : ∀ k < K, ‖cRealOf (if lo + j - k < K + M - 1 then cRe (lo + j - k) else 0)
        (if lo + j - k < K + M - 1 then cIm (lo + j - k) else 0)‖ ≤ 1.01 := fun k hk => by
      have hlt : lo + j - k < K + M - 1 := by omega
      simp only [hlt, ↓reduceIte]
      have h1 := hcErr (lo + j - k) hlt
      have hq : (4.05 : ℝ) / Q30R ≤ 0.01 := by unfold Q30R; norm_num
      have hne := norm_expI (betaR * ((((lo + j - k : Nat) : ℤ) - ((cIdx + K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2)
      linarith only [norm_sub_norm_le (cRealOf (cRe (lo + j - k)) (cIm (lo + j - k)))
        (expI (betaR * ((((lo + j - k : Nat) : ℤ) - ((cIdx + K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2)), h1, hne, hq]
    calc _ ≤ ∑ k ∈ range K, ‖aRealOf (aRe k) (aIm k)‖ * 1.01 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hc101 k (Finset.mem_range.mp hk)) (norm_nonneg _))
      _ = (∑ k ∈ range K, ‖aRealOf (aRe k) (aIm k)‖) * 1.01 := (Finset.sum_mul _ _ _).symm
      _ ≤ 1000 * 1.01 := mul_le_mul_of_nonneg_right haSum (by norm_num)
      _ = 1010 := by norm_num
  have hslotGeB : ∀ x : Nat, |(((x : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R| ≤ 1011 → BIAS_80 - B48 ≤ x := fun x hx => by
    have h1 := (le_div_iff₀ Q48R_pos).mp (abs_le.mp hx).1
    have h2 : -(1011 * (Q48 : ℤ)) ≤ (x : ℤ) - (BIAS_80 : ℤ) := by
      have : -(1011 * (Q48 : ℝ)) ≤ (x : ℝ) - (BIAS_80 : ℝ) := by
        have h1' : -(1011 * Q48R) ≤ (((x : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) := by linarith only [h1]
        simpa [Int.cast_sub, show (Q48R : ℝ) = (Q48 : ℝ) from rfl] using h1'
      exact_mod_cast this
    have hB80N : BIAS_80 = 2 ^ 80 := by unfold BIAS_80; decide
    have hB48N : B48 = 4096 * 2 ^ 48 := by unfold B48; decide
    have hQ48N : Q48 = 2 ^ 48 := by unfold Q48; decide
    rw [hB80N, hQ48N] at h2; rw [hB80N, hB48N]; omega
  have hq1 : (1 : ℝ) / Q48R ≤ 1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
  have hreGe : BIAS_80 - B48 ≤ cRe80 := hslotGeB _ (by
    have h1 := (Complex.abs_re_le_norm _).trans hexNorm
    have h2 := abs_sub_abs_le_abs_sub ((((cRe80 : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R)
      (∑ k ∈ range K, aRealOf (aRe k) (aIm k) *
        cRealOf (if lo + j - k < K + M - 1 then cRe (lo + j - k) else 0)
                (if lo + j - k < K + M - 1 then cIm (lo + j - k) else 0)).re
    linarith only [hcaRe, h1, h2, hq1])
  have himGe : BIAS_80 - B48 ≤ cIm80 := hslotGeB _ (by
    have h1 := (Complex.abs_im_le_norm _).trans hexNorm
    have h2 := abs_sub_abs_le_abs_sub ((((cIm80 : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R)
      (∑ k ∈ range K, aRealOf (aRe k) (aIm k) *
        cRealOf (if lo + j - k < K + M - 1 then cRe (lo + j - k) else 0)
                (if lo + j - k < K + M - 1 then cIm (lo + j - k) else 0)).im
    linarith only [hcaIm, h1, h2, hq1])
  have hbq : BIAS_Q92 = B48_Q60 + (BIAS_80 - B48) * 2 ^ 12 := by unfold BIAS_Q92 B48_Q60 BIAS_80 B48; decide
  have hba : KRON_BA = 2 ^ 36 := by unfold KRON_BA; decide
  have hbc : KRON_BC = 2 ^ 31 := by unfold KRON_BC; decide
  have hreOld : raw / 2 ^ 176 + KRON_BC * sumARe + KRON_BA * (wRaw % 2 ^ 88) ≤
      raw % 2 ^ 88 + KRON_BC * sumAIm + KRON_BA * (wRaw / 2 ^ 88) + B48_Q60 := by
    rw [hcReEq] at hreGe
    have hmul : (BIAS_80 - B48) * 2 ^ 12 ≤ _ - _ := (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 12)).mp hreGe
    rw [Nat.mod_eq_of_lt hiiLt, Nat.mod_eq_of_lt hwImLt, hbq] at hmul hreLe
    rw [hba, hbc]; omega
  have himOld : KRON_BC * (sumARe + sumAIm) + KRON_BA * (wRaw % 2 ^ 88 + wRaw / 2 ^ 88) ≤
      (raw / 2 ^ 88) % 2 ^ 88 + Nat.mul (Nat.mul (Nat.mul 2 K) KRON_BA) KRON_BC + B48_Q60 := by
    set kBaBc2 := Nat.mul (Nat.mul (Nat.mul 2 K) KRON_BA) KRON_BC
    rw [hcImEq] at himGe
    have hmul : (BIAS_80 - B48) * 2 ^ 12 ≤ _ - _ := (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 12)).mp himGe
    rw [Nat.mod_eq_of_lt hwImLt, hbq] at hmul himLe
    change KRON_BC * (sumARe + sumAIm) + KRON_BA * (wRaw % 2 ^ 88 + wRaw / 2 ^ 88) ≤
      (raw / 2 ^ 88) % 2 ^ 88 + kBaBc2 + B48_Q60
    rw [hba, hbc]; omega
  have heqCN := decodeOrder256_132_eq_decodeSlotCN48 hiiLt hwImLt hreOld himOld
  dsimp only at heqCN
  rw [← hcReEq, ← hcImEq, Nat.mod_eq_of_lt hwImLt, hwReEq, hwImEq] at heqCN
  have hleB : B48 ≤ BIAS_80 := by unfold B48 BIAS_80; decide
  have hshZ : ∀ v : Nat, (((v + (BIAS_80 - B48) : Nat) : ℤ) - (BIAS_80 : ℤ) : ℤ) = ((v : ℤ) - (B48 : ℤ)) := fun v => by omega
  have hshR : ∀ v : Nat, ((((v + (BIAS_80 - B48) : Nat) : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) = (v : ℝ) - B48R := fun v => by
    rw [hshZ v, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  apply Complex.ext
  · dsimp only [cn48Val, n48Val]; rw [heqCN.1, hshR]
  · dsimp only [cn48Val, n48Val]; rw [heqCN.2, hshR]

private def sums7Get (sv : Sums7Vec) : Nat → OrderDecVec
  | 0 => sv.o0 | 1 => sv.o1 | 2 => sv.o2 | 3 => sv.o3 | 4 => sv.o4 | 5 => sv.o5 | _ => sv.o6

private theorem match_option_true_v53 {α : Type} {x : Option α}
    (h : (match x with | some _ => true | none => false) = true) : ∃ a, x = some a := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl⟩

/-- Complete decoded-slot specification of `decodeLeafChunks7_256` on a `256`-slot leaf `[lo, lo+256)`
    (covering both valid slots `lo + j = m + (K - 1)` and boundary padding slots!). -/
private theorem decodeLeafChunks7_256_spec {tcR halfDuR betaR hR_step : ℝ}
    {K M cIdx pConv wOrig lo wChunk maxL1 maxConvErr48 : Nat}
    {cRe cIm : Nat → Nat} {bins : Nat → Finset Nat} {pb : PackBundle} {ch : Chunks7} {sv : Sums7Vec}
    (hK1 : 1 ≤ K) (hKLe : K ≤ 65536) (hM1 : 1 ≤ M) (hMLe : M ≤ 65536) (hcIdx : cIdx < M)
    (hduAlpha : |2 * betaR - (2 * halfDuR) * hR_step| ≤ 2 / Q96R)
    (hpConv : pConv = ∑ j ∈ range (K + M - 1), (cRe j + cIm j * 2 ^ 88) * (2 ^ 264) ^ j)
    (hwConv : wOrig = Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul K KRON_SLOT)) 1) KRON_MASK264 * pConv)
    (hcBound : ∀ j < K + M - 1, cRe j ≤ KRON_BC2 ∧ cIm j ≤ KRON_BC2)
    (hcErr : ∀ j < K + M - 1,
      ‖cRealOf (cRe j) (cIm j) - expI (betaR * (((j : ℤ) - ((cIdx + K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2)‖ ≤ 4.05 / Q30R)
    (hst : ∀ r < 7, (pb.getSt r).Good tcR halfDuR betaR r K pb.slotInChunk bins)
    (hL1Le : ∀ r < 7, (pb.getSt r).l1A ≤ maxL1) (hmaxL1 : maxL1 ≤ Nat.shiftLeft 1000 30)
    (hCE : ∀ r < 7, (finalizeOrder K pConv (!Nat.beq pb.slotInChunk 0) (pb.getSt r)).convErr48 ≤ maxConvErr48)
    (hBinSum : ∀ r < 7, ∑ k ∈ range K, ‖binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ ≤ 580)
    (hsvK : sv.kB92_vec = Nat.mul ONES256_264 (Nat.add (Nat.mul (Nat.mul (Nat.mul 2 K) KRON_BA) KRON_BC) BIAS_Q92))
    (hsvO : ∀ r < 7, sums7Get sv r = mkOrderDecVec256
      (finalizeOrder K pConv (!Nat.beq pb.slotInChunk 0) (pb.getSt r)).sumARe
      (finalizeOrder K pConv (!Nat.beq pb.slotInChunk 0) (pb.getSt r)).sumAIm)
    (hSlice : ∀ j < 256,
      getSlot 264 j wChunk = getSlot 264 (lo + j) wOrig ∧
      ∀ r < 7, getSlot 264 j (chunks7Get ch r) =
        getSlot 264 (lo + j) (finalizeOrder K pConv (!Nat.beq pb.slotInChunk 0) (pb.getSt r)).bigProd) :
    let dec132 := decodeLeafChunks7_256 wChunk ch sv
    let c : Nat → Nat → ℂ := fun j r =>
      ⟨(((getSlot 132 (2 * j) (chunks7Get dec132 r) : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R,
       (((getSlot 132 (2 * j + 1) (chunks7Get dec132 r) : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R⟩
    (∀ r < 7, ∀ l, (l < 512 → getSlot 132 l (chunks7Get dec132 r) < 2 ^ 81) ∧
      (512 ≤ l → getSlot 132 l (chunks7Get dec132 r) = 0)) ∧
    (∃ aRe aIm : Nat → Nat → Nat,
      (∀ r < 7, ∑ k ∈ range K, ‖aRealOf (aRe r k) (aIm r k)‖ ≤ 1000) ∧
      (∀ r < 7, ∀ k < K,
        ‖aRealOf (aRe r k) (aIm r k) -
          expI (-betaR * (k : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ ≤
          ‖aRealOf (aRe r k) (aIm r k)‖ * (2.64 / Q30R) + 1.43 / Q30R + binSieveErr tcR (bins k)) ∧
      (∀ j < 256, K - 1 ≤ lo + j → ∀ r < 7,
        ‖c j r - ∑ k ∈ range K, aRealOf (aRe r k) (aIm r k) *
          cRealOf (if lo + j - k < K + M - 1 then cRe (lo + j - k) else 0)
                  (if lo + j - k < K + M - 1 then cIm (lo + j - k) else 0)‖ ≤ 1.42 / Q48R)) ∧
    (∀ j < 256, ∀ m < M, lo + j = m + (K - 1) → ∀ r < 7,
      let target := expI (betaR * (((m : ℤ) - (cIdx : ℤ) : ℤ) : ℝ) ^ 2) *
        ∑ k ∈ range K, expI (-(((m : ℤ) - (cIdx : ℤ) : ℤ) : ℝ) * (k : ℝ) * ((2 * halfDuR) * hR_step)) *
          binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r
      ‖c j r - target‖ ≤ (maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range K, binSieveErr tcR (bins k) ∧
      ‖c j r‖ ≤ 1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R) := by
  intro dec132 c
  let hasPartial := !Nat.beq pb.slotInChunk 0
  let o := fun r => finalizeOrder K pConv hasPartial (pb.getSt r)
  let kBaBc2 := Nat.mul (Nat.mul (Nat.mul 2 K) KRON_BA) KRON_BC
  have hfin : ∀ r < 7, ∃ aRe aIm : Nat → Nat,
      (∀ k < K, aRe k ≤ KRON_BA2 ∧ aIm k ≤ KRON_BA2) ∧
      (o r).sumARe = ∑ k ∈ range K, aRe k ∧ (o r).sumAIm = ∑ k ∈ range K, aIm k ∧
      (o r).l1A = ∑ k ∈ range K,
        ((if Nat.ble KRON_BA (aRe k) then Nat.sub (aRe k) KRON_BA else Nat.sub KRON_BA (aRe k)) +
         (if Nat.ble KRON_BA (aIm k) then Nat.sub (aIm k) KRON_BA else Nat.sub KRON_BA (aIm k))) ∧
      (o r).bigProd = Nat.mul (∑ k ∈ range K, (aRe k + aIm k * 2 ^ 88) * (2 ^ 264) ^ k) pConv ∧
      (∀ k < K,
        ‖aRealOf (aRe k) (aIm k) -
          expI (-betaR * (k : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ ≤
          ‖aRealOf (aRe k) (aIm k)‖ * (2.64 / Q30R) + 1.43 / Q30R + binSieveErr tcR (bins k)) := fun r hr => by
    obtain ⟨aRe, aIm, hba, hsR, hsI, hl1, hpkA, herr⟩ := orderPackState_finish_good_v53 hKLe (hst r hr)
    refine ⟨aRe, aIm, hba, hsR, hsI, hl1, ?_, herr⟩
    change Nat.mul ((pb.getSt r).finish hasPartial).1 pConv = _
    unfold OrderPackState.finish; dsimp only [hasPartial]; rw [hpkA]
  choose aRe aIm haB hsR hsI hl1 hbig haErr using hfin
  have hkBaLe : kBaBc2 ≤ 2 ^ 84 := by
    dsimp only [kBaBc2]; simp only [nat_mul_eq]; unfold KRON_BA KRON_BC; omega
  have hsumLe : ∀ r (hr : r < 7), (o r).sumARe ≤ 2 ^ 53 ∧ (o r).sumAIm ≤ 2 ^ 53 := fun r hr => by
    constructor
    · rw [hsR r hr]; calc _ ≤ ∑ _k ∈ range K, KRON_BA2 := Finset.sum_le_sum fun k hk => (haB r hr k (Finset.mem_range.mp hk)).1
        _ = K * KRON_BA2 := by simp
        _ ≤ 65536 * KRON_BA2 := Nat.mul_le_mul_right _ hKLe
        _ = 2 ^ 53 := by unfold KRON_BA2; decide
    · rw [hsI r hr]; calc _ ≤ ∑ _k ∈ range K, KRON_BA2 := Finset.sum_le_sum fun k hk => (haB r hr k (Finset.mem_range.mp hk)).2
        _ = K * KRON_BA2 := by simp
        _ ≤ 65536 * KRON_BA2 := Nat.mul_le_mul_right _ hKLe
        _ = 2 ^ 53 := by unfold KRON_BA2; decide
  have hwB : ∀ j < 256, getSlot 264 j wChunk % 2 ^ 88 ≤ 2 ^ 48 ∧ (getSlot 264 j wChunk / 2 ^ 88) % 2 ^ 88 ≤ 2 ^ 48 := fun j hj => by
    rw [(hSlice j hj).1, hwConv, hpConv]
    exact kron_ones_any_bound (s := lo + j) hK1 hKLe (fun i hi => (hcBound i hi).1) (fun i hi => (hcBound i hi).2)
  have hchB : ∀ r < 7, ∀ j < 256, getSlot 264 j (chunks7Get ch r) % 2 ^ 88 ≤ 2 ^ 85 ∧
      (getSlot 264 j (chunks7Get ch r) / 2 ^ 88) % 2 ^ 88 ≤ 2 ^ 86 ∧
      (getSlot 264 j (chunks7Get ch r) / 2 ^ 176) % 2 ^ 88 ≤ 2 ^ 85 := fun r hr j hj => by
    rw [(hSlice j hj).2 r hr, hbig r hr, hpConv]
    exact kron_slot_any_bound (s := lo + j) hK1 hKLe (fun k hk => (haB r hr k hk).1)
      (fun k hk => (haB r hr k hk).2) (fun i hi => (hcBound i hi).1) (fun i hi => (hcBound i hi).2)
  have hdecEq : ∀ r < 7, chunks7Get dec132 r = decodeOrder256_132
      (Nat.mul ONES256_264 (Nat.add kBaBc2 BIAS_Q92))
      (Nat.shiftLeft (Nat.land wChunk MASK88_256) 36)
      (Nat.shiftLeft (Nat.land (Nat.shiftRight wChunk KRON_SUB) MASK88_256) 36)
      (Nat.add (Nat.shiftLeft (Nat.land wChunk MASK88_256) 36) (Nat.shiftLeft (Nat.land (Nat.shiftRight wChunk KRON_SUB) MASK88_256) 36))
      (chunks7Get ch r) (mkOrderDecVec256 (o r).sumARe (o r).sumAIm) := fun r hr => by
    have h1 : chunks7Get dec132 r = decodeOrder256_132 sv.kB92_vec
        (Nat.shiftLeft (Nat.land wChunk MASK88_256) 36)
        (Nat.shiftLeft (Nat.land (Nat.shiftRight wChunk KRON_SUB) MASK88_256) 36)
        (Nat.add (Nat.shiftLeft (Nat.land wChunk MASK88_256) 36) (Nat.shiftLeft (Nat.land (Nat.shiftRight wChunk KRON_SUB) MASK88_256) 36))
        (chunks7Get ch r) (sums7Get sv r) := by
      dsimp only [dec132]; unfold decodeLeafChunks7_256; dsimp only; interval_cases r <;> simp only [chunks7Get, sums7Get]
    rw [h1, hsvK, hsvO r hr]
  have hslotSpec : ∀ r (hr : r < 7), ∀ j, _ := fun r hr =>
    decodeOrder256_132_slot_eq hkBaLe (hsumLe r hr).1 (hsumLe r hr).2 hwB (hchB r hr)
  have haSum1000 : ∀ r (hr : r < 7), ∑ k ∈ range K, ‖aRealOf (aRe r hr k) (aIm r hr k)‖ ≤ 1000 := fun r hr => by
    have hle : (o r).l1A ≤ 1000 * 2 ^ 30 := by
      have h1 : (o r).l1A ≤ maxL1 := hL1Le r hr
      have h2 : maxL1 ≤ 1000 * 2 ^ 30 := by simpa [nat_shiftLeft_mul] using hmaxL1
      omega
    exact (l1A_sum_norm_le_v53 (hl1 r hr)).trans (by rw [div_le_iff₀ Q30R_pos]; unfold Q30R; exact_mod_cast hle)
  have hcoordApprox : ∀ j < 256, K - 1 ≤ lo + j → ∀ r (hr : r < 7),
      |((c j r).re) - (∑ k ∈ range K, aRealOf (aRe r hr k) (aIm r hr k) *
        cRealOf (if lo + j - k < K + M - 1 then cRe (lo + j - k) else 0)
                (if lo + j - k < K + M - 1 then cIm (lo + j - k) else 0)).re| ≤ 1 / Q48R ∧
      |((c j r).im) - (∑ k ∈ range K, aRealOf (aRe r hr k) (aIm r hr k) *
        cRealOf (if lo + j - k < K + M - 1 then cRe (lo + j - k) else 0)
                (if lo + j - k < K + M - 1 then cIm (lo + j - k) else 0)).im| ≤ 1 / Q48R := fun j hj hloGe r hr => by
    have hsp := (hslotSpec r hr j).1 hj; rw [← hdecEq r hr] at hsp
    have hkg := kron_slot_general (s := lo + j) hK1 hKLe hloGe (fun k hk => (haB r hr k hk).1)
      (fun k hk => (haB r hr k hk).2) (fun i hi => (hcBound i hi).1) (fun i hi => (hcBound i hi).2)
    have hko := kron_ones_general (s := lo + j) hK1 hKLe hloGe (fun i hi => (hcBound i hi).1) (fun i hi => (hcBound i hi).2)
    dsimp only at hkg hko
    rw [← hpConv, ← hbig r hr, ← (hSlice j hj).2 r hr] at hkg
    rw [← hpConv, nat_mul_eq, ← hwConv, ← (hSlice j hj).1] at hko
    have hca := decodeOrder256_132_complex_approx
      (aRe := aRe r hr) (aIm := aIm r hr)
      (cRe := fun k => if lo + j - k < K + M - 1 then cRe (lo + j - k) else 0)
      (cIm := fun k => if lo + j - k < K + M - 1 then cIm (lo + j - k) else 0)
      hkg.1 hkg.2.1 hkg.2.2.1 hko.1 hko.2.1
      (by rw [← hsR r hr, ← hsI r hr]; exact hsp.1)
      (by rw [← hsR r hr, ← hsI r hr]; exact hsp.2.1)
    dsimp only at hca
    rw [← hsR r hr, ← hsI r hr, ← hsp.2.2.1, ← hsp.2.2.2.1] at hca
    exact hca
  refine ⟨fun r hr l => ?_, ⟨fun r => if hr : r < 7 then aRe r hr else fun _ => 0,
      fun r => if hr : r < 7 then aIm r hr else fun _ => 0,
      fun r hr => by simp only [hr, ↓reduceDIte]; exact haSum1000 r hr,
      fun r hr k hk => by simp only [hr, ↓reduceDIte]; exact haErr r hr k hk, ?_⟩, ?_⟩
  · have hsp := hslotSpec r hr (l / 2); rw [← hdecEq r hr] at hsp
    constructor
    · intro hl; have h1 := hsp.1 (by omega)
      rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show 2 * ((k + k) / 2) = k + k by omega] at h1; omega
      · rw [show 2 * ((2 * k + 1) / 2) + 1 = 2 * k + 1 by omega] at h1; omega
    · intro hl; have h1 := hsp.2 (by omega)
      rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show 2 * ((k + k) / 2) = k + k by omega] at h1; exact h1.1
      · rw [show 2 * ((2 * k + 1) / 2) + 1 = 2 * k + 1 by omega] at h1; exact h1.2
  · intro j hj hloGe r hr; simp only [hr, ↓reduceDIte]
    have hca := hcoordApprox j hj hloGe r hr
    set S : ℂ := ∑ k ∈ range K, aRealOf (aRe r hr k) (aIm r hr k) *
      cRealOf (if lo + j - k < K + M - 1 then cRe (lo + j - k) else 0)
              (if lo + j - k < K + M - 1 then cIm (lo + j - k) else 0)
    have hsq : ‖c j r - S‖ ^ 2 ≤ (1.42 / Q48R) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      have hre2 : ((c j r).re - S.re) ^ 2 ≤ (1 / Q48R) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hca.1 2
      have him2 : ((c j r).im - S.im) ^ 2 ≤ (1 / Q48R) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hca.2 2
      have h2le : 2 * (1 / Q48R) ^ 2 ≤ (1.42 / Q48R) ^ 2 := by
        rw [div_pow, div_pow, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg Q48R)
      nlinarith only [hre2, him2, h2le]
    nlinarith only [hsq, norm_nonneg (c j r - S), div_nonneg (by norm_num : (0 : ℝ) ≤ 1.42) Q48R_pos.le]
  · intro j hj m hm hloEq r hr target
    have hsp := (hslotSpec r hr j).1 hj; rw [← hdecEq r hr] at hsp
    have hfinSp := (finalizeOrder_spec hK1 hKLe hM1 hMLe hcIdx hduAlpha hpConv hcBound hcErr (hst r hr)
      ((hL1Le r hr).trans hmaxL1) (hBinSum r hr)).2.2.2 m hm
    dsimp only at hfinSp
    have hwOrig := kron_ones_extract hK1 hKLe hm (fun i hi => (hcBound i hi).1) (fun i hi => (hcBound i hi).2)
    dsimp only at hwOrig
    rw [nat_mul_eq, ← hpConv, ← hwConv, show m + K - 1 = m + (K - 1) by omega,
      ← getSlot_264_eq_land_shiftRight, ← hloEq, ← (hSlice j hj).1] at hwOrig
    have hm88 : KRON_MASK88 = 2 ^ 88 - 1 := by unfold KRON_MASK88; norm_num
    have hwReEq : getSlot 264 j wChunk % 2 ^ 88 = ∑ k ∈ range K, cRe (m + (K - 1) - k) := by
      have h1 := hwOrig.1; rw [hm88, nat_land_mask, hloEq] at h1; exact h1
    have hwImEq : getSlot 264 j wChunk / 2 ^ 88 = ∑ k ∈ range K, cIm (m + (K - 1) - k) := by
      have h1 := hwOrig.2; rw [nat_shiftRight_div, show KRON_SUB = 88 from rfl, hloEq] at h1; exact h1
    have hca := hcoordApprox j hj (by omega) r hr
    have hcEqCN := decodeLeaf_slot_eq_cn48 hKLe hm hloEq (getSlot_lt 264 j _) hwReEq hwImEq
      hcBound hcErr (haSum1000 r hr) hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hca.1 hca.2
    have hrawEq : getSlot 264 j (chunks7Get ch r) =
        Nat.land (Nat.shiftRight (o r).bigProd ((m + (K - 1)) * KRON_SLOT)) KRON_MASK264 := by
      rw [(hSlice j hj).2 r hr, hloEq, getSlot_264_eq_land_shiftRight]
    rw [hrawEq] at hcEqCN
    change c j r = _ at hcEqCN; rw [hcEqCN]
    have hceR : ((o r).convErr48 : ℝ) / Q48R ≤ (maxConvErr48 : ℝ) / Q48R :=
      div_le_div_of_nonneg_right (by exact_mod_cast hCE r hr) Q48R_pos.le
    have hl1R : ((o r).l1A : ℝ) / Q30R ≤ (maxL1 : ℝ) / Q30R :=
      div_le_div_of_nonneg_right (by exact_mod_cast hL1Le r hr) Q30R_pos.le
    exact ⟨by linarith only [hfinSp.1, hceR], by linarith only [hfinSp.2, hl1R]⟩

private theorem decodeLeafChunks7_256_spec_eq {tcR halfDuR betaR hR_step : ℝ}
    {K M cIdx pConv wOrig lo wChunk maxL1 maxConvErr48 : Nat}
    {cRe cIm : Nat → Nat} {bins : Nat → Finset Nat} {pb : PackBundle} {ch dec132 : Chunks7} {sv : Sums7Vec}
    (hK1 : 1 ≤ K) (hKLe : K ≤ 65536) (hM1 : 1 ≤ M) (hMLe : M ≤ 65536) (hcIdx : cIdx < M)
    (hduAlpha : |2 * betaR - (2 * halfDuR) * hR_step| ≤ 2 / Q96R)
    (hpConv : pConv = ∑ j ∈ range (K + M - 1), (cRe j + cIm j * 2 ^ 88) * (2 ^ 264) ^ j)
    (hwConv : wOrig = Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul K KRON_SLOT)) 1) KRON_MASK264 * pConv)
    (hcBound : ∀ j < K + M - 1, cRe j ≤ KRON_BC2 ∧ cIm j ≤ KRON_BC2)
    (hcErr : ∀ j < K + M - 1,
      ‖cRealOf (cRe j) (cIm j) - expI (betaR * (((j : ℤ) - ((cIdx + K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2)‖ ≤ 4.05 / Q30R)
    (hst : ∀ r < 7, (pb.getSt r).Good tcR halfDuR betaR r K pb.slotInChunk bins)
    (hL1Le : ∀ r < 7, (pb.getSt r).l1A ≤ maxL1) (hmaxL1 : maxL1 ≤ Nat.shiftLeft 1000 30)
    (hCE : ∀ r < 7, (finalizeOrder K pConv (!Nat.beq pb.slotInChunk 0) (pb.getSt r)).convErr48 ≤ maxConvErr48)
    (hBinSum : ∀ r < 7, ∑ k ∈ range K, ‖binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ ≤ 580)
    (hsvK : sv.kB92_vec = Nat.mul ONES256_264 (Nat.add (Nat.mul (Nat.mul (Nat.mul 2 K) KRON_BA) KRON_BC) BIAS_Q92))
    (hsvO : ∀ r < 7, sums7Get sv r = mkOrderDecVec256
      (finalizeOrder K pConv (!Nat.beq pb.slotInChunk 0) (pb.getSt r)).sumARe
      (finalizeOrder K pConv (!Nat.beq pb.slotInChunk 0) (pb.getSt r)).sumAIm)
    (hSlice : ∀ j < 256,
      getSlot 264 j wChunk = getSlot 264 (lo + j) wOrig ∧
      ∀ r < 7, getSlot 264 j (chunks7Get ch r) =
        getSlot 264 (lo + j) (finalizeOrder K pConv (!Nat.beq pb.slotInChunk 0) (pb.getSt r)).bigProd)
    (hdec : dec132 = decodeLeafChunks7_256 wChunk ch sv) :
    let c : Nat → Nat → ℂ := fun j r =>
      ⟨(((getSlot 132 (2 * j) (chunks7Get dec132 r) : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R,
       (((getSlot 132 (2 * j + 1) (chunks7Get dec132 r) : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R⟩
    (∀ r < 7, ∀ l, (l < 512 → getSlot 132 l (chunks7Get dec132 r) < 2 ^ 81) ∧
      (512 ≤ l → getSlot 132 l (chunks7Get dec132 r) = 0)) ∧
    (∃ aRe aIm : Nat → Nat → Nat,
      (∀ r < 7, ∑ k ∈ range K, ‖aRealOf (aRe r k) (aIm r k)‖ ≤ 1000) ∧
      (∀ r < 7, ∀ k < K,
        ‖aRealOf (aRe r k) (aIm r k) -
          expI (-betaR * (k : ℝ) ^ 2) * binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r‖ ≤
          ‖aRealOf (aRe r k) (aIm r k)‖ * (2.64 / Q30R) + 1.43 / Q30R + binSieveErr tcR (bins k)) ∧
      (∀ j < 256, K - 1 ≤ lo + j → ∀ r < 7,
        ‖c j r - ∑ k ∈ range K, aRealOf (aRe r k) (aIm r k) *
          cRealOf (if lo + j - k < K + M - 1 then cRe (lo + j - k) else 0)
                  (if lo + j - k < K + M - 1 then cIm (lo + j - k) else 0)‖ ≤ 1.42 / Q48R)) ∧
    (∀ j < 256, ∀ m < M, lo + j = m + (K - 1) → ∀ r < 7,
      let target := expI (betaR * (((m : ℤ) - (cIdx : ℤ) : ℤ) : ℝ) ^ 2) *
        ∑ k ∈ range K, expI (-(((m : ℤ) - (cIdx : ℤ) : ℤ) : ℝ) * (k : ℝ) * ((2 * halfDuR) * hR_step)) *
          binTarget tcR halfDuR (halfDuR + (k : ℝ) * (2 * halfDuR)) (bins k) r
      ‖c j r - target‖ ≤ (maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range K, binSieveErr tcR (bins k) ∧
      ‖c j r‖ ≤ 1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R) := by
  subst hdec
  exact decodeLeafChunks7_256_spec hK1 hKLe hM1 hMLe hcIdx hduAlpha hpConv hwConv hcBound hcErr
    hst hL1Le hmaxL1 hCE hBinSum hsvK hsvO hSlice

private theorem extAndCheckTreeV53_leaf_destruct {kM1 cIdx ν : Nat} {qp : WindowPhaseQuadPlan}
    {h96 halfDu96 dz48 biasCorrVec tNegQuarterHi48 baseErr48 errRS0_48 negThresh posThresh lo : Nat}
    {sv : Sums7Vec} {ms : List Nat} {wChunk : Nat} {ch : Chunks7} {wantNeg wantOut : Bool}
    {dec132 : Chunks7} (hdec : dec132 = decodeLeafChunks7_256 wChunk ch sv)
    (h : extAndCheckTreeV53 kM1 cIdx ν qp h96 halfDu96 dz48 biasCorrVec tNegQuarterHi48 baseErr48 errRS0_48
      negThresh posThresh sv (.leaf lo ms) wChunk ch wantNeg = some wantOut) :
    ((Nat.ble kM1 lo && listHasAtLeast4 ms) = false ∧
      checkLeafScalar132 kM1 cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48 lo dec132 wantNeg ms = some wantOut) ∨
    ((Nat.ble kM1 lo && listHasAtLeast4 ms) = true ∧
      let m0 := Nat.sub lo kM1
      ((Nat.blt m0 cIdx && Nat.ble cIdx (Nat.add m0 255)) = true ∧
        checkLeafScalar132 kM1 cIdx ν qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48 lo dec132 wantNeg ms = some wantOut) ∨
      ((Nat.blt m0 cIdx && Nat.ble cIdx (Nat.add m0 255)) = false ∧
        ∃ (zMid48 rawPack t0Bias omega0 : Nat),
          zMid48 = Nat.shiftRight (Nat.mul (Nat.mul h96 (if Nat.blt m0 cIdx then Nat.sub cIdx (Nat.add m0 128) else Nat.sub (Nat.add m0 128) cIdx)) halfDu96) 144 ∧
          rawPack = buildRawPack256 (Nat.blt m0 cIdx) zMid48 dz48 biasCorrVec dec132 ∧
          t0Bias = (let d0Abs := if Nat.blt m0 cIdx then Nat.sub cIdx m0 else Nat.sub m0 cIdx
                    Nat.add (if Nat.blt m0 cIdx then Nat.land (Nat.sub qp.c0TBias (Nat.add (Nat.mul qp.c1T96 d0Abs) (Nat.mul qp.c2T96 (Nat.mul d0Abs d0Abs)))) MASK96
                             else Nat.land (Nat.sub (Nat.add qp.c0TBias (Nat.mul qp.c1T96 d0Abs)) (Nat.mul qp.c2T96 (Nat.mul d0Abs d0Abs))) MASK96) BIAS_T) ∧
          omega0 = (let d0Abs := if Nat.blt m0 cIdx then Nat.sub cIdx m0 else Nat.sub m0 cIdx
                    if Nat.blt m0 cIdx then Nat.land (Nat.add qp.c1T96 (Nat.shiftLeft (Nat.mul qp.c2T96 d0Abs) 1)) MASK96
                    else Nat.land (Nat.sub (Nat.add BIAS_T qp.c1T96) (Nat.shiftLeft (Nat.mul qp.c2T96 d0Abs) 1)) MASK96) ∧
          checkLeafFastItemsV53 cIdx ν m0 qp h96 halfDu96 tNegQuarterHi48 baseErr48 errRS0_48
            negThresh posThresh t0Bias omega0 dec132 m0 rawPack wantNeg ms = some wantOut)) := by
  unfold extAndCheckTreeV53 at h
  change (if (Nat.ble kM1 lo && listHasAtLeast4 ms) = true then _ else _) = some wantOut at h
  rw [← hdec] at h
  cases hc1 : (Nat.ble kM1 lo && listHasAtLeast4 ms)
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl ⟨rfl, h⟩
  · simp only [hc1, ↓reduceIte] at h
    cases hc2 : (Nat.blt (Nat.sub lo kM1) cIdx && Nat.ble cIdx (Nat.add (Nat.sub lo kM1) 255))
    · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h
      exact Or.inr ⟨rfl, Or.inr ⟨hc2, _, _, _, _, rfl, rfl, rfl, rfl, h⟩⟩
    · simp only [hc2, ↓reduceIte] at h; exact Or.inr ⟨rfl, Or.inl ⟨hc2, h⟩⟩

/-- Helper 1 for `checkLeafV53_sound`: bounds `zMid48 ≤ 5 * 2^45` and the linearized degree-6
    polynomial `‖P0(j) + Δ(j) P1(j)‖ ≤ 820` for every slot `j < 256` (zero big-Nat constants). -/
private theorem checkLeafV53_zMid_and_poly {cert : OSWindowCert} {tp : WindowThetaPlan}
    {dz48 lo zMid48 : Nat} {cRe cIm : Nat → Nat} {bins : Nat → Finset Nat}
    {aRe aIm : Nat → Nat → Nat} {c : Nat → Nat → ℂ}
    (hShift : cert.tShift ≤ 80) (hduShift : cert.duShift ≤ 80)
    (hKLe : cert.K ≤ 65536) (hcIdx : cert.cIdx < cert.M) (hνLe : cert.ν ≤ 80000)
    (hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
    (htp : ThetaPlanValid cert tp)
    (hBinsPart :
      (∀ k < cert.K, ∀ n ∈ bins k, 1 ≤ n ∧ n ≤ cert.ν) ∧
      (∀ k1 < cert.K, ∀ k2 < cert.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
      (∀ n, 1 ≤ n → n ≤ cert.ν → ∃ k < cert.K, n ∈ bins k))
    (hBinsScaled : ∀ k < cert.K, ∀ n ∈ bins k,
      |(Real.log n - (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2)))) / (duR cert / 2)| ≤ 1.002)
    (hcErr : ∀ j < cert.K + cert.M - 1,
      let halfAlpha96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      ‖cRealOf (cRe j) (cIm j) - expI (((halfAlpha96 : ℝ) / Q96R) *
        (((j : ℤ) - ((cert.cIdx + cert.K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2)‖ ≤ 4.05 / Q30R)
    (hmaxZ : Nat.add (Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
        (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)))
        (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)) 144) 2 ≤ Nat.shiftRight Q48 1)
    (hdzEq : dz48 = Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
      (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)) 144)
    (hGuards : V53CertGuards cert)
    (hkLo : cert.K - 1 ≤ lo) (hm0Lt : Nat.sub lo (Nat.sub cert.K 1) < cert.M)
    (hNoCross : (Nat.blt (Nat.sub lo (Nat.sub cert.K 1)) cert.cIdx &&
      Nat.ble cert.cIdx (Nat.add (Nat.sub lo (Nat.sub cert.K 1)) 255)) = false)
    (hzMidEq :
      let m0 := Nat.sub lo (Nat.sub cert.K 1)
      zMid48 = Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
        (if Nat.blt m0 cert.cIdx then Nat.sub cert.cIdx (Nat.add m0 128) else Nat.sub (Nat.add m0 128) cert.cIdx))
        (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)) 144)
    (haL1 : ∀ r < 7, ∑ k ∈ range cert.K, ‖aRealOf (aRe r k) (aIm r k)‖ ≤ 1000)
    (haErr : ∀ r < 7, ∀ k < cert.K,
      let halfAlpha96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      ‖aRealOf (aRe r k) (aIm r k) -
        expI (-((halfAlpha96 : ℝ) / Q96R) * (k : ℝ) ^ 2) *
          binTarget (tCenter cert) (duR cert / 2) (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2))) (bins k) r‖ ≤
        ‖aRealOf (aRe r k) (aIm r k)‖ * (2.64 / Q30R) + 1.43 / Q30R + binSieveErr (tCenter cert) (bins k))
    (hdecApp : ∀ j < 256, cert.K - 1 ≤ lo + j → ∀ r < 7,
      ‖c j r - ∑ k ∈ range cert.K, aRealOf (aRe r k) (aIm r k) *
        cRealOf (if lo + j - k < cert.K + cert.M - 1 then cRe (lo + j - k) else 0)
                (if lo + j - k < cert.K + cert.M - 1 then cIm (lo + j - k) else 0)‖ ≤ 1.42 / Q48R) :
    let dNeg := Nat.blt (Nat.sub lo (Nat.sub cert.K 1)) cert.cIdx
    let z0 : ℝ := if dNeg then -((zMid48 : ℝ) / Q48R) else (zMid48 : ℝ) / Q48R
    zMid48 ≤ 5 * 2 ^ 45 ∧
    ∀ j < 256,
      (∀ r < 7, ‖c j r‖ ≤ 2900) ∧
      ‖(∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c j r) +
        (((((j : ℝ) - 128) * ((dz48 : ℝ) / Q48R) : ℝ) : ℂ) *
          ∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c j (r + 1))‖ ≤ 820 := by
  let m0 := Nat.sub lo (Nat.sub cert.K 1)
  let h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
  let halfDu96 := Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1
  let dNeg := Nat.blt m0 cert.cIdx
  let mMid := Nat.add m0 128
  let dMidAbs := if dNeg then Nat.sub cert.cIdx mMid else Nat.sub mMid cert.cIdx
  have hdzGuard : 128 * dz48 + 2 ≤ Q48 / 16 := by rw [hdzEq]; exact hGuards.hDz
  have hzMidLe : zMid48 ≤ 5 * 2 ^ 45 := by
    let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
    have hmaxZ' : Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96) 144 + 2 ≤ Q48 / 2 := by
      have hq : Nat.shiftRight Q48 1 = Q48 / 2 := by rw [nat_shiftRight_div, pow_one]
      simpa only [hq, nat_add_eq] using hmaxZ
    by_cases hlt : m0 < cert.cIdx
    · have hblt : Nat.blt m0 cert.cIdx = true := Nat.blt_eq.mpr hlt
      have hcGt : m0 + 255 < cert.cIdx := by
        change (m0.blt cert.cIdx && cert.cIdx.ble (m0.add 255)) = false at hNoCross
        simp only [hblt, Bool.true_and] at hNoCross
        have : ¬(cert.cIdx ≤ m0 + 255) := fun hc => by rw [nat_add_eq, Nat.ble_eq.mpr hc] at hNoCross; cases hNoCross
        omega
      have hdLe : dMidAbs ≤ maxDeltaIdx := by
        dsimp only [dMidAbs, dNeg, mMid, maxDeltaIdx]
        simp only [hblt, ↓reduceIte, nat_sub_eq, nat_add_eq]; omega
      have h1 : zMid48 ≤ Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96) 144 := by
        rw [hzMidEq, nat_shiftRight_div _ 144, nat_shiftRight_div _ 144]
        change Nat.mul (Nat.mul h96 dMidAbs) halfDu96 / 2 ^ 144 ≤ Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96 / 2 ^ 144
        exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdLe))
      unfold Q48 at hmaxZ'; omega
    · have hblt : Nat.blt m0 cert.cIdx = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
      have hdLe : dMidAbs ≤ maxDeltaIdx + 128 := by
        dsimp only [dMidAbs, dNeg, mMid, maxDeltaIdx]
        simp only [hblt, Bool.false_eq_true, ↓reduceIte, nat_sub_eq, nat_add_eq]; omega
      have hprod : Nat.mul (Nat.mul h96 dMidAbs) halfDu96 ≤
          Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96 + 128 * Nat.mul h96 halfDu96 := by
        simp only [nat_mul_eq]
        calc h96 * dMidAbs * halfDu96 ≤ h96 * (maxDeltaIdx + 128) * halfDu96 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdLe)
          _ = h96 * maxDeltaIdx * halfDu96 + 128 * (h96 * halfDu96) := by ring
      have hdzUb : Nat.mul h96 halfDu96 < (dz48 + 1) * 2 ^ 144 := by
        have h1 : Nat.mul h96 halfDu96 / 2 ^ 144 = dz48 := by rw [hdzEq, nat_shiftRight_div]
        have := Nat.lt_div_mul_add (a := Nat.mul h96 halfDu96) (b := 2 ^ 144) (Nat.pow_pos (by decide : 0 < 2))
        rw [h1] at this; linarith only [this]
      have hdiv : zMid48 ≤ Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96) 144 + 128 * dz48 + 129 := by
        rw [hzMidEq, nat_shiftRight_div _ 144, nat_shiftRight_div _ 144]
        change Nat.mul (Nat.mul h96 dMidAbs) halfDu96 / 2 ^ 144 ≤
          Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96 / 2 ^ 144 + 128 * dz48 + 129
        have h2 : Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96 <
            (Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96 / 2 ^ 144 + 1) * 2 ^ 144 := by
          have := Nat.lt_div_mul_add (a := Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96) (b := 2 ^ 144) (Nat.pow_pos (by decide : 0 < 2))
          linarith only [this]
        have htot : Nat.mul (Nat.mul h96 dMidAbs) halfDu96 <
            (Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96 / 2 ^ 144 + 128 * dz48 + 130) * 2 ^ 144 := by
          nlinarith only [hprod, h2, hdzUb]
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mpr htot)
      unfold Q48 at hmaxZ' hdzGuard; omega
  have hPadR : 256 * (2 * (duR cert / 2)) ≤ 5 ∨ cert.ν ≤ 5625 := by
    rcases hGuards.hPad with h1 | h2
    · left; rw [show 2 * (duR cert / 2) = duR cert by ring]; unfold duR
      rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2)))]
      exact_mod_cast h1
    · exact Or.inr h2
  have hBinsLog256 : ∀ k < cert.K, k < 256 → 256 * (2 * (duR cert / 2)) ≤ 5 → ∀ n ∈ bins k, Real.log n ≤ 5.5 := by
    intro k hk hk256 h256 n hn
    have hduPos : 0 < duR cert / 2 := by
      rw [← (h96_halfDu96_R_v53 hShift hduShift).2]
      exact div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hHalfDuLb)) Q96R_pos
    have hsc := hBinsScaled k hk n hn
    rw [abs_div, abs_of_pos hduPos, div_le_iff₀ hduPos] at hsc
    have hkR : (k : ℝ) ≤ 255 := by exact_mod_cast (show k ≤ 255 by omega)
    have hhdLe : duR cert / 2 ≤ 5 / 512 := by linarith only [h256]
    have h1 := (abs_le.mp hsc).2
    nlinarith only [h1, hkR, hhdLe, hduPos]
  let cReExt : Nat → Nat := fun j => if j < cert.K + cert.M - 1 then cRe j else 0
  let cImExt : Nat → Nat := fun j => if j < cert.K + cert.M - 1 then cIm j else 0
  have hcExtNorm : ∀ j, (j < cert.K + cert.M - 1 → ‖cRealOf (cReExt j) (cImExt j)‖ ≤ 1.01) ∧
      (cert.K + cert.M - 1 ≤ j → ‖cRealOf (cReExt j) (cImExt j)‖ ≤ 2.83) := fun j => by
    constructor
    · intro hj; dsimp only [cReExt, cImExt]; simp only [hj, ↓reduceIte]
      have hq : (4.05 : ℝ) / Q30R ≤ 0.01 := by unfold Q30R; norm_num
      have hce := hcErr j hj
      dsimp only at hce
      set θ : ℝ := (((Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1 : Nat) : ℝ) / Q96R) *
        (((j : ℤ) - ((cert.cIdx + cert.K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2
      change ‖cRealOf (cRe j) (cIm j) - expI θ‖ ≤ 4.05 / Q30R at hce
      linarith only [norm_sub_norm_le (cRealOf (cRe j) (cIm j)) (expI θ), hce, norm_expI θ, hq]
    · intro hj; dsimp only [cReExt, cImExt]; simp only [Nat.not_lt.mpr hj, ↓reduceIte]
      have h0 : cRealOf 0 0 = ⟨-2, -2⟩ := by unfold cRealOf KRON_BC Q30R; apply Complex.ext <;> norm_num
      rw [h0]; have hsq : ‖(⟨-2, -2⟩ : ℂ)‖ ^ 2 ≤ (2.83 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
      nlinarith only [hsq, norm_nonneg (⟨-2, -2⟩ : ℂ)]
  refine ⟨hzMidLe, fun j hj => ?_⟩
  let z0 : ℝ := if dNeg then -((zMid48 : ℝ) / Q48R) else (zMid48 : ℝ) / Q48R
  have hz0Le : |z0| ≤ 5 / 8 := by
    have h1 : (zMid48 : ℝ) / Q48R ≤ 5 / 8 := by
      rw [div_le_div_iff₀ Q48R_pos (by norm_num : (0 : ℝ) < 8), show (Q48R : ℝ) = (Q48 : ℝ) from rfl]
      exact_mod_cast (show zMid48 * 8 ≤ 5 * Q48 by unfold Q48; omega)
    dsimp only [z0]
    cases dNeg <;> simp only [Bool.false_eq_true, ite_false, ite_true, abs_neg] <;>
      rwa [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)]
  have hΔLe : |((j : ℝ) - 128) * ((dz48 : ℝ) / Q48R)| ≤ 1 / 16 := by
    have hj128 : |(j : ℝ) - 128| ≤ 128 := by
      have hlt : (j : ℝ) ≤ 256 := by exact_mod_cast hj.le
      rw [abs_le]; constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) j, hlt]
    have hdz16 : 128 * ((dz48 : ℝ) / Q48R) ≤ 1 / 16 := by
      rw [← mul_div_assoc, div_le_div_iff₀ Q48R_pos (by norm_num : (0 : ℝ) < 16), one_mul, show (Q48R : ℝ) = (Q48 : ℝ) from rfl]
      exact_mod_cast (show 128 * dz48 * 16 ≤ Q48 by unfold Q48 at hdzGuard ⊢; omega)
    rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)]
    exact (mul_le_mul_of_nonneg_right hj128 (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)).trans hdz16
  have hduPos : 0 < duR cert / 2 := by
    rw [← (h96_halfDu96_R_v53 hShift hduShift).2]
    exact div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hHalfDuLb)) Q96R_pos
  have htc0 : 0 ≤ tCenter cert := by unfold tCenter gridPoint; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have htcLe : tCenter cert ≤ 40000000001 :=
    ((gridPoint_mono cert (Nat.le_sub_one_of_lt hcIdx)).trans htp.htEndLe).trans (by norm_num)
  exact leaf_poly_norm_bound (s := lo + j) (c := c j) (z0 := z0) hKLe hνLe htc0 htcLe hduPos hz0Le hΔLe
    (by omega) (by rw [nat_sub_eq, nat_sub_eq] at hm0Lt; omega) hPadR hBinsPart hBinsScaled hBinsLog256
    haL1 haErr hcExtNorm (hdecApp j hj (by omega))

/-- Helper 2 for `checkLeafV53_sound`: soundness of the `256`-slot vectorized fast branch
    given an opaque `rawPack` satisfying `hrawPackSpec` (zero big-Nat constants). -/
private theorem checkLeafV53_fast_branch {cert : OSWindowCert} {tp : WindowThetaPlan}
    {qp : WindowPhaseQuadPlan} {tNegQuarterHi48 baseErr48 errRS0_48 dz48
    leafPolyErr48 maxAmp48 phaseErrTotal48 phaseMulErr48 fastBound halfBound negThresh posThresh
    maxL1 maxConvErr48 lo m0 zMid48 rawPack t0Bias omega0 : Nat}
    {bins : Nat → Finset Nat} {dec132 : Chunks7} {ms : List Nat} {wantNeg wantOut : Bool}
    {c : Nat → Nat → ℂ}
    (hShift : cert.tShift ≤ 80) (hduShift : cert.duShift ≤ 80)
    (hMLe : cert.M ≤ 65536) (hcIdx : cert.cIdx < cert.M) (hνLe : cert.ν ≤ 80000)
    (hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
    (htp : ThetaPlanValid cert tp) (hqpTc : qp.tc96 = tp.tc96)
    (hqpC0 : BIAS_T ≤ qp.c0TBias) (hqpC2 : qp.c2T96 ≤ 2 ^ 100)
    (hqpAll : ∀ m < cert.M,
      let dNeg := Nat.blt m cert.cIdx
      let dAbs := if dNeg then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx
      let lin := Nat.mul qp.c1T96 dAbs
      let quad := Nat.mul qp.c2T96 (Nat.mul dAbs dAbs)
      let turns96 :=
        if dNeg then Nat.land (Nat.sub qp.c0TBias (Nat.add lin quad)) MASK96
        else Nat.land (Nat.sub (Nat.add qp.c0TBias lin) quad) MASK96
      let dInt : ℝ := (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ)
      let halfAlpha96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      let φEx : ℝ := riemannSiegelThetaApproximant 2 0 (gridPoint cert m) -
        (dInt * hR cert) * (duR cert / 2) - ((halfAlpha96 : ℝ) / Q96R) * dInt ^ 2
      Nat.add lin quad < BIAS_T ∧ turns96 < 2 ^ 96 ∧
      ∃ k : ℤ, |2 * Real.pi * ((turns96 : ℝ) / Q96R) - (φEx - 2 * Real.pi * (k : ℝ))| ≤
        (qp.phaseErr48 : ℝ) / Q48R)
    (hRS : ∀ m < cert.M,
      let tR := gridPoint cert m
      let T := tR / (2 * Real.pi)
      16 ≤ T ∧ ⌊Real.sqrt T⌋₊ = cert.ν ∧
      T ^ (-(1 / 4) : ℝ) ≤ (tNegQuarterHi48 : ℝ) / Q48R ∧
      hardyZErrorBoundRS₀ tR ≤ (errRS0_48 : ℝ) / Q48R)
    (hBinsPart :
      (∀ k < cert.K, ∀ n ∈ bins k, 1 ≤ n ∧ n ≤ cert.ν) ∧
      (∀ k1 < cert.K, ∀ k2 < cert.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
      (∀ n, 1 ≤ n → n ≤ cert.ν → ∃ k < cert.K, n ∈ bins k))
    (hBinsGap : ∀ k < cert.K, ∀ n ∈ bins k,
      |Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)| ≤
        ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((n - 1 : Nat) : ℝ) / Q96R)
    (hmaxL1 : maxL1 ≤ Nat.shiftLeft 1000 30)
    (hmaxZ : Nat.add (Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
        (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)))
        (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)) 144) 2 ≤ Nat.shiftRight Q48 1)
    (hBaseEq :
      let h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
      let maxGap96 := Nat.shiftLeft cert.maxGap80 16
      let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
      let maxGapZ48 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) maxGap96) 144) 2
      let taylorRad48 := Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) (zPow48Hi maxGapZ48 7 Q48)) 5040) 4
      let tcInt := Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift
      let sieveErr48 := Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
        (Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096
      baseErr48 = Nat.add (Nat.add (Nat.add taylorRad48 (Nat.mul 6 maxConvErr48)) sieveErr48) 256)
    (hConvGe : 524288 ≤ maxConvErr48)
    (hdzEq : dz48 = Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
      (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)) 144)
    (hdzGuard : 128 * dz48 + 2 ≤ Q48 / 16)
    (hFastEq :
      let maxDz128 := Nat.add (Nat.shiftLeft dz48 7) 2
      let dzSq48 := Nat.shiftRight (Nat.mul maxDz128 maxDz128) 48
      leafPolyErr48 = Nat.add (Nat.shiftRight (Nat.mul dzSq48 (Nat.add maxL1 (Nat.shiftLeft 1 30))) 29) 512 ∧
      maxAmp48 = Nat.add (Nat.shiftLeft maxL1 20) Q48 ∧
      phaseErrTotal48 = Nat.add qp.phaseErr48 (Nat.shiftLeft 1 27) ∧
      phaseMulErr48 = Nat.add (Nat.shiftRight (Nat.mul maxAmp48 phaseErrTotal48) 47) 16 ∧
      fastBound = Nat.add (Nat.add (Nat.add baseErr48 leafPolyErr48) phaseMulErr48)
        (Nat.add (Nat.mul 3 tNegQuarterHi48) errRS0_48) ∧
      halfBound = Nat.add (Nat.shiftRight fastBound 1) 2 ∧
      halfBound < VB ∧
      negThresh = Nat.sub VB halfBound ∧
      posThresh = Nat.add VB halfBound)
    (hm0Eq : m0 = Nat.sub lo (Nat.sub cert.K 1)) (hkLo : cert.K - 1 ≤ lo) (hm0Lt : m0 < cert.M)
    (hNoCross : (Nat.blt m0 cert.cIdx && Nat.ble cert.cIdx (Nat.add m0 255)) = false)
    (hzMidEq :
      let dNeg0 := Nat.blt m0 cert.cIdx
      let dMidAbs := if dNeg0 then Nat.sub cert.cIdx (Nat.add m0 128) else Nat.sub (Nat.add m0 128) cert.cIdx
      zMid48 = Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)) dMidAbs)
        (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)) 144)
    (hzMidLe : zMid48 ≤ 5 * 2 ^ 45)
    (ht0BiasEq :
      t0Bias = (let d0Abs := if Nat.blt m0 cert.cIdx then Nat.sub cert.cIdx m0 else Nat.sub m0 cert.cIdx
                Nat.add (if Nat.blt m0 cert.cIdx then Nat.land (Nat.sub qp.c0TBias (Nat.add (Nat.mul qp.c1T96 d0Abs) (Nat.mul qp.c2T96 (Nat.mul d0Abs d0Abs)))) MASK96
                         else Nat.land (Nat.sub (Nat.add qp.c0TBias (Nat.mul qp.c1T96 d0Abs)) (Nat.mul qp.c2T96 (Nat.mul d0Abs d0Abs))) MASK96) BIAS_T))
    (homega0Eq :
      omega0 = (let d0Abs := if Nat.blt m0 cert.cIdx then Nat.sub cert.cIdx m0 else Nat.sub m0 cert.cIdx
                if Nat.blt m0 cert.cIdx then Nat.land (Nat.add qp.c1T96 (Nat.shiftLeft (Nat.mul qp.c2T96 d0Abs) 1)) MASK96
                else Nat.land (Nat.sub (Nat.add BIAS_T qp.c1T96) (Nat.shiftLeft (Nat.mul qp.c2T96 d0Abs) 1)) MASK96))
    (hMemM : ∀ m ∈ ms, m < cert.M)
    (hB : ∀ m ∈ ms, lo ≤ m + (cert.K - 1) ∧ m + (cert.K - 1) < lo + 256)
    (hPair : List.Pairwise (· < ·) ms)
    (hcEq : ∀ j < 256, ∀ r < 7,
      (c j r).re = (((getSlot 132 (2 * j) (chunks7Get dec132 r) : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R ∧
      (c j r).im = (((getSlot 132 (2 * j + 1) (chunks7Get dec132 r) : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R)
    (hvalidSlot : ∀ j < 256, ∀ m < cert.M, lo + j = m + (cert.K - 1) → ∀ r < 7,
      let halfAlpha96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      let betaR := (halfAlpha96 : ℝ) / Q96R
      let target := expI (betaR * (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) ^ 2) *
        ∑ k ∈ range cert.K, expI (-(((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) * (k : ℝ) * ((2 * (duR cert / 2)) * hR cert)) *
          binTarget (tCenter cert) (duR cert / 2) (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2))) (bins k) r
      ‖c j r - target‖ ≤ (maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range cert.K, binSieveErr (tCenter cert) (bins k) ∧
      ‖c j r‖ ≤ 1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R)
    (hleafPoly : ∀ j < 256,
      let z0 : ℝ := if Nat.blt m0 cert.cIdx then -((zMid48 : ℝ) / Q48R) else (zMid48 : ℝ) / Q48R
      let P0 : ℂ := ∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c j r
      let P1 : ℂ := ∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c j (r + 1)
      ‖P0 + ((((j : ℝ) - 128) * ((dz48 : ℝ) / Q48R) : ℝ) : ℂ) * P1‖ ≤ 820)
    (hrawPackSpec : ∀ j < 256, m0 + j < cert.M →
      let raw := Nat.land (Nat.shiftRight rawPack (j * KRON_SLOT)) MASK128
      let rawRe := Nat.land raw MASK64
      let rawIm := Nat.shiftRight raw 64
      let rawC : ℂ := ⟨(((rawRe : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R, (((rawIm : ℤ) - (VB : ℤ) : ℤ) : ℝ) / Q48R⟩
      let z0 : ℝ := if Nat.blt m0 cert.cIdx then -((zMid48 : ℝ) / Q48R) else (zMid48 : ℝ) / Q48R
      let P0 : ℂ := ∑ r ∈ range 7, ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c j r
      let P1 : ℂ := ∑ r ∈ range 6, (-Complex.I) * ((-Complex.I * (z0 : ℂ)) ^ r / (Nat.factorial r : ℂ)) * c j (r + 1)
      ‖rawC - (P0 + ((((j : ℝ) - 128) * ((dz48 : ℝ) / Q48R) : ℝ) : ℂ) * P1)‖ ≤
        1.42 * (10 * 1011 + 15) / Q48R)
    (hLeafFast : checkLeafFastItemsV53 cert.cIdx cert.ν m0 qp
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
      (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
      tNegQuarterHi48 baseErr48 errRS0_48 negThresh posThresh t0Bias omega0 dec132 m0 rawPack wantNeg ms = some wantOut) :
    wantOut = xor wantNeg (ms.length % 2 == 1) ∧
    ∀ (i : Nat) (hi : i < ms.length),
      if xor wantNeg (i % 2 == 1) then Zeta.hardyZ (gridPoint cert ms[i]) < 0 else 0 < Zeta.hardyZ (gridPoint cert ms[i]) := by
  exact checkLeafFastItemsV53_sound (rawPack := rawPack) ms m0 rawPack wantNeg wantOut le_rfl
    (by simp only [Nat.sub_self, Nat.zero_mul]; rfl)
    (fun m hm => by have := hB m hm; rw [hm0Eq, nat_sub_eq, nat_sub_eq]; omega) hPair
    (fun m hm wn hok => by
      have hmLt := hMemM m hm; have hbm := hB m hm
      have hm0m : m0 ≤ m := by rw [hm0Eq, nat_sub_eq, nat_sub_eq]; omega
      have hdLt : m - m0 < 256 := by rw [hm0Eq, nat_sub_eq, nat_sub_eq]; omega
      have hqp0 := hqpAll m0 hm0Lt; have hqpM := hqpAll m hmLt
      have hBT : BIAS_T = 2 ^ 128 := by unfold BIAS_T; rw [nat_shiftLeft_mul, one_mul]
      have hrec := v53_phase_recenter_exact qp cert.cIdx m0 m hm0m hdLt hNoCross hqpC0 hqp0.1 hqpM.1
        (by
          have hd0 : (if Nat.blt m0 cert.cIdx then Nat.sub cert.cIdx m0 else Nat.sub m0 cert.cIdx) ≤ 2 ^ 16 := by
            split_ifs <;> (rw [nat_sub_eq]; omega)
          have h1 : Nat.shiftLeft (Nat.mul qp.c2T96 (if Nat.blt m0 cert.cIdx then Nat.sub cert.cIdx m0 else Nat.sub m0 cert.cIdx)) 1 =
              2 * (qp.c2T96 * (if Nat.blt m0 cert.cIdx then Nat.sub cert.cIdx m0 else Nat.sub m0 cert.cIdx)) := by
            rw [nat_shiftLeft_mul, nat_mul_eq]; ring
          dsimp only; rw [h1, hBT]
          calc 2 * (qp.c2T96 * _) ≤ 2 * (2 ^ 100 * 2 ^ 16) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hqpC2 hd0)
            _ = 2 ^ 117 := by rw [← pow_add, ← pow_succ']
            _ ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by decide))
        (by
          rw [nat_mul_eq, nat_mul_eq, hBT]
          have hd256 : m - m0 ≤ 2 ^ 8 := by omega
          calc (m - m0) * (m - m0) * qp.c2T96 ≤ 2 ^ 8 * 2 ^ 8 * 2 ^ 100 :=
                Nat.mul_le_mul (Nat.mul_le_mul hd256 hd256) hqpC2
            _ = 2 ^ 116 := by rw [← pow_add, ← pow_add]
            _ ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by decide))
      have hrec' :
          let d := Nat.sub m m0
          let turnsLeaf := Nat.land (Nat.sub (Nat.add t0Bias (Nat.mul d omega0)) (Nat.mul (Nat.mul d d) qp.c2T96)) MASK96
          let dNegM := Nat.blt m cert.cIdx
          let dAbsM := if dNegM then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx
          let turnsDirect :=
            if dNegM then Nat.land (Nat.sub qp.c0TBias (Nat.add (Nat.mul qp.c1T96 dAbsM) (Nat.mul qp.c2T96 (Nat.mul dAbsM dAbsM)))) MASK96
            else Nat.land (Nat.sub (Nat.add qp.c0TBias (Nat.mul qp.c1T96 dAbsM)) (Nat.mul qp.c2T96 (Nat.mul dAbsM dAbsM))) MASK96
          turnsLeaf = turnsDirect ∧ dNegM = Nat.blt m0 cert.cIdx := by
        dsimp only; rw [ht0BiasEq, homega0Eq]; exact hrec
      have hrawM := hrawPackSpec (m - m0) hdLt (by omega)
      exact checkOneSampleV53_sound (c := c (m - m0)) (zMid48 := zMid48)
        hmLt hm0m hdLt hNoCross hShift hduShift hcIdx hνLe hHalfDuLb htp hqpTc ⟨hqpM.2.1, hqpM.2.2⟩
        hrec' (hRS m hmLt) hBinsPart hBinsGap hmaxL1 hmaxZ hBaseEq hConvGe hdzEq hdzGuard hzMidEq hzMidLe
        hFastEq (hcEq (m - m0) hdLt)
        (fun r hr => by
          simpa only [show 2 * (duR cert / 2) = duR cert by ring] using
            hvalidSlot (m - m0) hdLt m hmLt (by rw [hm0Eq, nat_sub_eq, nat_sub_eq] at hm0m ⊢; omega) r hr)
        ⟨hrawM, hleafPoly (m - m0) hdLt⟩ hok)
    hLeafFast

/-- Leaf-level soundness of `extAndCheckTreeV53` on `.leaf lo ms`: dispatches scalar fallback
    leaves (`lo < K - 1`, `< 4` samples, or crossing `cIdx`) and `256`-slot vectorized fast leaves. -/
private theorem checkLeafV53_sound {cert : OSWindowCert} {tp : WindowThetaPlan}
    {qp : WindowPhaseQuadPlan} {pb : PackBundle} {sv : Sums7Vec}
    {tNegQuarterHi48 baseErr48 errRS0_48 dz48 biasCorrVec leafPolyErr48 maxAmp48 phaseErrTotal48 phaseMulErr48
    fastBound halfBound negThresh posThresh pConv wOrig maxL1 maxConvErr48 lo wChunk : Nat}
    {cRe cIm : Nat → Nat} {bins : Nat → Finset Nat} {ch : Chunks7}
    {ms : List Nat} {wantNeg wantOut : Bool}
    (hShift : cert.tShift ≤ 80) (hduShift : cert.duShift ≤ 80)
    (hK1 : 1 ≤ cert.K) (hKLe : cert.K ≤ 65536) (hM1 : 1 ≤ cert.M) (hMLe : cert.M ≤ 65536)
    (hcIdx : cert.cIdx < cert.M) (hνLe : cert.ν ≤ 80000)
    (hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
    (htp : ThetaPlanValid cert tp) (hqpTc : qp.tc96 = tp.tc96)
    (hqpC0 : BIAS_T ≤ qp.c0TBias) (hqpC2 : qp.c2T96 ≤ 2 ^ 100)
    (hqpAll : ∀ m < cert.M,
      let dNeg := Nat.blt m cert.cIdx
      let dAbs := if dNeg then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx
      let lin := Nat.mul qp.c1T96 dAbs
      let quad := Nat.mul qp.c2T96 (Nat.mul dAbs dAbs)
      let turns96 :=
        if dNeg then Nat.land (Nat.sub qp.c0TBias (Nat.add lin quad)) MASK96
        else Nat.land (Nat.sub (Nat.add qp.c0TBias lin) quad) MASK96
      let dInt : ℝ := (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ)
      let halfAlpha96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      let φEx : ℝ := riemannSiegelThetaApproximant 2 0 (gridPoint cert m) -
        (dInt * hR cert) * (duR cert / 2) - ((halfAlpha96 : ℝ) / Q96R) * dInt ^ 2
      Nat.add lin quad < BIAS_T ∧ turns96 < 2 ^ 96 ∧
      ∃ k : ℤ, |2 * Real.pi * ((turns96 : ℝ) / Q96R) - (φEx - 2 * Real.pi * (k : ℝ))| ≤
        (qp.phaseErr48 : ℝ) / Q48R)
    (hRS : ∀ m < cert.M,
      let tR := gridPoint cert m
      let T := tR / (2 * Real.pi)
      16 ≤ T ∧ ⌊Real.sqrt T⌋₊ = cert.ν ∧
      T ^ (-(1 / 4) : ℝ) ≤ (tNegQuarterHi48 : ℝ) / Q48R ∧
      hardyZErrorBoundRS₀ tR ≤ (errRS0_48 : ℝ) / Q48R)
    (hBinsPart :
      (∀ k < cert.K, ∀ n ∈ bins k, 1 ≤ n ∧ n ≤ cert.ν) ∧
      (∀ k1 < cert.K, ∀ k2 < cert.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
      (∀ n, 1 ≤ n → n ≤ cert.ν → ∃ k < cert.K, n ∈ bins k))
    (hBinsGap : ∀ k < cert.K, ∀ n ∈ bins k,
      |Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)| ≤
        ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((n - 1 : Nat) : ℝ) / Q96R)
    (hBinsScaled : ∀ k < cert.K, ∀ n ∈ bins k,
      |(Real.log n - (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2)))) / (duR cert / 2)| ≤ 1.002)
    (hduAlpha :
      let halfAlpha96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      |2 * ((halfAlpha96 : ℝ) / Q96R) - (2 * (duR cert / 2)) * hR cert| ≤ 2 / Q96R)
    (hpConv : pConv = ∑ j ∈ range (cert.K + cert.M - 1), (cRe j + cIm j * 2 ^ 88) * (2 ^ 264) ^ j)
    (hwConv : wOrig = Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul cert.K KRON_SLOT)) 1) KRON_MASK264 * pConv)
    (hcBound : ∀ j < cert.K + cert.M - 1, cRe j ≤ KRON_BC2 ∧ cIm j ≤ KRON_BC2)
    (hcErr : ∀ j < cert.K + cert.M - 1,
      let halfAlpha96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      ‖cRealOf (cRe j) (cIm j) - expI (((halfAlpha96 : ℝ) / Q96R) *
        (((j : ℤ) - ((cert.cIdx + cert.K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2)‖ ≤ 4.05 / Q30R)
    (hst : ∀ r < 7,
      let halfAlpha96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      (pb.getSt r).Good (tCenter cert) (duR cert / 2) ((halfAlpha96 : ℝ) / Q96R) r cert.K pb.slotInChunk bins)
    (hL1Le : ∀ r < 7, (pb.getSt r).l1A ≤ maxL1) (hmaxL1 : maxL1 ≤ Nat.shiftLeft 1000 30)
    (hCE : ∀ r < 7, (finalizeOrder cert.K pConv (!Nat.beq pb.slotInChunk 0) (pb.getSt r)).convErr48 ≤ maxConvErr48)
    (hBinSum : ∀ r < 7, ∑ k ∈ range cert.K, ‖binTarget (tCenter cert) (duR cert / 2) (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2))) (bins k) r‖ ≤ 580)
    (hmaxZ : Nat.add (Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
        (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)))
        (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)) 144) 2 ≤ Nat.shiftRight Q48 1)
    (hBaseEq :
      let h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
      let maxGap96 := Nat.shiftLeft cert.maxGap80 16
      let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
      let maxGapZ48 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) maxGap96) 144) 2
      let taylorRad48 := Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) (zPow48Hi maxGapZ48 7 Q48)) 5040) 4
      let tcInt := Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift
      let sieveErr48 := Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
        (Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096
      baseErr48 = Nat.add (Nat.add (Nat.add taylorRad48 (Nat.mul 6 maxConvErr48)) sieveErr48) 256)
    (hConvGe : 524288 ≤ maxConvErr48)
    (hdzEq : dz48 = Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
      (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)) 144)
    (hGuards : V53CertGuards cert)
    (hFastEq :
      let maxDz128 := Nat.add (Nat.shiftLeft dz48 7) 2
      let dzSq48 := Nat.shiftRight (Nat.mul maxDz128 maxDz128) 48
      leafPolyErr48 = Nat.add (Nat.shiftRight (Nat.mul dzSq48 (Nat.add maxL1 (Nat.shiftLeft 1 30))) 29) 512 ∧
      maxAmp48 = Nat.add (Nat.shiftLeft maxL1 20) Q48 ∧
      phaseErrTotal48 = Nat.add qp.phaseErr48 (Nat.shiftLeft 1 27) ∧
      phaseMulErr48 = Nat.add (Nat.shiftRight (Nat.mul maxAmp48 phaseErrTotal48) 47) 16 ∧
      fastBound = Nat.add (Nat.add (Nat.add baseErr48 leafPolyErr48) phaseMulErr48)
        (Nat.add (Nat.mul 3 tNegQuarterHi48) errRS0_48) ∧
      halfBound = Nat.add (Nat.shiftRight fastBound 1) 2 ∧
      halfBound < VB ∧
      negThresh = Nat.sub VB halfBound ∧
      posThresh = Nat.add VB halfBound)
    (hMemM : ∀ m ∈ ms, m < cert.M)
    (hB : ∀ m ∈ ms, lo ≤ m + (cert.K - 1) ∧ m + (cert.K - 1) < lo + 256)
    (hPair : List.Pairwise (· < ·) ms)
    (hSlice : ∀ j < 256,
      getSlot 264 j wChunk = getSlot 264 (lo + j) wOrig ∧
      ∀ r < 7, getSlot 264 j (chunks7Get ch r) =
        getSlot 264 (lo + j) (finalizeOrder cert.K pConv (!Nat.beq pb.slotInChunk 0) (pb.getSt r)).bigProd)
    (hsvK : sv.kB92_vec = Nat.mul ONES256_264 (Nat.add (Nat.mul (Nat.mul (Nat.mul 2 cert.K) KRON_BA) KRON_BC) BIAS_Q92))
    (hsvO : ∀ r < 7, sums7Get sv r = mkOrderDecVec256
      (finalizeOrder cert.K pConv (!Nat.beq pb.slotInChunk 0) (pb.getSt r)).sumARe
      (finalizeOrder cert.K pConv (!Nat.beq pb.slotInChunk 0) (pb.getSt r)).sumAIm)
    (hBias : biasCorrVec = Nat.mul BIAS_D128_VEC256 (Nat.shiftLeft dz48 37))
    (hLeaf :
      extAndCheckTreeV53 (Nat.sub cert.K 1) cert.cIdx cert.ν qp
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
        (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
        dz48 biasCorrVec tNegQuarterHi48 baseErr48 errRS0_48 negThresh posThresh sv (.leaf lo ms) wChunk ch wantNeg = some wantOut) :
    wantOut = xor wantNeg (ms.length % 2 == 1) ∧
    ∀ (i : Nat) (hi : i < ms.length),
      if xor wantNeg (i % 2 == 1) then Zeta.hardyZ (gridPoint cert ms[i]) < 0 else 0 < Zeta.hardyZ (gridPoint cert ms[i]) := by
  obtain ⟨dec132, hdecEq⟩ : ∃ dec132, dec132 = decodeLeafChunks7_256 wChunk ch sv := ⟨_, rfl⟩
  have ⟨hdecB, ⟨aRe, aIm, haL1, haErr, hdecApp⟩, hvalidSlot⟩ :=
    decodeLeafChunks7_256_spec_eq hK1 hKLe hM1 hMLe hcIdx hduAlpha hpConv hwConv hcBound hcErr
      hst hL1Le hmaxL1 hCE hBinSum hsvK hsvO hSlice hdecEq
  clear hsvK hsvO
  let c : Nat → Nat → ℂ := fun j r =>
    ⟨(((getSlot 132 (2 * j) (chunks7Get dec132 r) : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R,
     (((getSlot 132 (2 * j + 1) (chunks7Get dec132 r) : ℤ) - (BIAS_80 : ℤ) : ℤ) : ℝ) / Q48R⟩
  have hScalar : checkLeafScalar132 (Nat.sub cert.K 1) cert.cIdx cert.ν qp
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
      (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
      tNegQuarterHi48 baseErr48 errRS0_48 lo dec132 wantNeg ms = some wantOut →
      wantOut = xor wantNeg (ms.length % 2 == 1) ∧
      ∀ (i : Nat) (hi : i < ms.length),
        if xor wantNeg (i % 2 == 1) then Zeta.hardyZ (gridPoint cert ms[i]) < 0 else 0 < Zeta.hardyZ (gridPoint cert ms[i]) := fun hs =>
    checkLeafScalar132_sound
      (P := fun wn m => if wn then Zeta.hardyZ (gridPoint cert m) < 0 else 0 < Zeta.hardyZ (gridPoint cert m))
      ms wantNeg wantOut (fun m hm wn hok => by
      clear hBias hdecEq hLeaf
      have hmLt := hMemM m hm; have hbm := hB m hm
      have hqpM := hqpAll m hmLt
      exact checkOneSampleFallback_sound (d := m + (cert.K - 1) - lo) (c := c (m + (cert.K - 1) - lo))
        hmLt hShift hduShift hcIdx hνLe hHalfDuLb htp hqpTc ⟨hqpM.2.1, hqpM.2.2⟩ (hRS m hmLt)
        hBinsPart hBinsGap hmaxL1 hmaxZ hBaseEq hConvGe (fun r _ => ⟨rfl, rfl⟩)
        (fun r hr => by
          simpa only [show 2 * (duR cert / 2) = duR cert by ring] using
            hvalidSlot (m + (cert.K - 1) - lo) (by omega) m hmLt (by omega) r hr)
        hok) hs
  rcases extAndCheckTreeV53_leaf_destruct hdecEq hLeaf with
    ⟨_, hsc⟩ | ⟨hcond, ⟨_, hsc⟩ | ⟨hNoCross, zMid48, rawPack, t0Bias, omega0, hzMidEq, hrawPackEq, ht0BiasEq, homega0Eq, hLeafFast⟩⟩
  · exact hScalar hsc
  · exact hScalar hsc
  clear hdecEq hLeaf
  simp only [Bool.and_eq_true] at hcond
  have hkLo : cert.K - 1 ≤ lo := Nat.le_of_ble_eq_true hcond.1
  obtain ⟨mEx, hmEx⟩ := listHasAtLeast4_nonempty hcond.2
  have hm0Lt : Nat.sub lo (Nat.sub cert.K 1) < cert.M := by
    have := hMemM mEx hmEx; have := hB mEx hmEx; rw [nat_sub_eq, nat_sub_eq]; omega
  have hdzGuard : 128 * dz48 + 2 ≤ Q48 / 16 := by rw [hdzEq]; exact hGuards.hDz
  have hdz37 : dz48 < 2 ^ 37 := by unfold Q48 at hdzGuard; omega
  have ⟨hzMidLe, hleafPoly⟩ := checkLeafV53_zMid_and_poly (c := c) hShift hduShift hKLe hcIdx hνLe hHalfDuLb
    htp hBinsPart hBinsScaled hcErr hmaxZ hdzEq hGuards hkLo hm0Lt hNoCross hzMidEq haL1 haErr hdecApp
  let M_slot : Nat → ℝ := fun j => if Nat.sub lo (Nat.sub cert.K 1) + j < cert.M then 1011 else 2900
  have hrawPackSpec0 := buildRawPack256_val_spec
    (dNeg := Nat.blt (Nat.sub lo (Nat.sub cert.K 1)) cert.cIdx) (zMid48 := zMid48) (dz48 := dz48)
    (biasCorrVec := biasCorrVec) (rawPack := rawPack) (dec := dec132) (c := c) (M := M_slot)
    hzMidLe hdz37 hdecB
    (fun j _ => by dsimp only [M_slot]; split_ifs <;> norm_num)
    (fun j hj r hr => by
      dsimp only [M_slot]; split_ifs with hlt
      · have hL : (maxL1 : ℝ) / Q30R ≤ 1000 := by
          rw [div_le_iff₀ Q30R_pos]; unfold Q30R
          exact_mod_cast (show maxL1 ≤ 1000 * 2 ^ 30 by simpa [nat_shiftLeft_mul] using hmaxL1)
        have hq2 : (2 : ℝ) / Q48R ≤ 1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
        have h2 := (hvalidSlot j hj (Nat.sub lo (Nat.sub cert.K 1) + j) hlt (by rw [nat_sub_eq, nat_sub_eq]; omega) r hr).2
        change ‖c j r‖ ≤ 1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R at h2
        linarith only [h2, hL, hq2]
      · exact (hleafPoly j hj).1 r hr)
    (fun _ _ _ _ => ⟨rfl, rfl⟩)
    (fun j hj => (hleafPoly j hj).2.trans (by norm_num : (820 : ℝ) ≤ 940))
    hBias hrawPackEq
  clear hBias hrawPackEq
  exact checkLeafV53_fast_branch hShift hduShift hMLe hcIdx hνLe hHalfDuLb htp hqpTc hqpC0 hqpC2
    hqpAll hRS hBinsPart hBinsGap hmaxL1 hmaxZ hBaseEq hConvGe hdzEq hdzGuard hFastEq
    rfl hkLo hm0Lt hNoCross hzMidEq hzMidLe ht0BiasEq homega0Eq hMemM hB hPair
    (fun _ _ _ _ => ⟨rfl, rfl⟩) hvalidSlot (fun j hj => (hleafPoly j hj).2)
    (fun j hj hlt => by
      have h0 := hrawPackSpec0 j hj
      dsimp only [M_slot] at h0
      simp only [hlt, ↓reduceIte] at h0
      exact h0)
    hLeafFast

/-- MAIN SOUNDNESS THEOREM for the `v5.3` `256`-slot MegaLeaf OS-FFT verifier (`checkOSWindowWithCoreV53`):
    given `cert.Valid`, `V53CertGuards cert`, a valid `BluesteinCore`, a valid `PackBundle`, and the
    pure-`Init` kernel check `checkOSWindowWithCoreV53 cert core pb = true`, proves strict alternating
    signs of `Zeta.hardyZ` at EVERY certified sample in `cert.sampleIdxs`! -/
theorem checkOSWindowWithCoreV53_sound {cert : OSWindowCert} {core : BluesteinCore} {pb : PackBundle}
    (hValid : cert.Valid) (hGuards : V53CertGuards cert)
    (hCore : buildBluesteinCore (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) cert.K cert.M cert.cIdx = some core)
    (hPbSpec : ∀ (_hR8 : cert.R ≤ 8) (_hK1 : 1 ≤ cert.K) (_hKLe : cert.K ≤ 65536) (_hνLe : cert.ν ≤ 80000)
      (_hShift : cert.tShift ≤ 80) (_hduShift : cert.duShift ≤ 80) (_hM1 : 1 ≤ cert.M) (_hcIdx : cert.cIdx < cert.M)
      (_hν1 : 1 ≤ cert.ν) (_hνGe4 : 4 ≤ cert.ν)
      (_hAlphaLe : Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96 ≤ 2 ^ 100)
      (_hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
      (_hHalfDuUb : Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1 ≤ 2 ^ 98)
      (_hgapDiv : Nat.shiftLeft cert.maxGap80 16 ≤
        Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2 +
        (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2) / 1024)
      (_htcLe : tCenter cert ≤ 40000000001),
      let beta96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      ∃ bins : Nat → Finset Nat,
        pb.kIdx = cert.K ∧
        (∀ k < cert.K, ∀ m ∈ bins k, 1 ≤ m ∧ m ≤ cert.ν) ∧
        (∀ k < cert.K, ∀ m ∈ bins k,
          |Real.log m - (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2)))| ≤
            ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) ∧
        (∀ k1 < cert.K, ∀ k2 < cert.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
        (∀ m, 1 ≤ m → m ≤ cert.ν → ∃ k < cert.K, m ∈ bins k) ∧
        pb.Good (tCenter cert) (duR cert / 2) ((beta96 : ℝ) / Q96R) cert.R bins)
    (hok : checkOSWindowWithCoreV53 cert core pb = true) :
    (∀ m ∈ cert.sampleIdxs, m < cert.M) ∧
    List.Pairwise (· < ·) cert.sampleIdxs ∧
    ∀ (i : Nat) (hi : i < cert.sampleIdxs.length),
      if xor cert.initNeg (i % 2 == 1) then
        Zeta.hardyZ (gridPoint cert cert.sampleIdxs[i]) < 0
      else
        0 < Zeta.hardyZ (gridPoint cert cert.sampleIdxs[i]) := by
  unfold checkOSWindowWithCoreV53 at hok
  obtain ⟨hBasic, hok⟩ := if_false_eq_true_v53 hok
  have hB : cert.tShift ≤ 80 ∧ cert.duShift ≤ 80 ∧ cert.R = 7 ∧
      1 ≤ cert.M ∧ cert.cIdx < cert.M ∧ 1 ≤ cert.ν ∧ 1 ≤ cert.K ∧
      strictlySortedLt cert.M cert.sampleIdxs = true := by
    have hT := not_bool_not_eq_true_v53 hBasic
    simp only [Bool.and_eq_true] at hT
    exact ⟨Nat.le_of_ble_eq_true hT.1.1.1.1.1.1.1.1, Nat.le_of_ble_eq_true hT.1.1.1.1.1.1.1.2,
      Nat.eq_of_beq_eq_true hT.1.1.1.1.1.1.2, Nat.le_of_ble_eq_true hT.1.1.1.1.1.2,
      Nat.blt_eq.mp hT.1.1.1.1.2, Nat.le_of_ble_eq_true hT.1.1.1.2,
      Nat.le_of_ble_eq_true hT.1.1.2, hT.2⟩
  obtain ⟨hShift, hduShift, hR7, hM1, hcIdx, hν1, hK1, hSortB⟩ := hB
  have ⟨hMemM, hPair⟩ := strictlySortedLt_sound_v53 cert.M cert.sampleIdxs hSortB
  cases hRSopt : checkWindowRSBounds cert with
  | none => simp only [hRSopt] at hok; cases hok
  | some pRS =>
  rcases pRS with ⟨tNegQuarterHi48, errRS0_48⟩
  simp only [hRSopt] at hok
  have ⟨hνGe4, hRS⟩ := checkWindowRSBounds_spec hShift hM1 hRSopt
  cases hTPopt : buildWindowThetaPlan cert with
  | none => simp only [hTPopt] at hok; cases hok
  | some tp =>
  simp only [hTPopt] at hok
  have htp := buildWindowThetaPlan_spec hValid hShift hM1 hcIdx hTPopt
  have hνLe : cert.ν ≤ 80000 := by
    have hRS0 := hRS 0 (by omega)
    have ht0Le : gridPoint cert 0 ≤ 40000000000 := (gridPoint_mono cert (Nat.zero_le _)).trans htp.htEndLe
    have hTlt : gridPoint cert 0 / (2 * Real.pi) < (80001 : ℝ) ^ 2 := by
      have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      rw [div_lt_iff₀ (by linarith only [hpi])]; nlinarith only [ht0Le, hpi]
    have hfl : (cert.ν : ℝ) < 80001 := by
      rw [← hRS0.2.1]; exact (Nat.floor_le (Real.sqrt_nonneg _)).trans_lt ((Real.sqrt_lt' (by norm_num)).mpr hTlt)
    exact Nat.le_of_lt_succ (by exact_mod_cast hfl)
  obtain ⟨hDepthGuard, hok⟩ := if_false_eq_true_v53 hok
  let h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
  let du96 := Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)
  let halfDu96 := Nat.shiftRight du96 1
  let alpha96 := Nat.shiftRight (Nat.mul du96 h96) 96
  let halfAlpha96 := Nat.shiftRight alpha96 1
  let maxGap96 := Nat.shiftLeft cert.maxGap80 16
  have hDG : 2 ^ 77 ≤ halfDu96 ∧ halfDu96 ≤ 2 ^ 98 := by
    have hT := not_bool_not_eq_true_v53 hDepthGuard; simp only [Bool.and_eq_true] at hT
    have h1 := Nat.le_of_ble_eq_true hT.1
    have h2 := Nat.le_of_ble_eq_true hT.2
    rw [show Nat.shiftLeft 1 77 = 2 ^ 77 by decide] at h1
    rw [show Nat.shiftLeft 1 98 = 2 ^ 98 by decide] at h2
    exact ⟨h1, h2⟩
  cases hQPopt : buildWindowPhaseQuadPlan cert tp
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
      (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
      (Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1) with
  | none => simp only [hQPopt] at hok; cases hok
  | some qp =>
  simp only [hQPopt] at hok
  obtain ⟨_, hKLe, _, hMLe, _, hAlphaLe, _, _, _, hcoreBeta, _, cRe, cIm, hpConv, hwConv, hcBound, hcErr⟩ :=
    buildBluesteinCore_spec hCore
  have hHalfAlphaLe : halfAlpha96 ≤ 2 ^ 100 := by
    dsimp only [halfAlpha96]; rw [nat_shiftRight_div, pow_one]; exact (Nat.div_le_self _ _).trans hAlphaLe
  have ⟨hqpTc, hqpC0, hqpC2, hqpAll⟩ :=
    buildWindowPhaseQuadPlan_spec hValid hShift hduShift hM1 hcIdx hMLe hTPopt rfl rfl hHalfAlphaLe hQPopt
  obtain ⟨hTailGuard, hok⟩ := if_false_eq_true_v53 hok
  let hasPartial := !Nat.beq pb.slotInChunk 0
  let o := fun r => finalizeOrder cert.K core.pConv hasPartial (pb.getSt r)
  let maxL1 := max (o 0).l1A (max (o 1).l1A (max (o 2).l1A (max (o 3).l1A (max (o 4).l1A (max (o 5).l1A (o 6).l1A)))))
  let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
  let maxZ48 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96) 144) 2
  have hTG : maxL1 ≤ Nat.shiftLeft 1000 30 ∧ maxZ48 ≤ Nat.shiftRight Q48 1 ∧
      maxGap96 ≤ Nat.add halfDu96 (Nat.shiftRight halfDu96 10) := by
    have hT := not_bool_not_eq_true_v53 hTailGuard; simp only [Bool.and_eq_true] at hT
    exact ⟨Nat.le_of_ble_eq_true hT.1.1, Nat.le_of_ble_eq_true hT.1.2, Nat.le_of_ble_eq_true hT.2⟩
  have hgapDiv : maxGap96 ≤ du96 / 2 + (du96 / 2) / 1024 := by
    have h1 := hTG.2.2; rw [nat_add_eq, nat_shiftRight_div, show halfDu96 = du96 / 2 by dsimp only [halfDu96]; rw [nat_shiftRight_div]; rfl] at h1; exact h1
  have htcLe : tCenter cert ≤ 40000000001 :=
    ((gridPoint_mono cert (Nat.le_sub_one_of_lt hcIdx)).trans htp.htEndLe).trans (by norm_num)
  obtain ⟨bins, hpbK, hBinsB, hBinsGap0, hBinsDisj, hBinsCov, hpbGood⟩ :=
    hPbSpec (by omega) hK1 hKLe hνLe hShift hduShift hM1 hcIdx hν1 hνGe4 hAlphaLe hDG.1 hDG.2 hgapDiv htcLe
  have ⟨hhR, hhdR⟩ := h96_halfDu96_R_v53 hShift hduShift
  have hdu96R : (du96 : ℝ) / Q96R = duR cert := by
    have hduEven : du96 = 2 * halfDu96 := by
      dsimp only [halfDu96, du96]; rw [nat_shiftRight_div, pow_one, nat_shiftLeft_mul, nat_sub_eq]
      have h2 : 2 ^ (96 - cert.duShift) = 2 * 2 ^ (95 - cert.duShift) := by
        rw [← pow_succ', show 95 - cert.duShift + 1 = 96 - cert.duShift by omega]
      rw [h2, ← mul_assoc, mul_comm cert.duNum 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [hduEven, Nat.cast_mul, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat, mul_div_assoc, hhdR]; ring
  have hduAlpha : |2 * ((halfAlpha96 : ℝ) / Q96R) - (2 * (duR cert / 2)) * hR cert| ≤ 2 / Q96R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul du96 h96) 96
    have hA : |(alpha96 : ℝ) / Q96R - duR cert * hR cert| ≤ 1 / Q96R := by
      have heq : (alpha96 : ℝ) / Q96R - duR cert * hR cert = ((alpha96 : ℝ) - ((Nat.mul du96 h96 : Nat) : ℝ) / Q96R) / Q96R := by
        rw [← hdu96R, ← hhR, nat_mul_eq, Nat.cast_mul]; ring
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right (by simpa only [show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl] using hsh) Q96R_pos.le
    have hB : |2 * ((halfAlpha96 : ℝ) / Q96R) - (alpha96 : ℝ) / Q96R| ≤ 1 / Q96R := by
      have hb : 2 * halfAlpha96 ≤ alpha96 ∧ alpha96 ≤ 2 * halfAlpha96 + 1 := by
        dsimp only [halfAlpha96]; rw [nat_shiftRight_div, pow_one]; omega
      have h1 : 2 * (halfAlpha96 : ℝ) ≤ (alpha96 : ℝ) := by exact_mod_cast hb.1
      have h2 : (alpha96 : ℝ) ≤ 2 * (halfAlpha96 : ℝ) + 1 := by exact_mod_cast hb.2
      rw [show 2 * ((halfAlpha96 : ℝ) / Q96R) - (alpha96 : ℝ) / Q96R = (2 * (halfAlpha96 : ℝ) - (alpha96 : ℝ)) / Q96R by ring,
        abs_div, abs_of_pos Q96R_pos]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩) Q96R_pos.le
    rw [show 2 * (duR cert / 2) = duR cert by ring]
    exact (abs_sub_le (2 * ((halfAlpha96 : ℝ) / Q96R)) ((alpha96 : ℝ) / Q96R) (duR cert * hR cert)).trans (by linarith only [hA, hB])
  have hBinsScaled : ∀ k < cert.K, ∀ n ∈ bins k,
      |(Real.log n - (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2)))) / (duR cert / 2)| ≤ 1.002 := fun k hk n hn => by
    have hduPos : 0 < duR cert / 2 := by rw [← hhdR]; exact div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hDG.1)) Q96R_pos
    rw [abs_div, abs_of_pos hduPos, div_le_iff₀ hduPos]
    have h1m : (maxGap96 : ℝ) / Q96R ≤ 1.001 * (duR cert / 2) := by
      rw [← hhdR, ← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
      have h1n : (maxGap96 : ℝ) ≤ (halfDu96 : ℝ) + ((halfDu96 / 1024 : Nat) : ℝ) := by
        have h1 := hTG.2.2; rw [nat_add_eq, nat_shiftRight_div] at h1; exact_mod_cast h1
      have h2n : ((halfDu96 / 1024 : Nat) : ℝ) ≤ (halfDu96 : ℝ) / 1024 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1024)]; exact_mod_cast Nat.div_mul_le_self halfDu96 1024
      linarith only [h1n, h2n]
    have h2m : 64 * ((n - 1 : Nat) : ℝ) / Q96R ≤ 0.001 * (duR cert / 2) := by
      rw [← hhdR, ← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
      have hnR : ((n - 1 : Nat) : ℝ) ≤ 80000 := by exact_mod_cast (show n - 1 ≤ 80000 by have := hBinsB k hk n hn; omega)
      have hduR : (2 ^ 77 : ℝ) ≤ (halfDu96 : ℝ) := by exact_mod_cast hDG.1
      have hnum : (64 : ℝ) * 80000 ≤ 0.001 * (2 ^ 77 : ℝ) := by norm_num
      linarith only [hnR, hduR, hnum]
    linarith only [hBinsGap0 k hk n hn, h1m, h2m]
  have hBinSum : ∀ r < 7, ∑ k ∈ range cert.K, ‖binTarget (tCenter cert) (duR cert / 2) (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2))) (bins k) r‖ ≤ 580 := fun r hr => by
    have h1 : ∀ k ∈ range cert.K, ‖binTarget (tCenter cert) (duR cert / 2) (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2))) (bins k) r‖ ≤
        ∑ n ∈ bins k, (1 / Real.sqrt n) * (1.002 : ℝ) ^ 7 := fun k hk => by
      have hkLt := Finset.mem_range.mp hk; unfold binTarget
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_dirTerm _ (hBinsB k hkLt n hn).1]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) (hBinsScaled k hkLt n hn) r).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))) (div_nonneg zero_le_one (Real.sqrt_nonneg _))
    calc _ ≤ ∑ k ∈ range cert.K, ∑ n ∈ bins k, (1 / Real.sqrt n) * (1.002 : ℝ) ^ 7 := Finset.sum_le_sum h1
      _ = (∑ n ∈ Finset.Icc 1 cert.ν, (1 : ℝ) / Real.sqrt n) * (1.002 : ℝ) ^ 7 := by
          rw [sum_bins_eq_Icc_v53 ⟨hBinsB, hBinsDisj, hBinsCov⟩, Finset.sum_mul]
      _ ≤ (2 * 285) * (1.002 : ℝ) ^ 7 := by
          have hsq : Real.sqrt cert.ν ≤ 285 := by
            have hνR : (cert.ν : ℝ) ≤ 80000 := by exact_mod_cast hνLe
            have hR : (cert.ν : ℝ) ≤ 285 ^ 2 := by linarith only [hνR]
            exact (Real.sqrt_le_sqrt hR).trans (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 285)])
          exact mul_le_mul_of_nonneg_right ((sum_inv_sqrt_le cert.ν).trans (by linarith only [hsq])) (by norm_num)
      _ ≤ 580 := by norm_num
  obtain ⟨hHbGuard, hokExt⟩ := if_false_eq_true_v53 hok
  split at hokExt
  swap
  · cases hokExt
  rename_i wantOut hExt
  let maxConvErr48 := max (o 0).convErr48 (max (o 1).convErr48 (max (o 2).convErr48 (max (o 3).convErr48 (max (o 4).convErr48 (max (o 5).convErr48 (o 6).convErr48)))))
  let totalSlots := Nat.sub (Nat.add (Nat.mul 2 cert.K) cert.M) 1
  have hhb : Nat.add (Nat.shiftRight (Nat.add (Nat.add (Nat.add
      (Nat.add (Nat.add (Nat.add (Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1))
        (zPow48Hi (Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) maxGap96) 144) 2) 7 Q48)) 5040) 4)
        (Nat.mul 6 maxConvErr48))
        (Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
          (Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift) cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096)) 256)
      (Nat.add (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul (Nat.add (Nat.shiftLeft (Nat.shiftRight (Nat.mul h96 halfDu96) 144) 7) 2)
        (Nat.add (Nat.shiftLeft (Nat.shiftRight (Nat.mul h96 halfDu96) 144) 7) 2)) 48) (Nat.add maxL1 (Nat.shiftLeft 1 30))) 29) 512))
      (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (Nat.shiftLeft maxL1 20) Q48) (Nat.add qp.phaseErr48 (Nat.shiftLeft 1 27))) 47) 16))
      (Nat.add (Nat.mul 3 tNegQuarterHi48) errRS0_48)) 1) 2 < VB :=
    Nat.blt_eq.mp (not_bool_not_eq_true_v53 hHbGuard)
  have hTotLe : totalSlots ≤ 256 * 2 ^ 16 := by dsimp only [totalSlots]; rw [nat_sub_eq, nat_add_eq, nat_mul_eq]; omega
  have hMemSlot : ∀ m ∈ cert.sampleIdxs, m + (cert.K - 1) < totalSlots := fun m hm => by
    have := hMemM m hm; dsimp only [totalSlots]; rw [nat_sub_eq, nat_add_eq, nat_mul_eq]; omega
  obtain ⟨W, hCov⟩ := buildSampleIdxTree256_covers hK1 hTotLe hMemSlot hPair
  have hL1Le : ∀ r < 7, (pb.getSt r).l1A ≤ maxL1 := fun r hr => by
    have heq : ∀ k, (o k).l1A = (pb.getSt k).l1A := fun _ => rfl
    dsimp only [maxL1]; simp only [heq]; interval_cases r <;> omega
  have hCE : ∀ r < 7, (o r).convErr48 ≤ maxConvErr48 := fun r hr => by
    dsimp only [maxConvErr48]; interval_cases r <;> omega
  have hConvGe : 524288 ≤ maxConvErr48 := by
    have h0 : (o 0).convErr48 ≤ maxConvErr48 := hCE 0 (by decide)
    have hdef : (o 0).convErr48 = 9 * ((pb.getSt 0).l1A >>> 12) + 2 * cert.K * 2 ^ 18 + 1024 := by
      dsimp only [o]; unfold finalizeOrder OrderPackState.finish; dsimp only
      simp only [nat_add_eq, nat_mul_eq, nat_shiftLeft_mul, one_mul]; rfl
    omega
  have ⟨_, hAll⟩ := extAndCheckTreeV53_sound
    (wOrig := core.wConv)
    (origCh :=
      { b0 := (finalizeOrder cert.K core.pConv (!Nat.beq pb.slotInChunk 0) pb.st0).bigProd,
        b1 := (finalizeOrder cert.K core.pConv (!Nat.beq pb.slotInChunk 0) pb.st1).bigProd,
        b2 := (finalizeOrder cert.K core.pConv (!Nat.beq pb.slotInChunk 0) pb.st2).bigProd,
        b3 := (finalizeOrder cert.K core.pConv (!Nat.beq pb.slotInChunk 0) pb.st3).bigProd,
        b4 := (finalizeOrder cert.K core.pConv (!Nat.beq pb.slotInChunk 0) pb.st4).bigProd,
        b5 := (finalizeOrder cert.K core.pConv (!Nat.beq pb.slotInChunk 0) pb.st5).bigProd,
        b6 := (finalizeOrder cert.K core.pConv (!Nat.beq pb.slotInChunk 0) pb.st6).bigProd })
    (ms := cert.sampleIdxs) (Q := fun m => m < cert.M)
    (P := fun wn m => if wn then Zeta.hardyZ (gridPoint cert m) < 0 else 0 < Zeta.hardyZ (gridPoint cert m))
    (fun lo ms wChunk ch wantNeg wantOut hAllM hB hPairL hSliceL hLeaf =>
      checkLeafV53_sound hShift hduShift hK1 hKLe hM1 hMLe hcIdx hνLe hDG.1
        htp hqpTc hqpC0 hqpC2 hqpAll hRS ⟨hBinsB, hBinsDisj, hBinsCov⟩
        (fun k hk n hn => by simpa only [show 2 * (duR cert / 2) = duR cert by ring] using hBinsGap0 k hk n hn)
        hBinsScaled hduAlpha hpConv hwConv hcBound
        (fun j hj => by unfold cRealOf; simpa only [hcoreBeta] using hcErr j hj)
        (fun r hr => by rw [← hpbK]; exact hpbGood.2.2.2.2.2 r (by omega))
        hL1Le hTG.1 hCE hBinSum hTG.2.1 rfl hConvGe rfl hGuards
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, hhb, rfl, rfl⟩
        hAllM hB hPairL
        (fun j hj => ⟨(hSliceL j hj).1, fun r hr => by rw [(hSliceL j hj).2 r hr]; interval_cases r <;> simp only [chunks7Get, PackBundle.getSt]⟩)
        rfl (fun r hr => by interval_cases r <;> simp only [sums7Get, PackBundle.getSt]) rfl hLeaf)
    hCov hMemM hPair (fun j _ => ⟨by simp, fun r _ => by simp⟩) hExt
  exact ⟨hMemM, hPair, hAll⟩

/-- Direct chunked-sieve soundness theorem for `checkOSWindowWithCoreV53`: plugs `sieveDirectFull`
    directly into `checkOSWindowWithCoreV53_sound` (mirror of `OSChunkedBridge.checkOSWindowChunked_sound`). -/
theorem checkOSWindowChunkedV53_sound {cert : OSWindowCert} {core : BluesteinCore} {pb : PackBundle}
    {tcNum h96 du96 halfDu96 alpha96 beta96 maxGap96 invHalfDu48 : Nat} {step2Neg : CN48}
    (htcNum : tcNum = Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum))
    (hh96 : h96 = Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
    (hdu96 : du96 = Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
    (hhalfDu96 : halfDu96 = Nat.shiftRight du96 1)
    (halpha96 : alpha96 = Nat.shiftRight (Nat.mul du96 h96) 96)
    (hbeta96 : beta96 = Nat.shiftRight alpha96 1)
    (hstep2Neg : step2Neg = cosSinNeg48 alpha96)
    (hmaxGap96 : maxGap96 = Nat.shiftLeft cert.maxGap80 16)
    (hinvHalfDu48 : invHalfDu48 = Nat.div (Nat.shiftLeft 1 144) halfDu96)
    (hValid : cert.Valid) (hGuards : V53CertGuards cert)
    (hCore : buildBluesteinCore alpha96 cert.K cert.M cert.cIdx = some core)
    (hSieve : sieveDirectFull tcNum cert.tShift cert.R beta96 step2Neg du96 maxGap96 invHalfDu48
      cert.ν cert.K halfDu96 = some pb)
    (hok : checkOSWindowWithCoreV53 cert core pb = true) :
    (∀ m ∈ cert.sampleIdxs, m < cert.M) ∧
    List.Pairwise (· < ·) cert.sampleIdxs ∧
    ∀ (i : Nat) (hi : i < cert.sampleIdxs.length),
      if xor cert.initNeg (i % 2 == 1) then
        Zeta.hardyZ (gridPoint cert cert.sampleIdxs[i]) < 0
      else
        0 < Zeta.hardyZ (gridPoint cert cert.sampleIdxs[i]) := by
  have hCore' : buildBluesteinCore (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) cert.K cert.M cert.cIdx = some core := by
    rwa [halpha96, hdu96, hh96] at hCore
  refine checkOSWindowWithCoreV53_sound hValid hGuards hCore' (fun hR8 hK1 hKLe hνLe hShift hduShift _ _ hν1 _ hAlphaLe hHalfDuLb hHalfDuUb hgapDiv htcLe => ?_) hok
  have hAlphaLe' : alpha96 ≤ 2 ^ 100 := by rw [halpha96, hdu96, hh96]; exact hAlphaLe
  have hgapDiv' : maxGap96 ≤ du96 / 2 + (du96 / 2) / 1024 := by rw [hmaxGap96, hdu96]; exact hgapDiv
  have hduEven : du96 = 2 * (du96 / 2) := by
    rw [hdu96, nat_shiftLeft_mul, nat_sub_eq]
    have h2 : 2 ^ (96 - cert.duShift) = 2 * 2 ^ (95 - cert.duShift) := by
      rw [← pow_succ', show 95 - cert.duShift + 1 = 96 - cert.duShift by omega]
    rw [h2, ← mul_assoc, mul_comm cert.duNum 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hhalfEqDiv : halfDu96 = du96 / 2 := by rw [hhalfDu96, nat_shiftRight_div]; rfl
  have ⟨_, hhdR⟩ := h96_halfDu96_R_v53 hShift hduShift
  have hhdEq : duR cert / 2 = ((du96 / 2 : Nat) : ℝ) / Q96R := by
    rw [← hhdR, ← hhalfEqDiv, hhalfDu96, hdu96]
  have hdu96R : (du96 : ℝ) / Q96R = 2 * (duR cert / 2) := by
    rw [hhdEq]; conv_lhs => rw [hduEven]
    rw [Nat.cast_mul, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat]; ring
  have hbeta99 : beta96 ≤ 2 ^ 99 := by
    rw [hbeta96, nat_shiftRight_div]; exact (Nat.div_le_div_right hAlphaLe').trans (by decide)
  have htcEq : tCenter cert = (tcNum : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ) := by
    unfold tCenter gridPoint; rw [htcNum]; simp only [nat_add_eq, nat_mul_eq]
  have hstepSpec : ‖cn48Val step2Neg - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R := by
    rw [hstep2Neg]
    have hcs := cosSinNeg48_spec (hAlphaLe'.trans (by decide : 2 ^ 100 ≤ 2 ^ 140))
    have h1 := norm_cn48Val_sub_expI_of_coords (div_nonneg (by norm_num) Q48R_pos.le) hcs.1 hcs.2
    have h2 : ‖expI (-((alpha96 : ℝ) / Q96R)) - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 1 / Q96R := by
      refine (norm_expI_sub_expI_le _ _).trans ?_
      have hb : 2 * beta96 ≤ alpha96 ∧ alpha96 ≤ 2 * beta96 + 1 := by rw [hbeta96, nat_shiftRight_div, pow_one]; omega
      have hR1 : 2 * (beta96 : ℝ) ≤ (alpha96 : ℝ) := by exact_mod_cast hb.1
      have hR2 : (alpha96 : ℝ) ≤ 2 * (beta96 : ℝ) + 1 := by exact_mod_cast hb.2
      rw [show -((alpha96 : ℝ) / Q96R) - -2 * ((beta96 : ℝ) / Q96R) = (2 * (beta96 : ℝ) - (alpha96 : ℝ)) / Q96R by ring,
        abs_div, abs_of_pos Q96R_pos]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [hR2], by linarith only [hR1]⟩) Q96R_pos.le
    have htri := norm_sub_le_norm_sub_add_norm_sub (cn48Val (cosSinNeg48 alpha96)) (expI (-((alpha96 : ℝ) / Q96R))) (expI (-2 * ((beta96 : ℝ) / Q96R)))
    have hq : (1 : ℝ) / Q96R ≤ 1 / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    have h320 : 1.42 * (224 / Q48R) + 1 / Q48R ≤ 320 / Q48R := by
      rw [← mul_div_assoc, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    linarith only [htri, h1, h2, hq, h320]
  have hFull := sieveDirectFull_spec hR8 hK1 hKLe hν1 hνLe hbeta99 htcEq htcLe hstepSpec
    hduEven hhalfEqDiv hdu96R hhdEq (by rwa [← hhalfEqDiv, hhalfDu96, hdu96]) (by rwa [← hhalfEqDiv, hhalfDu96, hdu96])
    hgapDiv' (by rw [hinvHalfDu48, hhalfEqDiv]) hSieve
  have hbetaEq : beta96 = Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1 := by rw [hbeta96, halpha96, hdu96, hh96]
  rw [hmaxGap96, hbetaEq] at hFull
  exact hFull

/-- Lift any verified `v5.3` OS-FFT window into `cert.sampleIdxs.length - 1` pairwise-disjoint
    critical-line zeros of `riemannZeta`! -/
theorem checkOSWindowWithCoreV53_zeros {cert : OSWindowCert} {core : BluesteinCore} {pb : PackBundle}
    (hValid : cert.Valid) (hGuards : V53CertGuards cert)
    (hCore : buildBluesteinCore (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) cert.K cert.M cert.cIdx = some core)
    (hPbSpec : ∀ (_hR8 : cert.R ≤ 8) (_hK1 : 1 ≤ cert.K) (_hKLe : cert.K ≤ 65536) (_hνLe : cert.ν ≤ 80000)
      (_hShift : cert.tShift ≤ 80) (_hduShift : cert.duShift ≤ 80) (_hM1 : 1 ≤ cert.M) (_hcIdx : cert.cIdx < cert.M)
      (_hν1 : 1 ≤ cert.ν) (_hνGe4 : 4 ≤ cert.ν)
      (_hAlphaLe : Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96 ≤ 2 ^ 100)
      (_hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
      (_hHalfDuUb : Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1 ≤ 2 ^ 98)
      (_hgapDiv : Nat.shiftLeft cert.maxGap80 16 ≤
        Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2 +
        (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2) / 1024)
      (_htcLe : tCenter cert ≤ 40000000001),
      let beta96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      ∃ bins : Nat → Finset Nat,
        pb.kIdx = cert.K ∧
        (∀ k < cert.K, ∀ m ∈ bins k, 1 ≤ m ∧ m ≤ cert.ν) ∧
        (∀ k < cert.K, ∀ m ∈ bins k,
          |Real.log m - (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2)))| ≤
            ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) ∧
        (∀ k1 < cert.K, ∀ k2 < cert.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
        (∀ m, 1 ≤ m → m ≤ cert.ν → ∃ k < cert.K, m ∈ bins k) ∧
        pb.Good (tCenter cert) (duR cert / 2) ((beta96 : ℝ) / Q96R) cert.R bins)
    (hok : checkOSWindowWithCoreV53 cert core pb = true) :
    (adjacentPairs cert.sampleIdxs).length = cert.sampleIdxs.length - 1 ∧
    List.Pairwise (fun p q => gridPoint cert p.2 ≤ gridPoint cert q.1) (adjacentPairs cert.sampleIdxs) ∧
    ∀ p ∈ adjacentPairs cert.sampleIdxs,
      ∃ t : ℝ, gridPoint cert p.1 < t ∧ t < gridPoint cert p.2 ∧
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  obtain ⟨_, hPair, hSigns⟩ := checkOSWindowWithCoreV53_sound hValid hGuards hCore hPbSpec hok
  obtain ⟨hSep, hZeros⟩ := zeros_of_alternating_signs hPair hSigns
  exact ⟨adjacentPairs_length cert.sampleIdxs, hSep, hZeros⟩

/-- Packed-gaps zero certification theorem for `checkOSWindowWithCoreV53Packed`. -/
theorem checkOSWindowWithCoreV53Packed_zeros {certBase : OSWindowCert} {initIdx : Nat}
    {gapWords : List Nat} {core : BluesteinCore} {pb : PackBundle}
    (hValid : ({ certBase with sampleIdxs := unpackGapWords initIdx gapWords } : OSWindowCert).Valid)
    (hGuards : V53CertGuards { certBase with sampleIdxs := unpackGapWords initIdx gapWords })
    (hCore : buildBluesteinCore (Nat.shiftRight (Nat.mul (Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift))
      (Nat.shiftLeft certBase.hNum (Nat.sub 96 certBase.tShift))) 96) certBase.K certBase.M certBase.cIdx = some core)
    (hPbSpec : ∀ (_hR8 : certBase.R ≤ 8) (_hK1 : 1 ≤ certBase.K) (_hKLe : certBase.K ≤ 65536) (_hνLe : certBase.ν ≤ 80000)
      (_hShift : certBase.tShift ≤ 80) (_hduShift : certBase.duShift ≤ 80) (_hM1 : 1 ≤ certBase.M) (_hcIdx : certBase.cIdx < certBase.M)
      (_hν1 : 1 ≤ certBase.ν) (_hνGe4 : 4 ≤ certBase.ν)
      (_hAlphaLe : Nat.shiftRight (Nat.mul (Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift))
        (Nat.shiftLeft certBase.hNum (Nat.sub 96 certBase.tShift))) 96 ≤ 2 ^ 100)
      (_hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift)) 1)
      (_hHalfDuUb : Nat.shiftRight (Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift)) 1 ≤ 2 ^ 98)
      (_hgapDiv : Nat.shiftLeft certBase.maxGap80 16 ≤
        Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift) / 2 +
        (Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift) / 2) / 1024)
      (_htcLe : tCenter { certBase with sampleIdxs := unpackGapWords initIdx gapWords } ≤ 40000000001),
      let beta96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift))
        (Nat.shiftLeft certBase.hNum (Nat.sub 96 certBase.tShift))) 96) 1
      ∃ bins : Nat → Finset Nat,
        pb.kIdx = certBase.K ∧
        (∀ k < certBase.K, ∀ m ∈ bins k, 1 ≤ m ∧ m ≤ certBase.ν) ∧
        (∀ k < certBase.K, ∀ m ∈ bins k,
          |Real.log m - (duR certBase / 2 + (k : ℝ) * (2 * (duR certBase / 2)))| ≤
            ((Nat.shiftLeft certBase.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) ∧
        (∀ k1 < certBase.K, ∀ k2 < certBase.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
        (∀ m, 1 ≤ m → m ≤ certBase.ν → ∃ k < certBase.K, m ∈ bins k) ∧
        pb.Good (tCenter { certBase with sampleIdxs := unpackGapWords initIdx gapWords })
          (duR certBase / 2) ((beta96 : ℝ) / Q96R) certBase.R bins)
    (hok : checkOSWindowWithCoreV53Packed certBase initIdx gapWords core pb = true) :
    let idxs := unpackGapWords initIdx gapWords
    (adjacentPairs idxs).length = idxs.length - 1 ∧
    List.Pairwise (fun p q => gridPoint certBase p.2 ≤ gridPoint certBase q.1) (adjacentPairs idxs) ∧
    ∀ p ∈ adjacentPairs idxs,
      ∃ t : ℝ, gridPoint certBase p.1 < t ∧ t < gridPoint certBase p.2 ∧
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 :=
  checkOSWindowWithCoreV53_zeros hValid hGuards hCore hPbSpec hok

/-- END-TO-END BRIDGE TO `Buthe.CriticalLineOn lo hi` for `checkOSWindowWithCoreV53`
    (exact mirror of `OSBridge.criticalLineOn_of_osWindow`). -/
theorem criticalLineOn_of_osWindowV53 {lo hi : ℕ} {cert : OSWindowCert}
    {core : BluesteinCore} {pb : PackBundle}
    (hValid : cert.Valid) (hGuards : V53CertGuards cert)
    (hCore : buildBluesteinCore (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) cert.K cert.M cert.cIdx = some core)
    (hPbSpec : ∀ (_hR8 : cert.R ≤ 8) (_hK1 : 1 ≤ cert.K) (_hKLe : cert.K ≤ 65536) (_hνLe : cert.ν ≤ 80000)
      (_hShift : cert.tShift ≤ 80) (_hduShift : cert.duShift ≤ 80) (_hM1 : 1 ≤ cert.M) (_hcIdx : cert.cIdx < cert.M)
      (_hν1 : 1 ≤ cert.ν) (_hνGe4 : 4 ≤ cert.ν)
      (_hAlphaLe : Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96 ≤ 2 ^ 100)
      (_hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
      (_hHalfDuUb : Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1 ≤ 2 ^ 98)
      (_hgapDiv : Nat.shiftLeft cert.maxGap80 16 ≤
        Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2 +
        (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2) / 1024)
      (_htcLe : tCenter cert ≤ 40000000001),
      let beta96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      ∃ bins : Nat → Finset Nat,
        pb.kIdx = cert.K ∧
        (∀ k < cert.K, ∀ m ∈ bins k, 1 ≤ m ∧ m ≤ cert.ν) ∧
        (∀ k < cert.K, ∀ m ∈ bins k,
          |Real.log m - (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2)))| ≤
            ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) ∧
        (∀ k1 < cert.K, ∀ k2 < cert.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
        (∀ m, 1 ≤ m → m ≤ cert.ν → ∃ k < cert.K, m ∈ bins k) ∧
        pb.Good (tCenter cert) (duR cert / 2) ((beta96 : ℝ) / Q96R) cert.R bins)
    (hok : checkOSWindowWithCoreV53 cert core pb = true)
    (hEnds : ∀ p ∈ adjacentPairs cert.sampleIdxs,
      (lo : ℝ) ≤ gridPoint cert p.1 ∧ gridPoint cert p.2 ≤ (hi : ℝ))
    (hCount : ZetaWindow.count (lo : ℝ) (hi : ℝ) ≤ cert.sampleIdxs.length - 1) :
    Buthe.CriticalLineOn lo hi ∧ (ZetaWindow.occurrences (lo : ℝ) (hi : ℝ)).Nodup := by
  obtain ⟨_, hSep, hZeros⟩ := checkOSWindowWithCoreV53_zeros hValid hGuards hCore hPbSpec hok
  let inside : Nat × Nat → ℂ → Prop := fun p z => gridPoint cert p.1 < z.im ∧ z.im < gridPoint cert p.2
  have hDisj : (adjacentPairs cert.sampleIdxs).Pairwise fun p q => ∀ z, inside p z → inside q z → False :=
    hSep.imp fun hpq z hp hq => by linarith only [hp.2, hq.1, hpq]
  have hWit : ∀ p ∈ adjacentPairs cert.sampleIdxs,
      ∃ z, z ∈ ZetaWindow.occurrences (lo : ℝ) (hi : ℝ) ∧ inside p z ∧ z.re = 1 / 2 := by
    intro p hp; obtain ⟨t, ht1, ht2, hζ⟩ := hZeros p hp; have hend := hEnds p hp
    refine ⟨1 / 2 + Complex.I * (t : ℂ), ZetaWindow.mem_occurrences.mpr ?_, ?_, by simp⟩
    · refine ⟨by simp, by simp; norm_num, ?_, ?_, hζ⟩
      · simp; linarith only [hend.1, ht1]
      · simp; linarith only [hend.2, ht2]
    · simp [inside, ht1, ht2]
  have hUpper : (ZetaWindow.occurrences (lo : ℝ) (hi : ℝ)).length ≤ (adjacentPairs cert.sampleIdxs).length := by
    rw [adjacentPairs_length]; exact hCount
  have iso := isolate_of_upper_bound hDisj hWit hUpper
  refine ⟨fun z hz => ?_, iso.simple⟩
  exact (iso.covers z (ZetaWindow.mem_occurrences.mpr hz)).1

/-- END-TO-END BRIDGE TO `Buthe.CriticalLineOn lo hi` for packed-gaps `checkOSWindowWithCoreV53Packed`. -/
theorem criticalLineOn_of_osWindowV53Packed {lo hi : ℕ} {certBase : OSWindowCert}
    {initIdx : Nat} {gapWords : List Nat} {core : BluesteinCore} {pb : PackBundle}
    (hValid : ({ certBase with sampleIdxs := unpackGapWords initIdx gapWords } : OSWindowCert).Valid)
    (hGuards : V53CertGuards { certBase with sampleIdxs := unpackGapWords initIdx gapWords })
    (hCore : buildBluesteinCore (Nat.shiftRight (Nat.mul (Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift))
      (Nat.shiftLeft certBase.hNum (Nat.sub 96 certBase.tShift))) 96) certBase.K certBase.M certBase.cIdx = some core)
    (hPbSpec : ∀ (_hR8 : certBase.R ≤ 8) (_hK1 : 1 ≤ certBase.K) (_hKLe : certBase.K ≤ 65536) (_hνLe : certBase.ν ≤ 80000)
      (_hShift : certBase.tShift ≤ 80) (_hduShift : certBase.duShift ≤ 80) (_hM1 : 1 ≤ certBase.M) (_hcIdx : certBase.cIdx < certBase.M)
      (_hν1 : 1 ≤ certBase.ν) (_hνGe4 : 4 ≤ certBase.ν)
      (_hAlphaLe : Nat.shiftRight (Nat.mul (Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift))
        (Nat.shiftLeft certBase.hNum (Nat.sub 96 certBase.tShift))) 96 ≤ 2 ^ 100)
      (_hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift)) 1)
      (_hHalfDuUb : Nat.shiftRight (Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift)) 1 ≤ 2 ^ 98)
      (_hgapDiv : Nat.shiftLeft certBase.maxGap80 16 ≤
        Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift) / 2 +
        (Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift) / 2) / 1024)
      (_htcLe : tCenter { certBase with sampleIdxs := unpackGapWords initIdx gapWords } ≤ 40000000001),
      let beta96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft certBase.duNum (Nat.sub 96 certBase.duShift))
        (Nat.shiftLeft certBase.hNum (Nat.sub 96 certBase.tShift))) 96) 1
      ∃ bins : Nat → Finset Nat,
        pb.kIdx = certBase.K ∧
        (∀ k < certBase.K, ∀ m ∈ bins k, 1 ≤ m ∧ m ≤ certBase.ν) ∧
        (∀ k < certBase.K, ∀ m ∈ bins k,
          |Real.log m - (duR certBase / 2 + (k : ℝ) * (2 * (duR certBase / 2)))| ≤
            ((Nat.shiftLeft certBase.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) ∧
        (∀ k1 < certBase.K, ∀ k2 < certBase.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
        (∀ m, 1 ≤ m → m ≤ certBase.ν → ∃ k < certBase.K, m ∈ bins k) ∧
        pb.Good (tCenter { certBase with sampleIdxs := unpackGapWords initIdx gapWords })
          (duR certBase / 2) ((beta96 : ℝ) / Q96R) certBase.R bins)
    (hok : checkOSWindowWithCoreV53Packed certBase initIdx gapWords core pb = true)
    (hEnds : ∀ p ∈ adjacentPairs (unpackGapWords initIdx gapWords),
      (lo : ℝ) ≤ gridPoint certBase p.1 ∧ gridPoint certBase p.2 ≤ (hi : ℝ))
    (hCount : ZetaWindow.count (lo : ℝ) (hi : ℝ) ≤ (unpackGapWords initIdx gapWords).length - 1) :
    Buthe.CriticalLineOn lo hi ∧ (ZetaWindow.occurrences (lo : ℝ) (hi : ℝ)).Nodup :=
  criticalLineOn_of_osWindowV53 hValid hGuards hCore hPbSpec hok hEnds hCount

end Buthe.StageTwo.Opt.OSV53Bridge
