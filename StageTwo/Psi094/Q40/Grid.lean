import Opt.Stage2TopWindowGlue
import Psi094.Q40.Conv
import Psi094.Q40.Combine
import Psi094.Q40.Sieve

namespace Psi094.Q40
open Complex Finset Native Enclosure Zeta.RiemannSiegel
open Buthe.StageTwo Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.StageTwo.Opt.OSKroneckerQ40 (Q40R Q40R_pos Q80R)
set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 0


open Real Buthe Buthe.StageTwo.ZetaWindow Buthe.StageTwo.WindowTuring
open Buthe.Opt.OSFFTSincNarrow Buthe.Opt.OSFFTSincBridge
open Buthe.Opt.Stage2TopWindowGlue (n48ToF128 n48ToF128_encloses)
private theorem Q_eq_pow128R : ((Q : Nat) : ℝ) = (2 : ℝ) ^ BITS := by
  rw [show Q = 2 ^ BITS from rfl, Nat.cast_pow, Nat.cast_ofNat]

private theorem Q_eq_Q48_mul_pow80 : ((Q : Nat) : ℝ) = Q48R * ((2 ^ 80 : Nat) : ℝ) := by
  rw [Q_eq_pow128R, Q48R_eq_pow48, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]

private theorem eq_true_of_not_neg {b : Bool} (h : ¬((!b) = true)) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

def checkOneGridSampleOSFFT (cert : OSWindowCert) (logNu : F128) (core : BluesteinCore)
    (bigs : List Nat) (sums : List (Nat × Nat)) (kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 : Nat)
    (m : Nat) (sVal : CN48) : Bool :=
  if !(Nat.blt m cert.M) then false
  else
    let slot := m + (cert.K - 1)
    let shBits := slot * KRON40_SLOT
    let wRaw := Nat.land (Nat.shiftRight core.wConv shBits) KRON40_MASK324
    let wRe := Nat.land wRaw KRON40_MASK108
    let wIm := Nat.shiftRight wRaw KRON40_SUB
    let dNeg := Nat.blt m cert.cIdx
    let dAbs := if dNeg then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx
    let δMag96 := Nat.mul h96 dAbs
    let zMag48 := Nat.shiftRight (Nat.mul δMag96 halfDu96) 144
    let rawC := extractCombineOrders40 shBits kBaBc2 wRe wIm dNeg zMag48 0 false Q48 B48 B48 bigs sums
    -- Exact `F128` rotation angle `φ = (log ν / 2) * t_m - δ_m * (du / 2) - β * d_m²`
    let tF := F128.ofRat false (cert.t0Num + m * cert.hNum) (1 <<< cert.tShift)
    let duHalfF := F128.ofRat false cert.duNum (1 <<< (cert.duShift + 1))
    let hF := F128.ofRat false cert.hNum (1 <<< cert.tShift)
    let dInt : Int := (m : Int) - (cert.cIdx : Int)
    let δF := hF.smul dInt
    let zF := δF.mul duHalfF
    let betaF := F128.ofRat false halfAlpha96 (1 <<< 96)
    let quadF := betaF.smul (dInt * dInt)
    let φF := ((logNu.divPow2 1).mul tF).sub (zF.add quadF)
    match cosSin128 φF with
    | none => false
    | some cs =>
      let rawF : C128 := (n48ToF128 rawC.re, n48ToF128 rawC.im)
      let rotF : C128 := C128.mul cs rawF
      let diff128 := ((n48ToF128 sVal.re).sub rotF.1).absBound +
                     ((n48ToF128 sVal.im).sub rotF.2).absBound
      Nat.ble (diff128 + (rawErr48 <<< 80)) (epsGrid48 <<< 80)

def checkGridStencilOSFFTAux (cert : OSWindowCert) (logNu : F128) (core : BluesteinCore)
    (bigs : List Nat) (sums : List (Nat × Nat)) (kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 : Nat) :
    Nat → List CN48 → Bool
  | _, [] => true
  | mCur, s :: ss =>
    checkOneGridSampleOSFFT cert logNu core bigs sums kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 mCur s &&
    checkGridStencilOSFFTAux cert logNu core bigs sums kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 (mCur + 1) ss

/-- Certify a batch of OS-FFT grid stencils `(mStart, sGrid)` against `centeredMainPoly cert.ν`,
    running `collectConvOrders40` ONCE across all stencils! -/
def checkGridStencilsOSFFT (cert : OSWindowCert) (core : BluesteinCore) (pb : PackBundle40)
    (logNu : F128) (epsGrid48 : Nat) (stencils : List (Nat × List CN48)) : Bool :=
  if !(Nat.ble 1 cert.R && Nat.ble cert.R 8 &&
       Nat.ble 1 cert.K && Nat.ble cert.K 65536 &&
       Nat.ble 1 cert.M && Nat.ble cert.M 65536 &&
       Nat.blt cert.cIdx cert.M &&
       Nat.ble 4 cert.ν && Nat.ble cert.ν 80000 &&
       Nat.ble cert.tShift 80 && Nat.ble cert.duShift 80 &&
       (core.K == cert.K) && (core.M == cert.M) && (core.cIdx == cert.cIdx)) then false
  else
    let tcNum := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
    let tcInt := Nat.shiftRight tcNum cert.tShift
    let h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
    let du96 := Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)
    let halfDu96 := Nat.shiftRight du96 1
    let alpha96 := Nat.shiftRight (Nat.mul du96 h96) 96
    let halfAlpha96 := Nat.shiftRight alpha96 1
    let maxGap96 := Nat.shiftLeft cert.maxGap80 16
    let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
    let maxZ48 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96) 144) 2
    let maxGapZ48 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) maxGap96) 144) 2
    if !(Nat.ble 100 tcInt && Nat.ble tcInt 40000000000 &&
         Nat.ble (Nat.shiftLeft 1 77) halfDu96 &&
         Nat.ble halfDu96 (Nat.shiftLeft 1 98) &&
         Nat.ble maxGap96 (Nat.add halfDu96 (Nat.shiftRight halfDu96 10)) &&
         Nat.ble maxZ48 (Nat.shiftRight Q48 1) &&
         Nat.ble maxGapZ48 Q48 &&
         Nat.ble alpha96 (Nat.shiftLeft 1 100)) then false
    else
      let hasPartial := !Nat.beq pb.slotInChunk 0
      let convProds := collectConvOrders40 cert.R cert.K core.pConv hasPartial pb
      let maxL1 := maxL1Aux40 convProds 0
      if !(Nat.ble maxL1 (Nat.shiftLeft 1000 40)) then false
      else
        let maxConvErr48 := maxConvErrAux40 convProds 84992
        let bigs := extractBigs40 convProds
        let sums := extractSums40 convProds
        let zPowHi := zPow48Hi maxGapZ48 cert.R Q48
        let taylorRad48 := Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) zPowHi) (factNat cert.R)) 4
        let sieveErr48 := Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
          (Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096
        let baseErr48 := Nat.add (Nat.add taylorRad48 (Nat.mul 6 maxConvErr48)) sieveErr48
        let rawErr48 := (baseErr48 + 1) / 2
        let kBaBc2 := Nat.mul (Nat.mul (Nat.mul 2 cert.K) KRON40_BA) KRON40_BC
        stencils.all fun st =>
          checkGridStencilOSFFTAux cert logNu core bigs sums kBaBc2 halfDu96 h96 halfAlpha96
            rawErr48 epsGrid48 st.1 st.2

private theorem collectConvOrders_len_glue {R K pConv : Nat} {hasPartial : Bool} {pb : PackBundle40}
    (hR8 : R ≤ 8) : (collectConvOrders40 R K pConv hasPartial pb).length = R := by
  unfold collectConvOrders40
  simp [Nat.min_eq_left hR8]

private theorem collectConvOrders_get_glue {R K pConv : Nat} {hasPartial : Bool} {pb : PackBundle40}
    (hR8 : R ≤ 8) (r : Nat) (hr : r < R) :
    (collectConvOrders40 R K pConv hasPartial pb)[r]'(by rw [collectConvOrders_len_glue hR8]; exact hr) =
      finalizeOrder40 K pConv hasPartial (pb.getSt r) := by
  unfold collectConvOrders40
  simp only [List.getElem_map, List.getElem_take]
  have hr8 : r < 8 := Nat.lt_of_lt_of_le hr hR8
  match r, hr8 with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl

private theorem ble_ite_eq_max (a b : Nat) : (if Nat.ble a b then b else a) = max a b := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h]; simp only [ite_true]; exact (Nat.max_eq_right h).symm
  · have hb : Nat.ble a b = false := Bool.eq_false_iff.mpr fun hc => h (Nat.le_of_ble_eq_true hc)
    rw [hb]; simp only [Bool.false_eq_true, ite_false]; exact (Nat.max_eq_left (by omega)).symm

private theorem maxL1Aux_ge_glue :
    ∀ (os : List ConvOrderProd40) (acc : Nat),
      acc ≤ maxL1Aux40 os acc ∧ ∀ o ∈ os, o.l1A ≤ maxL1Aux40 os acc
  | [], acc => ⟨le_rfl, fun _ h => by simp at h⟩
  | o :: os, acc => by
    unfold maxL1Aux40; rw [ble_ite_eq_max]
    have ⟨h1, h2⟩ := maxL1Aux_ge_glue os (max acc o.l1A)
    exact ⟨le_trans (le_max_left _ _) h1, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hm
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hm⟩

private theorem maxConvErrAux_ge_glue :
    ∀ (os : List ConvOrderProd40) (acc : Nat),
      acc ≤ maxConvErrAux40 os acc ∧ ∀ o ∈ os, o.convErr48 ≤ maxConvErrAux40 os acc
  | [], acc => ⟨le_rfl, fun _ h => by simp at h⟩
  | o :: os, acc => by
    unfold maxConvErrAux40; rw [ble_ite_eq_max]
    have ⟨h1, h2⟩ := maxConvErrAux_ge_glue os (max acc o.convErr48)
    exact ⟨le_trans (le_max_left _ _) h1, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hm
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hm⟩

private theorem sum_bins_eq_Icc_glue {K ν : Nat} {bins : Nat → Finset Nat}
    (hPart : (∀ k < K, ∀ n ∈ bins k, 1 ≤ n ∧ n ≤ ν) ∧
             (∀ k1 < K, ∀ k2 < K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
             (∀ n, 1 ≤ n → n ≤ ν → ∃ k < K, n ∈ bins k))
    {α : Type*} [AddCommMonoid α] (f : Nat → α) :
    ∑ k ∈ range K, ∑ n ∈ bins k, f n = ∑ n ∈ Finset.Icc 1 ν, f n := by
  rw [← Finset.sum_biUnion (fun k1 hk1 k2 hk2 hne =>
    hPart.2.1 k1 (Finset.mem_range.mp hk1) k2 (Finset.mem_range.mp hk2) hne)]
  congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc]
  exact ⟨fun ⟨k, hk, hn⟩ => hPart.1 k hk n hn, fun ⟨h1, h2⟩ => hPart.2.2 n h1 h2⟩

private theorem extractBigs_len_glue (os : List ConvOrderProd40) : (extractBigs40 os).length = os.length := by
  induction os with | nil => rfl | cons _ _ ih => simp [extractBigs40, ih]

private theorem extractSums_len_glue (os : List ConvOrderProd40) : (extractSums40 os).length = os.length := by
  induction os with | nil => rfl | cons _ _ ih => simp [extractSums40, ih]

private theorem extractBigs_get_glue (os : List ConvOrderProd40) (i : Nat) (hi : i < os.length) :
    (extractBigs40 os)[i]'(by rw [extractBigs_len_glue]; exact hi) = os[i].bigProd := by
  induction os generalizing i with
  | nil => simp at hi
  | cons o os ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (by simp at hi; omega)

private theorem extractSums_get_glue (os : List ConvOrderProd40) (i : Nat) (hi : i < os.length) :
    (extractSums40 os)[i]'(by rw [extractSums_len_glue]; exact hi) = (os[i].sumARe, os[i].sumAIm) := by
  induction os generalizing i with
  | nil => simp at hi
  | cons o os ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (by simp at hi; omega)

private theorem sum_half_pow_fact_le_glue {R : Nat} (hR8 : R ≤ 8) :
    ∑ r ∈ range R, ((1 / 2 : ℝ) ^ r / (Nat.factorial r : ℝ)) ≤ 1.65 := by
  have hle : ∑ r ∈ range R, ((1 / 2 : ℝ) ^ r / (Nat.factorial r : ℝ)) ≤
      ∑ r ∈ range 8, ((1 / 2 : ℝ) ^ r / (Nat.factorial r : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hR8) (fun _ _ _ => by positivity)
  exact hle.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])

private theorem sum_range_nat_le_28_glue {R : Nat} (hR8 : R ≤ 8) :
    ∑ r ∈ range R, (r : ℝ) ≤ 28 := by
  have hle : ∑ r ∈ range R, (r : ℝ) ≤ ∑ r ∈ range 8, (r : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hR8) (fun _ _ _ => by positivity)
  exact hle.trans (by norm_num [Finset.sum_range_succ])

/-- Single-sample soundness for `checkOneGridSampleOSFFT`. -/
private theorem checkOneGridSampleOSFFT_sound
    {cert : OSWindowCert} {logNu : F128} {core : BluesteinCore}
    {bigs : List Nat} {sums : List (Nat × Nat)}
    {kBaBc2 halfDu96 h96 halfAlpha96 maxL1 maxConvErr48 taylorRad48 sieveErr48 rawErr48 epsGrid48 m : Nat}
    {sVal : CN48} {cRe cIm : Nat → Nat} {bins : Nat → Finset Nat}
    (hlogNu : logNu.Encloses (Real.log (cert.ν : ℝ)))
    (hR1 : 1 ≤ cert.R) (hR8 : cert.R ≤ 8)
    (hK1 : 1 ≤ cert.K) (_hKLe : cert.K ≤ 65536) (_hM1 : 1 ≤ cert.M) (_hMLe : cert.M ≤ 65536)
    (hcIdx : cert.cIdx < cert.M) (hν4 : 4 ≤ cert.ν) (hνLe : cert.ν ≤ 80000)
    (_hShift : cert.tShift ≤ 80) (_hduShift : cert.duShift ≤ 80)
    (hHalfDuLb : 2 ^ 77 ≤ halfDu96) (_hAlphaLe : halfAlpha96 ≤ 2 ^ 99)
    (_hh96 : h96 = Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
    (_hdu96 : halfDu96 = Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
    (hhdR : (halfDu96 : ℝ) / Q96R = duR cert / 2)
    (hhR96 : (h96 : ℝ) / Q96R = hR cert)
    (hmaxZ : Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx))) halfDu96) 144) 2 ≤ Nat.shiftRight Q48 1)
    (_hmaxGapZ : Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx))) (Nat.shiftLeft cert.maxGap80 16)) 144) 2 ≤ Q48)
    (htcGe : 100 ≤ Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift)
    (hmaxL1 : maxL1 ≤ Nat.shiftLeft 1000 40)
    (hConvGe : 84992 ≤ maxConvErr48)
    (htayEq : taylorRad48 = Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1))
      (zPow48Hi (Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)))
        (Nat.shiftLeft cert.maxGap80 16)) 144) 2) cert.R Q48)) (factNat cert.R)) 4)
    (hsieveEq : sieveErr48 = Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
      (Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift) cert.ν)
        (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096)
    (hrawErrGe : (taylorRad48 + 6 * maxConvErr48 + sieveErr48 : ℝ) / (2 * Q48R) ≤ (rawErr48 : ℝ) / Q48R)
    (hBinsPart :
      (∀ k < cert.K, ∀ n ∈ bins k, 1 ≤ n ∧ n ≤ cert.ν) ∧
      (∀ k1 < cert.K, ∀ k2 < cert.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
      (∀ n, 1 ≤ n → n ≤ cert.ν → ∃ k < cert.K, n ∈ bins k))
    (hBinsGap : ∀ k < cert.K, ∀ n ∈ bins k,
      |Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)| ≤
        ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((n - 1 : Nat) : ℝ) / Q96R)
    (hwExtract : ∀ mm < cert.M,
      let wRaw := Nat.land (Nat.shiftRight core.wConv ((mm + (cert.K - 1)) * KRON40_SLOT)) KRON40_MASK324
      Nat.land wRaw KRON40_MASK108 = ∑ k ∈ range cert.K, cRe (mm + (cert.K - 1) - k) ∧
      Nat.shiftRight wRaw KRON40_SUB = ∑ k ∈ range cert.K, cIm (mm + (cert.K - 1) - k))
    (hlenB : bigs.length = cert.R) (hlenS : sums.length = cert.R)
    (hDec : ∀ mm < cert.M, ∀ (r : Nat) (hr1 : r < bigs.length) (hr2 : r < sums.length),
      let sh := (mm + (cert.K - 1)) * KRON40_SLOT
      let raw := Nat.land (Nat.shiftRight (bigs[r]'hr1) sh) KRON40_MASK324
      let wRe := ∑ k ∈ range cert.K, cRe (mm + (cert.K - 1) - k)
      let wIm := ∑ k ∈ range cert.K, cIm (mm + (cert.K - 1) - k)
      let dec := decodeSlotQ40 kBaBc2 (sums[r]'hr2).1 (sums[r]'hr2).2 wRe wIm raw
      let target := expI (((halfAlpha96 : ℝ) / Q96R) * (((mm : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) ^ 2) *
        ∑ k ∈ range cert.K, expI (-(((mm : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) * (k : ℝ) * (duR cert * hR cert)) *
          binTarget (tCenter cert) (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r
      ‖cn48Val dec - target‖ ≤ (maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range cert.K, binSieveErr (tCenter cert) (bins k) ∧
      ‖cn48Val dec‖ ≤ 1.01 * ((maxL1 : ℝ) / Q40R) + 2 / Q48R)
    (hok : checkOneGridSampleOSFFT cert logNu core bigs sums kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 m sVal = true) :
    ‖cn48Val sVal - centeredMainPoly cert.ν (gridPoint cert m)‖ ≤ (epsGrid48 : ℝ) / Q48R := by
  unfold checkOneGridSampleOSFFT at hok; dsimp only at hok
  split at hok
  · cases hok
  rename_i hmLtB
  have hmLt : m < cert.M := Nat.blt_eq.mp (eq_true_of_not_neg hmLtB)
  set tR : ℝ := gridPoint cert m
  set tcR : ℝ := tCenter cert
  set dInt : ℝ := (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ)
  set δR : ℝ := dInt * hR cert
  set zR : ℝ := δR * (duR cert / 2)
  set betaR : ℝ := (halfAlpha96 : ℝ) / Q96R
  set dNeg := Nat.blt m cert.cIdx
  set dAbs := if dNeg then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx
  set δMag96 := Nat.mul h96 dAbs
  set zMag48 := Nat.shiftRight (Nat.mul δMag96 halfDu96) 144
  set slot := m + (cert.K - 1)
  set shBits := slot * KRON40_SLOT
  set wRaw := Nat.land (Nat.shiftRight core.wConv shBits) KRON40_MASK324
  set wRe := Nat.land wRaw KRON40_MASK108
  set wIm := Nat.shiftRight wRaw KRON40_SUB
  set rawC := extractCombineOrders40 shBits kBaBc2 wRe wIm dNeg zMag48 0 false Q48 B48 B48 bigs sums
  set maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
  have hdAbsLe : dAbs ≤ maxDeltaIdx := by
    dsimp only [dAbs, dNeg, maxDeltaIdx]; split_ifs with hlt
    · have := Nat.blt_eq.mp hlt; simp only [nat_sub_eq]; omega
    · simp only [nat_sub_eq]; omega
  have hdIntAbs : |dInt| = (dAbs : ℝ) := by
    dsimp only [dInt, dAbs, dNeg]
    by_cases hlt : m < cert.cIdx
    · simp only [Nat.blt_eq.mpr hlt, ite_true, nat_sub_eq]
      have hltR : (m : ℝ) < (cert.cIdx : ℝ) := by exact_mod_cast hlt
      have hcast : (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) = (m : ℝ) - (cert.cIdx : ℝ) := by push_cast; ring
      rw [hcast, abs_of_neg (by linarith), Nat.cast_sub hlt.le]; ring
    · simp only [Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h)), Bool.false_eq_true, ite_false, nat_sub_eq]
      have hgeR : (cert.cIdx : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show cert.cIdx ≤ m by omega)
      have hcast : (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) = (m : ℝ) - (cert.cIdx : ℝ) := by push_cast; ring
      rw [hcast, abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]
  have hδAbs : |δR| = (δMag96 : ℝ) / Q96R := by
    dsimp only [δR, δMag96]
    rw [abs_mul, hdIntAbs, abs_of_nonneg (by unfold hR; positivity), ← hhR96, nat_mul_eq, Nat.cast_mul]; ring
  have hzAbs : |zR| = ((Nat.mul δMag96 halfDu96 : Nat) : ℝ) / ((2 ^ 144 : Nat) : ℝ) / Q48R := by
    have hpow : ((2 ^ 144 : Nat) : ℝ) * Q48R = Q96R * Q96R := by
      rw [Q48R_eq_pow48, Q96R_eq_pow96]; norm_num [← pow_add]
    calc |zR| = |δR| * |duR cert / 2| := abs_mul _ _
      _ = ((δMag96 : ℝ) / Q96R) * ((halfDu96 : ℝ) / Q96R) := by
          rw [hδAbs, abs_of_nonneg (by unfold duR; positivity), ← hhdR]
      _ = ((Nat.mul δMag96 halfDu96 : Nat) : ℝ) / (Q96R * Q96R) := by
          rw [div_mul_div_comm, nat_mul_eq, Nat.cast_mul]
      _ = ((Nat.mul δMag96 halfDu96 : Nat) : ℝ) / ((2 ^ 144 : Nat) : ℝ) / Q48R := by
          rw [← hpow, div_div]
  have hzMagErr : abs ((zMag48 : ℝ) / Q48R - |zR|) ≤ 1 / Q48R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul δMag96 halfDu96) 144
    rw [hzAbs, ← sub_div, abs_div, abs_of_pos Q48R_pos]
    exact div_le_div_of_nonneg_right hsh Q48R_pos.le
  have hzMagLeN : zMag48 + 2 ≤ Q48 / 2 := by
    have h1 : zMag48 ≤ Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) halfDu96) 144 := by
      dsimp only [zMag48, δMag96]; rw [nat_shiftRight_div, nat_shiftRight_div]
      simp only [nat_mul_eq]
      exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdAbsLe))
    have hq : Nat.shiftRight Q48 1 = Q48 / 2 := by rw [nat_shiftRight_div, pow_one]
    rw [hq, nat_add_eq] at hmaxZ; omega
  have hzMagLe : (zMag48 : ℝ) / Q48R ≤ 1 / 2 := by
    rw [div_le_div_iff₀ Q48R_pos (by norm_num : (0 : ℝ) < 2), show (Q48R : ℝ) = (Q48 : ℝ) from rfl]
    exact_mod_cast (show zMag48 * 2 ≤ Q48 by unfold Q48 at hzMagLeN ⊢; omega)
  have hzLe : |zR| ≤ 1 / 2 := by
    have h1 := (abs_le.mp hzMagErr).1
    have h2 : ((zMag48 + 2 : Nat) : ℝ) / Q48R ≤ 1 / 2 := by
      rw [div_le_div_iff₀ Q48R_pos (by norm_num : (0 : ℝ) < 2), show (Q48R : ℝ) = (Q48 : ℝ) from rfl]
      exact_mod_cast (show (zMag48 + 2) * 2 ≤ Q48 by unfold Q48 at hzMagLeN ⊢; omega)
    rw [Nat.cast_add, add_div] at h2; linarith only [h1, h2]
  have hzSign : zR = if dNeg then -|zR| else |zR| := by
    have hhd0 : 0 ≤ duR cert / 2 := by unfold duR; positivity
    have hh0 : 0 ≤ hR cert := by unfold hR; positivity
    dsimp only [zR, δR, dInt, dNeg]
    by_cases hlt : m < cert.cIdx
    · simp only [Nat.blt_eq.mpr hlt, ite_true]
      have hltR : (m : ℝ) < (cert.cIdx : ℝ) := by exact_mod_cast hlt
      have hdNegR : (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) ≤ 0 := by push_cast; linarith only [hltR]
      have hneg : (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) * hR cert * (duR cert / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hdNegR hh0) hhd0
      rw [abs_of_nonpos hneg, neg_neg]
    · simp only [Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h)), Bool.false_eq_true, ite_false]
      have hgeR : (cert.cIdx : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show cert.cIdx ≤ m by omega)
      have hdPosR : 0 ≤ (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) := by push_cast; linarith only [hgeR]
      have hpos : 0 ≤ (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) * hR cert * (duR cert / 2) :=
        mul_nonneg (mul_nonneg hdPosR hh0) hhd0
      rw [abs_of_nonneg hpos]
  -- Step 1: `extractCombineOrders_spec40`
  let targets : Nat → ℂ := fun r =>
    expI (betaR * dInt ^ 2) * ∑ k ∈ range cert.K, expI (-dInt * (k : ℝ) * (duR cert * hR cert)) *
      binTarget tcR (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r
  let ordErr : ℝ := (maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range cert.K, binSieveErr tcR (bins k)
  let sumTarget : ℂ := ∑ r ∈ range cert.R, ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * targets r
  have h40 := Q40R_pos
  have hmaxL1R : (maxL1 : ℝ) / Q40R ≤ 1000 := by
    rw [div_le_iff₀ Q40R_pos, show (Q40R : ℝ) = ((2 ^ 40 : Nat) : ℝ) by unfold Q40R; norm_num]
    exact_mod_cast (by simpa [nat_shiftLeft_mul] using hmaxL1 : maxL1 ≤ 1000 * 2 ^ 40)
  have hordNN : 0 ≤ ordErr := by
    dsimp only [ordErr]
    exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by
      unfold binSieveErr; exact Finset.sum_nonneg fun _ _ => by
        have htcNN : 0 ≤ tcR := by unfold tcR tCenter gridPoint; positivity
        positivity)
  have hrawErr0 := extractCombineOrders_spec40 (shBits := shBits) (kBaBc2 := kBaBc2) (wRe := wRe) (wIm := wIm)
    hzSign hzLe hzMagErr hzMagLe
    bigs 0 false Q48 B48 B48 sums targets (fun _ => ordErr) ((maxL1 : ℝ) / Q40R)
    (by omega) (by omega) (by positivity) hmaxL1R (fun _ _ => hordNN)
    (by simp only [n48Val_B48, abs_zero, pow_zero, sub_self, mul_zero, le_refl])
    (by simp only [n48Val_B48, abs_zero, pow_zero, sub_self, mul_zero, le_refl])
    (by simp only [Bool.false_eq_true, ite_false, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, Nat.cast_zero, mul_zero, zero_div, show (Q48R : ℝ) = (Q48 : ℝ) from rfl,
      div_self Q48R_pos.ne', sub_self, abs_zero, le_refl])
    (by rw [show (Q48R : ℝ) = (Q48 : ℝ) from rfl, div_self Q48R_pos.ne']; norm_num)
    (fun r hr1 hr2 => by
      have hw := hwExtract m hmLt; dsimp only at hw
      have hd := hDec m hmLt r hr1 hr2; dsimp only at hd
      dsimp only [wRe, wIm, wRaw, shBits, slot]
      rw [hw.1, hw.2]
      simpa only [Nat.zero_add] using hd)
  simp only [show cn48Val ⟨B48, B48⟩ = 0 from cn48Val_zero, zero_add, hlenB] at hrawErr0
  have hrawErr : ‖cn48Val rawC - sumTarget‖ ≤
      1.65 * ordErr + (112 * (1.01 * ((maxL1 : ℝ) / Q40R) + 2 / Q48R) + 12) / Q48R := by
    refine hrawErr0.trans ?_
    rw [Finset.sum_add_distrib]
    have hA : ∑ r ∈ range cert.R, (|zR| ^ r / (Nat.factorial r : ℝ)) * ordErr ≤ 1.65 * ordErr := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hordNN
      exact (Finset.sum_le_sum fun r _ => div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hzLe r)
        (Nat.cast_nonneg _)).trans (sum_half_pow_fact_le_glue hR8)
    have hB : ∑ r ∈ range cert.R, ((4 * (r : ℝ) * (1.01 * ((maxL1 : ℝ) / Q40R) + 2 / Q48R) + 1.42) / Q48R) ≤
        (112 * (1.01 * ((maxL1 : ℝ) / Q40R) + 2 / Q48R) + 12) / Q48R := by
      rw [← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsr := sum_range_nat_le_28_glue hR8
      have hR_le : (cert.R : ℝ) ≤ 8 := by exact_mod_cast hR8
      have hpos : 0 ≤ 1.01 * ((maxL1 : ℝ) / Q40R) + 2 / Q48R := by positivity
      have h1 : 4 * (∑ r ∈ range cert.R, (r : ℝ)) * (1.01 * ((maxL1 : ℝ) / Q40R) + 2 / Q48R) ≤
          112 * (1.01 * ((maxL1 : ℝ) / Q40R) + 2 / Q48R) := by
        calc _ ≤ (4 * 28) * (1.01 * ((maxL1 : ℝ) / Q40R) + 2 / Q48R) :=
            mul_le_mul_of_nonneg_right (by linarith only [hsr]) hpos
          _ = 112 * _ := by ring
      linarith only [h1, hR_le]
    exact add_le_add hA hB
  -- Step 2: Taylor approximation `BSN.headSumC` vs `expI (-zR - betaR * dInt^2) * sumTarget`
  have htEq : tR = tcR + δR := gridPoint_eq_tCenter_add cert m
  set maxGapZ48 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) (Nat.shiftLeft cert.maxGap80 16)) 144) 2
  have htayBound :
      ‖BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1) -
        expI (-zR - betaR * dInt ^ 2) * sumTarget‖ ≤ (taylorRad48 : ℝ) / (2 * Q48R) := by
    rw [headSumC_eq_sum_dirTerm, ← sum_bins_eq_Icc_glue hBinsPart]
    have hhdPosR : (duR cert / 2 : ℝ) ≠ 0 := by
      rw [← hhdR]
      have : (0 : ℝ) < halfDu96 := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hHalfDuLb)
      exact (div_pos this Q96R_pos).ne'
    have hsumTargetEq : expI (-zR - betaR * dInt ^ 2) * sumTarget =
        ∑ k ∈ range cert.K, ∑ n ∈ bins k,
          dirTerm tcR n * expI (-δR * (duR cert / 2 + (k : ℝ) * duR cert)) *
            ∑ r ∈ range cert.R, (-Complex.I * ((δR * (Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ) := by
      dsimp only [sumTarget, targets]; rw [Finset.mul_sum]
      have hstep1 : ∀ r ∈ range cert.R,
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
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ => by rw [← Finset.mul_sum]
    rw [hsumTargetEq, ← Finset.sum_sub_distrib]
    have hmaxDeltaLe : Nat.mul h96 maxDeltaIdx ≤ 2 ^ 114 := by
      have hmulLe : Nat.mul h96 maxDeltaIdx * halfDu96 < 2 ^ 47 * 2 ^ 144 := by
        have hq : Nat.shiftRight Q48 1 = 2 ^ 47 := by unfold Q48; decide
        rw [hq, nat_shiftRight_div, nat_add_eq, nat_mul_eq] at hmaxZ
        exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mp (by omega)
      have hmul2 : Nat.mul h96 maxDeltaIdx * 2 ^ 77 < 2 ^ 114 * 2 ^ 77 := by
        have h1 := Nat.mul_le_mul_left (Nat.mul h96 maxDeltaIdx) hHalfDuLb
        have h2 : (2 ^ 47 : Nat) * 2 ^ 144 = 2 ^ 114 * 2 ^ 77 := by decide
        exact lt_of_le_of_lt h1 (h2 ▸ hmulLe)
      exact (Nat.lt_of_mul_lt_mul_right hmul2).le
    have htermB : ∀ k ∈ range cert.K,
        ‖∑ n ∈ bins k, dirTerm tR n - ∑ n ∈ bins k,
          dirTerm tcR n * expI (-δR * (duR cert / 2 + (k : ℝ) * duR cert)) *
            ∑ r ∈ range cert.R, (-Complex.I * ((δR * (Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ)‖ ≤
        ∑ n ∈ bins k, (1 / Real.sqrt n) * (((maxGapZ48 : ℝ) / Q48R) ^ cert.R / (Nat.factorial cert.R : ℝ)) := by
      intro k hk
      have hkLt := Finset.mem_range.mp hk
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
        have h1 : |δR| * |ξ| ≤ ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) / Q96R *
            (((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((n - 1 : Nat) : ℝ) / Q96R) := by
          have hδLe : |δR| ≤ ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) / Q96R := by
            rw [hδAbs]
            have hleN : δMag96 ≤ Nat.mul h96 maxDeltaIdx := by
              dsimp only [δMag96]; simp only [nat_mul_eq]; exact Nat.mul_le_mul_left h96 hdAbsLe
            exact div_le_div_of_nonneg_right (by exact_mod_cast hleN) Q96R_pos.le
          exact mul_le_mul hδLe (hBinsGap k hkLt n hn) (abs_nonneg _) (by positivity)
        have hpow : ((2 ^ 144 : Nat) : ℝ) * Q48R = Q96R * Q96R := by
          rw [Q48R_eq_pow48, Q96R_eq_pow96]; norm_num [← pow_add]
        have hsh := (nat_shiftRight_bounds (Nat.mul (Nat.mul h96 maxDeltaIdx) (Nat.shiftLeft cert.maxGap80 16)) 144).2
        have hpart1 : ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) / Q96R * (((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R) ≤
            ((Nat.shiftRight (Nat.mul (Nat.mul h96 maxDeltaIdx) (Nat.shiftLeft cert.maxGap80 16)) 144 : Nat) : ℝ) / Q48R + 1 / Q48R := by
          rw [div_mul_div_comm, ← hpow, ← div_div, ← Nat.cast_mul, ← nat_mul_eq, ← add_div]
          exact div_le_div_of_nonneg_right hsh.le Q48R_pos.le
        have hpart2 : ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) / Q96R * (64 * ((n - 1 : Nat) : ℝ) / Q96R) ≤ 1 / Q48R := by
          have hnLeR : ((n - 1 : Nat) : ℝ) ≤ 80000 := by exact_mod_cast (show n - 1 ≤ 80000 by omega)
          have hmdR : ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) ≤ (2 ^ 114 : ℝ) := by exact_mod_cast hmaxDeltaLe
          rw [div_mul_div_comm, ← hpow, ← div_div]
          refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
          rw [div_le_one (by positivity : (0 : ℝ) < ((2 ^ 144 : Nat) : ℝ))]
          have h1p : ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) * (64 * ((n - 1 : Nat) : ℝ)) ≤ (2 ^ 114 : ℝ) * (64 * 80000) :=
            mul_le_mul hmdR (by linarith only [hnLeR]) (by positivity) (by positivity)
          have hnum : (2 ^ 114 : ℝ) * (64 * 80000) ≤ ((2 ^ 144 : Nat) : ℝ) := by norm_num
          linarith only [h1p, hnum]
        dsimp only [maxGapZ48]; rw [nat_add_eq, Nat.cast_add, add_div]
        have h2div : ((2 : Nat) : ℝ) / Q48R = 1 / Q48R + 1 / Q48R := by push_cast; ring
        have hmulD : ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) / Q96R *
            (((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((n - 1 : Nat) : ℝ) / Q96R) =
            ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) / Q96R * (((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R) +
            ((Nat.mul h96 maxDeltaIdx : Nat) : ℝ) / Q96R * (64 * ((n - 1 : Nat) : ℝ) / Q96R) := by ring
        linarith only [h1, hmulD, hpart1, hpart2, h2div]
      have htay0 := exp_neg_I_taylor_bound cert.R (δR * ξ)
      have htay : ‖expI (-δR * ξ) - ∑ r ∈ range cert.R, (-Complex.I * ((δR * ξ : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ)‖ ≤
          |δR * ξ| ^ cert.R / (Nat.factorial cert.R : ℝ) := by
        simpa only [show expI (-δR * ξ) = Complex.exp (-Complex.I * ((δR * ξ : ℝ) : ℂ)) by
          unfold expI; exact congrArg Complex.exp (by push_cast; ring)] using htay0
      have hpowLe : |δR * ξ| ^ cert.R ≤ ((maxGapZ48 : ℝ) / Q48R) ^ cert.R :=
        pow_le_pow_left₀ (abs_nonneg _) hargLe cert.R
      exact mul_le_mul_of_nonneg_left (htay.trans (div_le_div_of_nonneg_right hpowLe (Nat.cast_nonneg _))) (by positivity)
    calc ‖∑ k ∈ range cert.K, (∑ n ∈ bins k, dirTerm tR n - _)‖
        ≤ ∑ k ∈ range cert.K, ∑ n ∈ bins k, (1 / Real.sqrt n) * (((maxGapZ48 : ℝ) / Q48R) ^ cert.R / (Nat.factorial cert.R : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum htermB)
      _ = (∑ n ∈ Finset.Icc 1 cert.ν, (1 : ℝ) / Real.sqrt n) * (((maxGapZ48 : ℝ) / Q48R) ^ cert.R / (Nat.factorial cert.R : ℝ)) := by
          rw [sum_bins_eq_Icc_glue hBinsPart, ← Finset.sum_mul]
      _ ≤ (2 * Real.sqrt cert.ν) * (((maxGapZ48 : ℝ) / Q48R) ^ cert.R / (Nat.factorial cert.R : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_inv_sqrt_le cert.ν) (by positivity)
      _ ≤ (taylorRad48 : ℝ) / (2 * Q48R) := by
          have hsq : Real.sqrt cert.ν ≤ ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) := by
            have hlt : cert.ν < (Nat.sqrt cert.ν + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt cert.ν
            have hleR : (cert.ν : ℝ) ≤ ((Nat.sqrt cert.ν + 1 : Nat) : ℝ) ^ 2 := by exact_mod_cast hlt.le
            exact (Real.sqrt_le_sqrt hleR).trans (by rw [Real.sqrt_sq (Nat.cast_nonneg _), nat_add_eq])
          have hzp : ((maxGapZ48 : ℝ) / Q48R) ^ cert.R ≤ (zPow48Hi maxGapZ48 cert.R Q48 : ℝ) / Q48R := by
            simpa only [one_mul] using
              zPow48Hi_ge maxGapZ48 cert.R Q48 1 ((maxGapZ48 : ℝ) / Q48R)
                (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) le_rfl (by norm_num)
                (by rw [show (Q48R : ℝ) = (Q48 : ℝ) from rfl, div_self Q48R_pos.ne'])
          have h1 : (2 * Real.sqrt cert.ν) * (((maxGapZ48 : ℝ) / Q48R) ^ cert.R / (Nat.factorial cert.R : ℝ)) ≤
              (4 * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) * (zPow48Hi maxGapZ48 cert.R Q48 : ℝ) / (factNat cert.R : ℝ)) / (2 * Q48R) := by
            rw [factNat_eq, show (4 * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) * (zPow48Hi maxGapZ48 cert.R Q48 : ℝ) / (Nat.factorial cert.R : ℝ)) / (2 * Q48R) =
              (2 * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ)) * (((zPow48Hi maxGapZ48 cert.R Q48 : ℝ) / Q48R) / (Nat.factorial cert.R : ℝ)) by ring]
            exact mul_le_mul (by linarith only [hsq]) (div_le_div_of_nonneg_right hzp (Nat.cast_nonneg _)) (by positivity) (by positivity)
          refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
          have hfacPos : 0 < factNat cert.R := by rw [factNat_eq]; exact Nat.factorial_pos cert.R
          set numTay := Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) (zPow48Hi maxGapZ48 cert.R Q48)
          have hd := (abs_le.mp (abs_nat_div_sub_le numTay (factNat cert.R) hfacPos)).1
          have hnum : (numTay : ℝ) = 4 * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) * (zPow48Hi maxGapZ48 cert.R Q48 : ℝ) := by
            dsimp only [numTay]; simp only [nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat]
          have htayR : (taylorRad48 : ℝ) = ((numTay / factNat cert.R : Nat) : ℝ) + 4 := by
            rw [htayEq, nat_add_eq, Nat.cast_add, Nat.cast_ofNat]; rfl
          rw [← hnum, htayR]; linarith only [hd]
  -- Step 3: Sieve & combined error `≤ rawErr48 / Q48R`
  have hsieveBound : 3.3 * ∑ k ∈ range cert.K, binSieveErr tcR (bins k) ≤ (sieveErr48 : ℝ) / Q48R := by
    rw [show ∑ k ∈ range cert.K, binSieveErr tcR (bins k) =
        ∑ n ∈ Finset.Icc 1 cert.ν, (920 / Q48R + 130 * (tcR + 1) * Real.sqrt n / Q96R) from
      sum_bins_eq_Icc_glue hBinsPart _]
    have hsqNu : ∀ n ∈ Finset.Icc 1 cert.ν, Real.sqrt n ≤ ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) := by
      intro n hn
      have hnLe : (n : ℝ) ≤ (cert.ν : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      have hlt : cert.ν < (Nat.sqrt cert.ν + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt cert.ν
      have hleR : (cert.ν : ℝ) ≤ ((Nat.sqrt cert.ν + 1 : Nat) : ℝ) ^ 2 := by exact_mod_cast hlt.le
      exact (Real.sqrt_le_sqrt (hnLe.trans hleR)).trans (by rw [Real.sqrt_sq (Nat.cast_nonneg _), nat_add_eq])
    set tcInt := Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift
    have htcInt : tcR < (tcInt : ℝ) + 1 ∧ (tcInt : ℝ) ≤ tcR := by
      have hb := nat_shiftRight_bounds (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift
      have htcD : tcR = ((Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum) : Nat) : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ) := by
        dsimp only [tcR]; unfold tCenter gridPoint; rw [nat_add_eq, nat_mul_eq]
      rw [htcD]; exact ⟨hb.2, hb.1⟩
    have htc1 : tcR + 1 ≤ 1.03 * (tcInt : ℝ) := by
      have h100 : (100 : ℝ) ≤ (tcInt : ℝ) := by exact_mod_cast htcGe
      linarith only [htcInt.1, h100]
    have htermLe : ∑ n ∈ Finset.Icc 1 cert.ν, (920 / Q48R + 130 * (tcR + 1) * Real.sqrt n / Q96R) ≤
        (cert.ν : ℝ) * (920 / Q48R) + (cert.ν : ℝ) * (130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R) := by
      calc _ ≤ ∑ _n ∈ Finset.Icc 1 cert.ν, (920 / Q48R + 130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R) :=
            Finset.sum_le_sum fun n hn => add_le_add le_rfl (div_le_div_of_nonneg_right
              (mul_le_mul (by linarith only [htc1]) (hsqNu n hn) (Real.sqrt_nonneg _) (by positivity)) Q96R_pos.le)
        _ = (cert.ν : ℝ) * (920 / Q48R + 130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ = _ := by ring
    have h1 : 3.3 * ((cert.ν : ℝ) * (920 / Q48R)) ≤ ((Nat.mul cert.ν (Nat.shiftLeft 1 12) : Nat) : ℝ) / Q48R := by
      rw [nat_mul_eq, nat_shiftLeft_mul, one_mul, Nat.cast_mul, mul_div_assoc]
      rw [show (3.3 : ℝ) * ((cert.ν : ℝ) * (920 / Q48R)) = (cert.ν : ℝ) * (3036 / Q48R) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le) (Nat.cast_nonneg _)
    have h2 : 3.3 * ((cert.ν : ℝ) * (130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R)) ≤
        ((Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38 : Nat) : ℝ) / Q48R + 1 / Q48R := by
      have hsh := (nat_shiftRight_bounds (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38).2
      have hpow : ((2 ^ 38 : Nat) : ℝ) * Q48R * 1024 = Q96R := by
        rw [Q48R_eq_pow48, Q96R_eq_pow96]; norm_num [← pow_add]
      have hle : 3.3 * ((cert.ν : ℝ) * (130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R)) ≤
          ((Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1) : Nat) : ℝ) / ((2 ^ 38 : Nat) : ℝ) / Q48R := by
        rw [div_div, show ((2 ^ 38 : Nat) : ℝ) * Q48R = Q96R / 1024 by linarith only [hpow], div_div_eq_mul_div,
          nat_mul_eq, nat_mul_eq, Nat.cast_mul, Nat.cast_mul]
        rw [show 3.3 * ((cert.ν : ℝ) * (130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R)) =
            441.87 * ((tcInt : ℝ) * (cert.ν : ℝ) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ)) / Q96R by ring]
        refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
        have hnn : 0 ≤ (tcInt : ℝ) * (cert.ν : ℝ) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) := by positivity
        linarith only [hnn]
      have hshD := div_le_div_of_nonneg_right hsh.le Q48R_pos.le
      rw [add_div] at hshD; linarith only [hle, hshD]
    rw [hsieveEq]; simp only [nat_add_eq, Nat.cast_add, add_div]
    have h4096 : (1 : ℝ) / Q48R ≤ ((4096 : Nat) : ℝ) / Q48R := div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    linarith only [htermLe, h1, h2, h4096]
  have hHeadDist : ‖expI (-zR - betaR * dInt ^ 2) * cn48Val rawC -
      BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1)‖ ≤ (rawErr48 : ℝ) / Q48R := by
    have h1 : ‖expI (-zR - betaR * dInt ^ 2) * cn48Val rawC -
        expI (-zR - betaR * dInt ^ 2) * sumTarget‖ = ‖cn48Val rawC - sumTarget‖ := by
      rw [← mul_sub, norm_mul, norm_expI, one_mul]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (expI (-zR - betaR * dInt ^ 2) * cn48Val rawC)
      (expI (-zR - betaR * dInt ^ 2) * sumTarget)
      (BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1))
    rw [h1, norm_sub_rev (expI (-zR - betaR * dInt ^ 2) * sumTarget)] at htri
    have hq2 : (2 : ℝ) / Q48R ≤ 1 := by unfold Q48R Q48; norm_num
    have hconv : (84992 : ℝ) ≤ (maxConvErr48 : ℝ) := by exact_mod_cast hConvGe
    have hextra : 2 * ((112 * (1.01 * ((maxL1 : ℝ) / Q40R) + 2 / Q48R) + 12) / Q48R) ≤
        2.7 * ((maxConvErr48 : ℝ) / Q48R) := by
      rw [← mul_div_assoc (2 : ℝ), ← mul_div_assoc (2.7 : ℝ)]
      refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
      linarith only [hmaxL1R, hq2, hconv]
    have htot2 : 2 * ‖cn48Val rawC - sumTarget‖ + 2 * ‖BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1) -
        expI (-zR - betaR * dInt ^ 2) * sumTarget‖ ≤
        ((taylorRad48 + 6 * maxConvErr48 + sieveErr48 : Nat) : ℝ) / Q48R := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc]
      have hconv0 : 0 ≤ (maxConvErr48 : ℝ) / Q48R := by positivity
      dsimp only [ordErr] at hrawErr
      have htay2 : 2 * ‖BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1) -
          expI (-zR - betaR * dInt ^ 2) * sumTarget‖ ≤ (taylorRad48 : ℝ) / Q48R := by
        have h := mul_le_mul_of_nonneg_left htayBound (by norm_num : (0 : ℝ) ≤ 2)
        have h2d : 2 * ((taylorRad48 : ℝ) / (2 * Q48R)) = (taylorRad48 : ℝ) / Q48R := by ring
        linarith only [h, h2d]
      linarith only [hrawErr, hextra, htay2, hsieveBound, hconv0]
    have hdiv2 : ‖cn48Val rawC - sumTarget‖ + ‖BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1) -
        expI (-zR - betaR * dInt ^ 2) * sumTarget‖ ≤
        ((taylorRad48 + 6 * maxConvErr48 + sieveErr48 : Nat) : ℝ) / (2 * Q48R) := by
      have h2d : ((taylorRad48 + 6 * maxConvErr48 + sieveErr48 : Nat) : ℝ) / (2 * Q48R) =
          (((taylorRad48 + 6 * maxConvErr48 + sieveErr48 : Nat) : ℝ) / Q48R) / 2 := by ring
      linarith only [htot2, h2d]
    have hcast : ((taylorRad48 + 6 * maxConvErr48 + sieveErr48 : Nat) : ℝ) =
        (taylorRad48 : ℝ) + 6 * (maxConvErr48 : ℝ) + (sieveErr48 : ℝ) := by push_cast; ring
    rw [hcast] at hdiv2
    exact htri.trans (hdiv2.trans hrawErrGe)
  -- Step 4: Multiply by `expI ((log ν / 2) * tR)` and compare with `sVal`!
  set φF := ((logNu.divPow2 1).mul (F128.ofRat false (cert.t0Num + m * cert.hNum) (1 <<< cert.tShift))).sub
    ((((F128.ofRat false cert.hNum (1 <<< cert.tShift)).smul ((m : Int) - (cert.cIdx : Int))).mul
      (F128.ofRat false cert.duNum (1 <<< (cert.duShift + 1)))).add
      ((F128.ofRat false halfAlpha96 (1 <<< 96)).smul (((m : Int) - (cert.cIdx : Int)) * ((m : Int) - (cert.cIdx : Int)))))
  cases hCS : cosSin128 φF with
  | none => rw [hCS] at hok; cases hok
  | some cs =>
    rw [hCS] at hok; dsimp only at hok
    have hDiffLe := Nat.le_of_ble_eq_true hok
    have hsh1 : ∀ k : Nat, 1 <<< k = 2 ^ k := fun k => by rw [Nat.shiftLeft_eq, one_mul]
    have htFE : (F128.ofRat false (cert.t0Num + m * cert.hNum) (1 <<< cert.tShift)).Encloses tR := by
      rw [hsh1]; simpa [tR, gridPoint, sfrac_false_div] using
        F128.ofRat_encloses (Nat.pow_pos (by decide : 0 < 2)) false (a := cert.t0Num + m * cert.hNum)
    have hhFE : (F128.ofRat false cert.hNum (1 <<< cert.tShift)).Encloses (hR cert) := by
      rw [hsh1]; simpa [hR, sfrac_false_div] using
        F128.ofRat_encloses (Nat.pow_pos (by decide : 0 < 2)) false (a := cert.hNum)
    have hduHalfFE : (F128.ofRat false cert.duNum (1 <<< (cert.duShift + 1))).Encloses (duR cert / 2) := by
      rw [hsh1]
      have h1 := F128.ofRat_encloses (Nat.pow_pos (n := cert.duShift + 1) (by decide : 0 < 2)) false (a := cert.duNum)
      convert h1 using 1; unfold duR; rw [sfrac_false_div, pow_succ, Nat.cast_mul]; push_cast; ring
    have hbetaFE : (F128.ofRat false halfAlpha96 (1 <<< 96)).Encloses betaR := by
      rw [hsh1]; simpa [betaR, Q96R, sfrac_false_div] using
        F128.ofRat_encloses (Nat.pow_pos (n := 96) (by decide : 0 < 2)) false (a := halfAlpha96)
    have hδFE : ((F128.ofRat false cert.hNum (1 <<< cert.tShift)).smul ((m : Int) - (cert.cIdx : Int))).Encloses δR := by
      simpa [δR, dInt] using F128.smul_encloses ((m : Int) - (cert.cIdx : Int)) hhFE
    have hquadFE : ((F128.ofRat false halfAlpha96 (1 <<< 96)).smul
        (((m : Int) - (cert.cIdx : Int)) * ((m : Int) - (cert.cIdx : Int)))).Encloses (betaR * dInt ^ 2) := by
      have h1 := F128.smul_encloses (((m : Int) - (cert.cIdx : Int)) * ((m : Int) - (cert.cIdx : Int))) hbetaFE
      convert h1 using 1; dsimp only [dInt]; push_cast; ring
    have hφFE : φF.Encloses ((Real.log (cert.ν : ℝ) / 2) * tR - (zR + betaR * dInt ^ 2)) :=
      F128.sub_encloses (F128.mul_encloses (by simpa [pow_one] using F128.divPow2_encloses 1 hlogNu) htFE)
        (F128.add_encloses (F128.mul_encloses hδFE hduHalfFE) hquadFE)
    have hcsE := cosSin128_encloses hφFE hCS
    have hcsCE : C128.Encloses cs (expI ((Real.log (cert.ν : ℝ) / 2) * tR - (zR + betaR * dInt ^ 2))) :=
      ⟨by simpa [expI_re] using hcsE.1, by simpa [expI_im] using hcsE.2⟩
    have hrawCE : C128.Encloses (n48ToF128 rawC.re, n48ToF128 rawC.im) (cn48Val rawC) :=
      ⟨by simpa [cn48Val_re] using n48ToF128_encloses rawC.re,
       by simpa [cn48Val_im] using n48ToF128_encloses rawC.im⟩
    have hrotE := C128.mul_encloses hcsCE hrawCE
    set rotC := expI ((Real.log (cert.ν : ℝ) / 2) * tR - (zR + betaR * dInt ^ 2)) * cn48Val rawC
    have hsValDiff : ‖cn48Val sVal - rotC‖ ≤
        ((((n48ToF128 sVal.re).sub (C128.mul cs (n48ToF128 rawC.re, n48ToF128 rawC.im)).1).absBound +
          ((n48ToF128 sVal.im).sub (C128.mul cs (n48ToF128 rawC.re, n48ToF128 rawC.im)).2).absBound : Nat) : ℝ) / (Q : Nat) := by
      have hre := F128.abs_le_absBound (F128.sub_encloses (n48ToF128_encloses sVal.re) hrotE.1)
      have him := F128.abs_le_absBound (F128.sub_encloses (n48ToF128_encloses sVal.im) hrotE.2)
      have h1 := Complex.norm_le_abs_re_add_abs_im (cn48Val sVal - rotC)
      simp only [Complex.sub_re, Complex.sub_im, cn48Val_re, cn48Val_im] at h1
      rw [Nat.cast_add, add_div]; linarith only [hre, him, h1]
    have hRotHead : ‖rotC - centeredMainPoly cert.ν tR‖ ≤ (rawErr48 : ℝ) / Q48R := by
      rw [centeredMainPoly_eq_expI_mul_headSumC]
      have heq : rotC = expI ((Real.log (cert.ν : ℝ) / 2) * tR) *
          (expI (-zR - betaR * dInt ^ 2) * cn48Val rawC) := by
        dsimp only [rotC]; rw [← mul_assoc, ← expI_add]
        exact congrArg (· * cn48Val rawC) (congrArg expI (by ring))
      rw [heq, ← mul_sub, norm_mul, norm_expI, one_mul]
      exact hHeadDist
    have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
    have hQpow := Q_eq_Q48_mul_pow80
    have h2_80_ne : ((2 ^ 80 : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide : 0 < 2)).ne'
    have hFin : ((((n48ToF128 sVal.re).sub (C128.mul cs (n48ToF128 rawC.re, n48ToF128 rawC.im)).1).absBound +
        ((n48ToF128 sVal.im).sub (C128.mul cs (n48ToF128 rawC.re, n48ToF128 rawC.im)).2).absBound : Nat) : ℝ) / (Q : Nat) +
        (rawErr48 : ℝ) / Q48R ≤ (epsGrid48 : ℝ) / Q48R := by
      have h1 : (rawErr48 : ℝ) / Q48R = ((rawErr48 <<< 80 : Nat) : ℝ) / (Q : Nat) := by
        rw [Nat.shiftLeft_eq, Nat.cast_mul, hQpow, mul_div_mul_right _ _ h2_80_ne]
      have h2 : (epsGrid48 : ℝ) / Q48R = ((epsGrid48 <<< 80 : Nat) : ℝ) / (Q : Nat) := by
        rw [Nat.shiftLeft_eq, Nat.cast_mul, hQpow, mul_div_mul_right _ _ h2_80_ne]
      rw [h1, h2, ← add_div, ← Nat.cast_add]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hDiffLe) hQR.le
    exact (norm_sub_le_norm_sub_add_norm_sub (cn48Val sVal) rotC (centeredMainPoly cert.ν tR)).trans
      (by linarith only [hsValDiff, hRotHead, hFin])

private theorem checkGridStencilOSFFTAux_sound
    {cert : OSWindowCert} {logNu : F128} {core : BluesteinCore}
    {bigs : List Nat} {sums : List (Nat × Nat)}
    {kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 : Nat}
    (hOne : ∀ m sVal,
      checkOneGridSampleOSFFT cert logNu core bigs sums kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 m sVal = true →
      ‖cn48Val sVal - centeredMainPoly cert.ν (gridPoint cert m)‖ ≤ (epsGrid48 : ℝ) / Q48R) :
    ∀ (mCur : Nat) (sGrid : List CN48),
      checkGridStencilOSFFTAux cert logNu core bigs sums kBaBc2 halfDu96 h96 halfAlpha96 rawErr48 epsGrid48 mCur sGrid = true →
      ∀ (j : Nat) (hj : j < sGrid.length),
        ‖cn48Val (sGrid[j]'hj) - centeredMainPoly cert.ν (gridPoint cert (mCur + j))‖ ≤ (epsGrid48 : ℝ) / Q48R
  | _, [], _, j, hj => by simp at hj
  | mCur, s :: ss, hok, j, hj => by
    unfold checkGridStencilOSFFTAux at hok
    simp only [Bool.and_eq_true] at hok
    cases j with
    | zero => simpa using hOne mCur s hok.1
    | succ j' =>
      simpa [show mCur + (j' + 1) = mCur + 1 + j' by omega] using
        checkGridStencilOSFFTAux_sound hOne (mCur + 1) ss hok.2 j' (by simp at hj; omega)

/-- **Certified OS-FFT Grid Stencil Soundness Theorem**:
    Given a verified `core` (`buildBluesteinCore40`) and `pb` (`hPbSpec`, the exact same spec
    hypothesis used by `checkOSWindowWithCoreV53_zeros`), `checkGridStencilsOSFFT = true` certifies
    `hGridAcc` for EVERY stencil `(mStart, sGrid) ∈ stencils` against `centeredMainPoly cert.ν`! -/
theorem checkGridStencilsOSFFT_sound
    {cert : OSWindowCert} {core : BluesteinCore} {pb : PackBundle40}
    {logNu : F128} {epsGrid48 : Nat} {stencils : List (Nat × List CN48)}
    (hlogNu : logNu.Encloses (Real.log (cert.ν : ℝ)))
    (hCore : buildBluesteinCore40 (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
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
    (hok : checkGridStencilsOSFFT cert core pb logNu epsGrid48 stencils = true) :
    ∀ st ∈ stencils, ∀ (j : Nat) (hj : j < st.2.length),
      ‖cn48Val (st.2[j]'hj) -
        centeredMainPoly cert.ν (((cert.t0Num : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ)) +
          ((st.1 + j : Nat) : ℝ) * ((cert.hNum : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ)))‖ ≤
        (epsGrid48 : ℝ) / Q48R := by
  unfold checkGridStencilsOSFFT at hok; dsimp only at hok
  split at hok
  · cases hok
  rename_i hG1
  have hG1' := eq_true_of_not_neg hG1
  simp only [Bool.and_eq_true, beq_iff_eq] at hG1'
  have hA12 := hG1'.1; have hA11 := hA12.1; have hA10 := hA11.1
  have hduShb := hA10.2; have hA9 := hA10.1
  have hShb := hA9.2; have hA8 := hA9.1
  have hνLeb := hA8.2; have hA7 := hA8.1
  have hν4b := hA7.2; have hA6 := hA7.1
  have hcIdxb := hA6.2; have hA5 := hA6.1
  have hMLeb := hA5.2; have hA4 := hA5.1
  have hM1b := hA4.2; have hA3 := hA4.1
  have hKLeb := hA3.2; have hA2 := hA3.1
  have hK1b := hA2.2; have hA1 := hA2.1
  have hR8b := hA1.2; have hR1b := hA1.1
  clear hG1' hA12 hA11 hA10 hA9 hA8 hA7 hA6 hA5 hA4 hA3 hA2 hA1
  have hR1 : 1 ≤ cert.R := Nat.le_of_ble_eq_true hR1b
  have hR8 : cert.R ≤ 8 := Nat.le_of_ble_eq_true hR8b
  have hK1 : 1 ≤ cert.K := Nat.le_of_ble_eq_true hK1b
  have hKLe : cert.K ≤ 65536 := Nat.le_of_ble_eq_true hKLeb
  have hM1 : 1 ≤ cert.M := Nat.le_of_ble_eq_true hM1b
  have hMLe : cert.M ≤ 65536 := Nat.le_of_ble_eq_true hMLeb
  have hcIdx : cert.cIdx < cert.M := Nat.blt_eq.mp hcIdxb
  have hν4 : 4 ≤ cert.ν := Nat.le_of_ble_eq_true hν4b
  have hνLe : cert.ν ≤ 80000 := Nat.le_of_ble_eq_true hνLeb
  have hShift : cert.tShift ≤ 80 := Nat.le_of_ble_eq_true hShb
  have hduShift : cert.duShift ≤ 80 := Nat.le_of_ble_eq_true hduShb
  split at hok
  · cases hok
  rename_i hG2
  have hG2' := eq_true_of_not_neg hG2
  simp only [Bool.and_eq_true] at hG2'
  have hAlphaLeB := hG2'.2; have hB6 := hG2'.1
  have hmaxGapZB := hB6.2; have hB5 := hB6.1
  have hmaxZB := hB5.2; have hB4 := hB5.1
  have hgapB := hB4.2; have hB3 := hB4.1
  have hHalfDuUbB := hB3.2; have hB2 := hB3.1
  have hHalfDuLbB := hB2.2; have hB1 := hB2.1
  have htcLeB := hB1.2; have htcGeB := hB1.1
  clear hG2' hB6 hB5 hB4 hB3 hB2 hB1
  have htcGe : 100 ≤ Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift :=
    Nat.le_of_ble_eq_true htcGeB
  have htcIntLe : Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift ≤ 40000000000 :=
    Nat.le_of_ble_eq_true htcLeB
  have hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1 := by
    simpa [nat_shiftLeft_mul, one_mul] using Nat.le_of_ble_eq_true hHalfDuLbB
  have hHalfDuUb : Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1 ≤ 2 ^ 98 := by
    simpa [nat_shiftLeft_mul, one_mul] using Nat.le_of_ble_eq_true hHalfDuUbB
  have hAlphaLe : Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96 ≤ 2 ^ 100 := by
    simpa [nat_shiftLeft_mul, one_mul] using Nat.le_of_ble_eq_true hAlphaLeB
  have hgapDiv : Nat.shiftLeft cert.maxGap80 16 ≤
      Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2 +
      (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2) / 1024 := by
    have h := Nat.le_of_ble_eq_true hgapB
    rw [nat_add_eq, nat_shiftRight_div, nat_shiftRight_div, pow_one,
      show (2 : Nat) ^ 10 = 1024 by decide] at h
    exact h
  have htcLe : tCenter cert ≤ 40000000001 := by
    have hb := (nat_shiftRight_bounds (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift).2
    have h1 : ((Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift : Nat) : ℝ) ≤ 40000000000 := by
      exact_mod_cast htcIntLe
    rw [nat_add_eq, nat_mul_eq] at hb h1
    unfold tCenter gridPoint; linarith only [hb, h1]
  split at hok
  · cases hok
  rename_i hL1B
  have hmaxL1 : maxL1Aux40 (collectConvOrders40 cert.R cert.K core.pConv (!Nat.beq pb.slotInChunk 0) pb) 0 ≤ Nat.shiftLeft 1000 40 :=
    Nat.le_of_ble_eq_true (eq_true_of_not_neg hL1B)
  set h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
  set du96 := Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)
  set halfDu96 := Nat.shiftRight du96 1
  set alpha96 := Nat.shiftRight (Nat.mul du96 h96) 96
  set halfAlpha96 := Nat.shiftRight alpha96 1
  obtain ⟨_, _, _, _, _, _, _, _, _, hcoreBeta, _, cRe, cIm, hpConv, hwConv, hcBound, hcErr⟩ :=
    buildBluesteinCore_spec40 hCore
  obtain ⟨bins, hpbK, hBinsB, hBinsGap0, hBinsDisj, hBinsCov, hpbGood0⟩ :=
    hPbSpec hR8 hK1 hKLe hνLe hShift hduShift hM1 hcIdx (by omega) hν4 hAlphaLe hHalfDuLb hHalfDuUb hgapDiv htcLe
  have hpbGood : pb.Good (tCenter cert) (duR cert / 2) ((core.beta96 : ℝ) / Q96R) cert.R bins := by
    rw [hcoreBeta]; exact hpbGood0
  have hdu96R : (du96 : ℝ) / Q96R = duR cert := by
    dsimp only [du96]; unfold duR Q96R
    rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow]
    have hpow : ((2 ^ 96 : Nat) : ℝ) = (2 : ℝ) ^ cert.duShift * (2 : ℝ) ^ (96 - cert.duShift) := by
      rw [← pow_add, show cert.duShift + (96 - cert.duShift) = 96 by omega]; norm_cast
    rw [hpow, Nat.cast_ofNat, mul_div_mul_right _ _ (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  have hh96R : (h96 : ℝ) / Q96R = hR cert := by
    dsimp only [h96]; unfold hR Q96R
    rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow]
    have hpow : ((2 ^ 96 : Nat) : ℝ) = (2 : ℝ) ^ cert.tShift * (2 : ℝ) ^ (96 - cert.tShift) := by
      rw [← pow_add, show cert.tShift + (96 - cert.tShift) = 96 by omega]; norm_cast
    rw [hpow, Nat.cast_ofNat, mul_div_mul_right _ _ (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  have hduEven : du96 = 2 * halfDu96 := by
    dsimp only [du96, halfDu96]
    rw [nat_shiftLeft_mul, nat_shiftRight_div, pow_one, nat_sub_eq]
    have hpow : 2 ^ (96 - cert.duShift) = 2 ^ (96 - cert.duShift - 1) * 2 := by
      rw [← Nat.pow_succ]; congr 1; omega
    rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide), Nat.mul_comm]
  have hhdR : (halfDu96 : ℝ) / Q96R = duR cert / 2 := by
    rw [← hdu96R]
    conv_rhs => rw [hduEven]
    rw [Nat.cast_mul]; push_cast; ring
  have hduAlpha : |2 * ((core.beta96 : ℝ) / Q96R) - (2 * (duR cert / 2)) * hR cert| ≤ 2 / Q96R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul du96 h96) 96
    have hA : |(alpha96 : ℝ) / Q96R - duR cert * hR cert| ≤ 1 / Q96R := by
      have heq : (alpha96 : ℝ) / Q96R - duR cert * hR cert =
          ((alpha96 : ℝ) - ((Nat.mul du96 h96 : Nat) : ℝ) / Q96R) / Q96R := by
        rw [← hdu96R, ← hh96R, nat_mul_eq, Nat.cast_mul]; ring
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hsh Q96R_pos.le
    have hB : |2 * ((core.beta96 : ℝ) / Q96R) - (alpha96 : ℝ) / Q96R| ≤ 1 / Q96R := by
      have hb : 2 * core.beta96 ≤ alpha96 ∧ alpha96 ≤ 2 * core.beta96 + 1 := by
        rw [hcoreBeta, nat_shiftRight_div, pow_one]; omega
      have h1 : 2 * (core.beta96 : ℝ) ≤ (alpha96 : ℝ) := by exact_mod_cast hb.1
      have h2 : (alpha96 : ℝ) ≤ 2 * (core.beta96 : ℝ) + 1 := by exact_mod_cast hb.2
      rw [show 2 * ((core.beta96 : ℝ) / Q96R) - (alpha96 : ℝ) / Q96R = (2 * (core.beta96 : ℝ) - (alpha96 : ℝ)) / Q96R by ring,
        abs_div, abs_of_pos Q96R_pos]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩) Q96R_pos.le
    rw [show 2 * (duR cert / 2) = duR cert by ring]
    exact (abs_sub_le (2 * ((core.beta96 : ℝ) / Q96R)) ((alpha96 : ℝ) / Q96R) (duR cert * hR cert)).trans
      (by linarith only [hA, hB])
  have hBinSum : ∀ r < cert.R,
      ∑ k ∈ range cert.K, ‖binTarget (tCenter cert) (duR cert / 2)
        (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2))) (bins k) r‖ ≤ 580 := by
    intro r hr
    have h1 : ∀ k ∈ range cert.K,
        ‖binTarget (tCenter cert) (duR cert / 2)
          (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2))) (bins k) r‖ ≤
        ∑ n ∈ bins k, (1 / Real.sqrt n) * (1.002 : ℝ) ^ 7 := by
      intro k hk; have hkLt := Finset.mem_range.mp hk
      unfold binTarget; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hnB := hBinsB k hkLt n hn
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_dirTerm _ hnB.1]
      have hscaled : |(Real.log n - (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2)))) / (duR cert / 2)| ≤ 1.002 := by
        have hduHalfPosR : 0 < duR cert / 2 := by
          rw [← hhdR]; exact div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hHalfDuLb)) Q96R_pos
        rw [abs_div, abs_of_pos hduHalfPosR, div_le_iff₀ hduHalfPosR]
        have h1m : ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R ≤ 1.001 * (duR cert / 2) := by
          rw [← hhdR, ← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
          have h1n : ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) ≤ (halfDu96 : ℝ) + ((halfDu96 / 1024 : Nat) : ℝ) := by
            have hdEq : du96 / 2 = halfDu96 := by rw [hduEven]; omega
            rw [hdEq] at hgapDiv; exact_mod_cast hgapDiv
          have h2n : ((halfDu96 / 1024 : Nat) : ℝ) ≤ (halfDu96 : ℝ) / 1024 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1024)]; exact_mod_cast Nat.div_mul_le_self halfDu96 1024
          linarith only [h1n, h2n]
        have h2m : 64 * ((n - 1 : Nat) : ℝ) / Q96R ≤ 0.001 * (duR cert / 2) := by
          rw [← hhdR, ← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
          have hnR : ((n - 1 : Nat) : ℝ) ≤ 80000 := by exact_mod_cast (show n - 1 ≤ 80000 by omega)
          have hduR : (2 ^ 77 : ℝ) ≤ (halfDu96 : ℝ) := by exact_mod_cast hHalfDuLb
          have hnum : (64 : ℝ) * 80000 ≤ 0.001 * (2 ^ 77 : ℝ) := by norm_num
          linarith only [hnR, hduR, hnum]
        linarith only [hBinsGap0 k hkLt n hn, h1m, h2m]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) hscaled r).trans
        (pow_le_pow_right₀ (by norm_num) (by omega : r ≤ 7))) (by positivity)
    calc _ ≤ ∑ k ∈ range cert.K, ∑ n ∈ bins k, (1 / Real.sqrt n) * (1.002 : ℝ) ^ 7 := Finset.sum_le_sum h1
      _ = (∑ n ∈ Finset.Icc 1 cert.ν, (1 : ℝ) / Real.sqrt n) * (1.002 : ℝ) ^ 7 := by
          rw [sum_bins_eq_Icc_glue ⟨hBinsB, hBinsDisj, hBinsCov⟩, ← Finset.sum_mul]
      _ ≤ (2 * Real.sqrt cert.ν) * (1.002 : ℝ) ^ 7 := mul_le_mul_of_nonneg_right (sum_inv_sqrt_le cert.ν) (by positivity)
      _ ≤ (2 * 285) * (1.002 : ℝ) ^ 7 := by
          have hsq : Real.sqrt cert.ν ≤ 285 := by
            have hνR : (cert.ν : ℝ) ≤ (285 : ℝ) ^ 2 := by
              have h80 : (cert.ν : ℝ) ≤ 80000 := by exact_mod_cast hνLe
              linarith only [h80]
            exact (Real.sqrt_le_sqrt hνR).trans (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 285)])
          exact mul_le_mul_of_nonneg_right (by linarith only [hsq]) (by positivity)
      _ ≤ 580 := by norm_num
  set convProds := collectConvOrders40 cert.R cert.K core.pConv (!Nat.beq pb.slotInChunk 0) pb
  set maxL1 := maxL1Aux40 convProds 0
  set maxConvErr48 := maxConvErrAux40 convProds 84992
  set bigs := extractBigs40 convProds
  set sums := extractSums40 convProds
  have hlenP : convProds.length = cert.R := collectConvOrders_len_glue hR8
  have hConvGe : 84992 ≤ maxConvErr48 := (maxConvErrAux_ge_glue convProds 84992).1
  have hOne : ∀ m sVal,
      checkOneGridSampleOSFFT cert logNu core bigs sums
        (Nat.mul (Nat.mul (Nat.mul 2 cert.K) KRON40_BA) KRON40_BC) halfDu96 h96 halfAlpha96
        ((Nat.add (Nat.add (Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1))
          (zPow48Hi (Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)))
            (Nat.shiftLeft cert.maxGap80 16)) 144) 2) cert.R Q48)) (factNat cert.R)) 4)
          (Nat.mul 6 maxConvErr48))
          (Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
            (Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift) cert.ν)
              (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096) + 1) / 2)
        epsGrid48 m sVal = true →
      ‖cn48Val sVal - centeredMainPoly cert.ν (gridPoint cert m)‖ ≤ (epsGrid48 : ℝ) / Q48R := by
    intro m sVal hmOk
    refine checkOneGridSampleOSFFT_sound (cRe := cRe) (cIm := cIm) (bins := bins)
      hlogNu hR1 hR8 hK1 hKLe hM1 hMLe hcIdx hν4 hνLe hShift hduShift hHalfDuLb
      (by dsimp only [halfAlpha96]; rw [nat_shiftRight_div, pow_one]; omega)
      rfl rfl hhdR hh96R (Nat.le_of_ble_eq_true hmaxZB) (Nat.le_of_ble_eq_true hmaxGapZB)
      htcGe hmaxL1 hConvGe rfl rfl ?_ ⟨hBinsB, hBinsDisj, hBinsCov⟩
      (fun k hk n hn => by simpa [show 2 * (duR cert / 2) = duR cert by ring] using hBinsGap0 k hk n hn)
      (fun mm hmm => by
        have hw := kron_ones_extract40 hK1 hKLe hmm (fun j hj => (hcBound j hj).1) (fun j hj => (hcBound j hj).2)
        dsimp only at hw
        have hwConv' := hwConv
        simp only [nat_mul_eq] at hw hwConv'
        rw [← hpConv, ← hwConv', show mm + cert.K - 1 = mm + (cert.K - 1) by omega] at hw
        exact hw)
      (by rw [extractBigs_len_glue, hlenP]) (by rw [extractSums_len_glue, hlenP])
      (fun mm hmm r hr1 hr2 => by
        have hrR : r < cert.R := by rw [extractBigs_len_glue, hlenP] at hr1; exact hr1
        have hrP : r < convProds.length := hlenP ▸ hrR
        have hstGood := hpbGood.2.2.2.2.2 r hrR
        rw [hpbK] at hstGood
        have hoEq := collectConvOrders_get_glue (K := cert.K) (pConv := core.pConv)
          (hasPartial := !Nat.beq pb.slotInChunk 0) (pb := pb) hR8 r hrR
        have hl1r : (pb.getSt r).l1A ≤ Nat.shiftLeft 1000 40 := by
          have hge := (maxL1Aux_ge_glue convProds 0).2 convProds[r] (List.getElem_mem hrP)
          have hl1Eq : convProds[r].l1A = (pb.getSt r).l1A := by rw [hoEq]; rfl
          omega
        have hfin := finalizeOrder_spec40 hK1 hKLe hM1 hMLe hcIdx hduAlpha hpConv hcBound hcErr
          hstGood hl1r (hBinSum r hrR)
        have hmSpec := hfin.2.2.2 mm hmm
        have hceLe : (finalizeOrder40 cert.K core.pConv (!Nat.beq pb.slotInChunk 0) (pb.getSt r)).convErr48 ≤ maxConvErr48 := by
          rw [← hoEq]; exact (maxConvErrAux_ge_glue convProds 84992).2 convProds[r] (List.getElem_mem hrP)
        have hl1Le : (finalizeOrder40 cert.K core.pConv (!Nat.beq pb.slotInChunk 0) (pb.getSt r)).l1A ≤ maxL1 := by
          rw [← hoEq]; exact (maxL1Aux_ge_glue convProds 0).2 convProds[r] (List.getElem_mem hrP)
        rw [extractBigs_get_glue convProds r hrP, extractSums_get_glue convProds r hrP, hoEq]
        rw [hcoreBeta] at hmSpec
        simp only [show 2 * (duR cert / 2) = duR cert by ring] at hmSpec
        refine ⟨hmSpec.1.trans (add_le_add (div_le_div_of_nonneg_right (by exact_mod_cast hceLe) Q48R_pos.le) le_rfl),
          hmSpec.2.trans (add_le_add (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by exact_mod_cast hl1Le) Q40R_pos.le) (by norm_num)) le_rfl)⟩)
      hmOk
    · -- `(baseErr48 : ℝ) / (2 * Q48R) ≤ ((baseErr48 + 1) / 2 : Nat) / Q48R`
      have hdiv : ∀ b : Nat, (b : ℝ) / (2 * Q48R) ≤ (((b + 1) / 2 : Nat) : ℝ) / Q48R := fun b => by
        have hb : b ≤ 2 * ((b + 1) / 2) := by omega
        have hbR : (b : ℝ) ≤ 2 * (((b + 1) / 2 : Nat) : ℝ) := by exact_mod_cast hb
        rw [div_le_div_iff₀ (by positivity) Q48R_pos]
        exact mul_le_mul_of_nonneg_right hbR Q48R_pos.le |>.trans (le_of_eq (by ring))
      simpa only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        hdiv (Nat.add (Nat.add (Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1))
          (zPow48Hi (Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)))
            (Nat.shiftLeft cert.maxGap80 16)) 144) 2) cert.R Q48)) (factNat cert.R)) 4)
          (Nat.mul 6 maxConvErr48))
          (Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
            (Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift) cert.ν)
              (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096))
  intro st hst j hj
  have hstOk := List.all_eq_true.mp hok st hst
  have h := checkGridStencilOSFFTAux_sound hOne st.1 st.2 hstOk j hj
  have hgrid : gridPoint cert (st.1 + j) =
      ((cert.t0Num : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ)) +
        ((st.1 + j : Nat) : ℝ) * ((cert.hNum : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ)) := by
    unfold gridPoint; rw [Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
  rw [← hgrid]; exact h

/-- Lift any verified chunked sieve equality `sieveDirectFull ... = some pb` into the exact
    `hPbSpec` hypothesis required by `checkGridStencilsOSFFT_sound` and `closedTopWindow_of_v53_and_fallback`! -/
theorem pbSpec_of_sieveDirectFull {cert : OSWindowCert} {pb : PackBundle40}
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
    (hSieve : sieveDirectFull tcNum cert.tShift cert.R beta96 step2Neg du96 maxGap96 invHalfDu48
      cert.ν cert.K halfDu96 = some pb) :
    ∀ (_hR8 : cert.R ≤ 8) (_hK1 : 1 ≤ cert.K) (_hKLe : cert.K ≤ 65536) (_hνLe : cert.ν ≤ 80000)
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
        pb.Good (tCenter cert) (duR cert / 2) ((beta96 : ℝ) / Q96R) cert.R bins := by
  intro hR8 hK1 hKLe hνLe _hShift hduShift _ _ hν1 _ hAlphaLe hHalfDuLb hHalfDuUb hgapDiv htcLe
  have hAlphaLe' : alpha96 ≤ 2 ^ 100 := by rw [halpha96, hdu96, hh96]; exact hAlphaLe
  have hHalfDuLb' : 2 ^ 77 ≤ halfDu96 := by rw [hhalfDu96, hdu96]; exact hHalfDuLb
  have hHalfDuUb' : halfDu96 ≤ 2 ^ 98 := by rw [hhalfDu96, hdu96]; exact hHalfDuUb
  have hgapDiv' : maxGap96 ≤ du96 / 2 + (du96 / 2) / 1024 := by rw [hmaxGap96, hdu96]; exact hgapDiv
  have hduEven : du96 = 2 * (du96 / 2) := by
    rw [hdu96, nat_shiftLeft_mul, nat_sub_eq]
    have h2 : 2 ^ (96 - cert.duShift) = 2 * 2 ^ (95 - cert.duShift) := by
      rw [← pow_succ', show 95 - cert.duShift + 1 = 96 - cert.duShift by omega]
    rw [h2, ← mul_assoc, mul_comm cert.duNum 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hhalfEqDiv : halfDu96 = du96 / 2 := by rw [hhalfDu96, nat_shiftRight_div]; rfl
  have hdu96R : (du96 : ℝ) / Q96R = duR cert := by
    rw [hdu96]; unfold duR Q96R
    rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow]
    have hpow : ((2 ^ 96 : Nat) : ℝ) = (2 : ℝ) ^ cert.duShift * (2 : ℝ) ^ (96 - cert.duShift) := by
      rw [← pow_add, show cert.duShift + (96 - cert.duShift) = 96 by omega]; norm_cast
    rw [hpow, Nat.cast_ofNat, mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)),
      Nat.cast_pow, Nat.cast_ofNat]
  have hhdEq : duR cert / 2 = ((du96 / 2 : Nat) : ℝ) / Q96R := by
    rw [← hdu96R]; conv_lhs => rw [hduEven]
    rw [Nat.cast_mul]; push_cast; ring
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
      have hb : 2 * beta96 ≤ alpha96 ∧ alpha96 ≤ 2 * beta96 + 1 := by
        rw [hbeta96, nat_shiftRight_div, pow_one]; omega
      have hR1 : 2 * (beta96 : ℝ) ≤ (alpha96 : ℝ) := by exact_mod_cast hb.1
      have hR2 : (alpha96 : ℝ) ≤ 2 * (beta96 : ℝ) + 1 := by exact_mod_cast hb.2
      have hsp : -((alpha96 : ℝ) / Q96R) - -2 * ((beta96 : ℝ) / Q96R) =
          (2 * (beta96 : ℝ) - (alpha96 : ℝ)) / Q96R := by ring
      rw [hsp, abs_div, abs_of_pos Q96R_pos]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [hR2], by linarith only [hR1]⟩) Q96R_pos.le
    have htri := norm_sub_le_norm_sub_add_norm_sub (cn48Val (cosSinNeg48 alpha96))
      (expI (-((alpha96 : ℝ) / Q96R))) (expI (-2 * ((beta96 : ℝ) / Q96R)))
    have hq : (1 : ℝ) / Q96R ≤ 1 / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    have h320 : 1.42 * (224 / Q48R) + 1 / Q48R ≤ 320 / Q48R := by
      rw [← mul_div_assoc, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    linarith only [h1, h2, htri, hq, h320]
  have hFull := sieveDirectFull_spec hR8 hK1 hKLe hν1 hνLe hbeta99 htcEq htcLe hstepSpec
    hduEven hhalfEqDiv (by rw [hdu96R]; ring) hhdEq (by rwa [← hhalfEqDiv]) (by rwa [← hhalfEqDiv])
    hgapDiv' (by rw [hinvHalfDu48, hhalfEqDiv]) hSieve
  have hbetaEq : beta96 = Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1 := by
    rw [hbeta96, halpha96, hdu96, hh96]
  rw [hmaxGap96, hbetaEq] at hFull
  exact hFull

#print axioms checkGridStencilsOSFFT_sound
#print axioms pbSpec_of_sieveDirectFull

end Psi094.Q40
