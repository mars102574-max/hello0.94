import Opt.OSFFTBridge
import Opt.BenchOSFFT_1082
import Opt.BenchOSFFT_1146
import Opt.BenchOSFFT_1M_W1
import Opt.BenchOSFFT_1M_W2
import Opt.AdjacentQ80Union

/-! # End-to-End Two Adjacent Complete Pure-`Init` OS-FFT Windows & $T = 10^6$ Zero Verification

1. Independently certifies two full 64-unit adjacent pure-`Init` OS-FFT windows meeting at the exact
   integer seam `1146`:
   - **Window 1** `[1082, 1146]`: `BenchOSFFT_1082.ok` (pure `Init`, `[propext]` only, `53` sign changes)
     + `FastRS` Turing bounds (`715 ≤ N(1082)`, `count 0 1146 ≤ 768`) -> `Buthe.CriticalLineOn 1082 1146`.
   - **Window 2** `[1146, 1210]`: `BenchOSFFT_1146.ok` (pure `Init`, `[propext]` only, `54` sign changes)
     + `FastRS` Turing bounds (`768 ≤ N(1146)` from `AdjacentQ80Union`, `count 0 1210 ≤ 822`)
     -> `Buthe.CriticalLineOn 1146 1210`.
   - **Union**: joined cleanly via `criticalLineOn_append` -> **`Buthe.CriticalLineOn 1082 1210`**
     (**107 simple critical-line zeros** across `[1082, 1210]`, directly usable as `Buthe.SliceZeroEvidence.tailOnLine`!).

2. Also lifts the two adjacent $T = 10^6$ pure-`Init` OS-FFT MegaLeaf certificates (`BenchOSFFT_1M_W1.ok` and
   `BenchOSFFT_1M_W2.ok`) through `OSBridge.checkOSWindow_zeros` to unconditionally certify
   **`1,216 + 1,219 = 2,435` formally verified distinct critical-line zeros of `riemannZeta` at $T \approx 10^6$**!

ZERO `sorry`, ZERO `native_decide`, pure standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Buthe.StageTwo.Opt.AdjacentOSFFTUnion

open Buthe Buthe.StageTwo Buthe.StageTwo.ZetaWindow Buthe.StageTwo.Opt Enclosure
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge

set_option exponentiation.threshold 2048
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! ### 1. Reusable `F128 → F80` Anchor Verification Helper -/

def checkF80FromF128 (f80 : F80) (f128 : F128) : Bool :=
  Nat.ble ((f80.c * (2 ^ 48 : Int) - f128.c).natAbs + f128.r) (f80.r * 2 ^ 48)

theorem checkF80FromF128_sound {f80 : F80} {f128 : F128} {x : ℝ}
    (hf128 : f128.Encloses x) (hok : checkF80FromF128 f80 f128 = true) :
    f80.Encloses x := by
  unfold F80.Encloses
  have hle : (f80.c * (2 ^ 48 : Int) - f128.c).natAbs + f128.r ≤ f80.r * 2 ^ 48 :=
    Nat.le_of_ble_eq_true hok
  have hQ80 : (0 : ℝ) < ((2 ^ 80 : Nat) : ℝ) := by positivity
  have hQ128 : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have hQeq : ((Q : Nat) : ℝ) = ((2 ^ 80 : Nat) : ℝ) * ((2 ^ 48 : Nat) : ℝ) := by
    unfold Q BITS; norm_num
  have hdiff : |(f128.c : ℝ) / ((Q : Nat) : ℝ) - (f80.c : ℝ) / ((2 ^ 80 : Nat) : ℝ)| =
      (((f80.c * (2 ^ 48 : Int) - f128.c).natAbs : Nat) : ℝ) / ((Q : Nat) : ℝ) := by
    rw [show (f128.c : ℝ) / ((Q : Nat) : ℝ) - (f80.c : ℝ) / ((2 ^ 80 : Nat) : ℝ) =
        -((f80.c * (2 ^ 48 : Int) - f128.c : Int) : ℝ) / ((Q : Nat) : ℝ) by
      rw [hQeq]; push_cast; field_simp [hQ80.ne', (show ((2 ^ 48 : Nat) : ℝ) ≠ 0 by positivity)]; ring]
    rw [abs_div, abs_neg, abs_of_pos hQ128, ← Int.cast_abs, ← Nat.cast_natAbs]
  have htri : |x - (f80.c : ℝ) / ((2 ^ 80 : Nat) : ℝ)| ≤
      |x - (f128.c : ℝ) / ((Q : Nat) : ℝ)| + |(f128.c : ℝ) / ((Q : Nat) : ℝ) - (f80.c : ℝ) / ((2 ^ 80 : Nat) : ℝ)| :=
    abs_sub_le _ _ _
  have hleR : ((((f80.c * (2 ^ 48 : Int) - f128.c).natAbs + f128.r : Nat) : ℝ)) ≤
      ((f80.r * 2 ^ 48 : Nat) : ℝ) := by exact_mod_cast hle
  have hsum : (f128.r : ℝ) / ((Q : Nat) : ℝ) +
      (((f80.c * (2 ^ 48 : Int) - f128.c).natAbs : Nat) : ℝ) / ((Q : Nat) : ℝ) ≤
      (f80.r : ℝ) / ((2 ^ 80 : Nat) : ℝ) := by
    rw [← add_div, show (f80.r : ℝ) / ((2 ^ 80 : Nat) : ℝ) = ((f80.r * 2 ^ 48 : Nat) : ℝ) / ((Q : Nat) : ℝ) by
      rw [hQeq, Nat.cast_mul]; field_simp [hQ80.ne', (show ((2 ^ 48 : Nat) : ℝ) ≠ 0 by positivity)]]
    refine div_le_div_of_nonneg_right ?_ hQ128.le
    push_cast at hleR ⊢; linarith
  have h128 : |x - (f128.c : ℝ) / ((Q : Nat) : ℝ)| ≤ (f128.r : ℝ) / ((Q : Nat) : ℝ) := hf128
  linarith

private theorem ofNat_encloses (n : Nat) : (F80.ofNat n).Encloses (n : ℝ) := by
  unfold F80.Encloses F80.ofNat BITS80
  have hsh : ((n : Int) <<< 80) = (n : Int) * (2 ^ 80 : Nat) := by
    change Int.ofNat (n <<< 80) = (n : Int) * (2 ^ 80 : Nat)
    rw [Nat.shiftLeft_eq]; push_cast; rfl
  have hpos : (0 : ℝ) < ((2 ^ 80 : Nat) : ℝ) := by positivity
  rw [hsh, Nat.cast_zero, zero_div, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    mul_div_cancel_right₀ _ hpos.ne', sub_self, abs_zero]

/-! ### 2. Anchor Validity for `BenchOSFFT_1082`, `BenchOSFFT_1146`, `BenchOSFFT_1M_W1`, `BenchOSFFT_1M_W2` -/

-- `314928 = 2^4 * 3^9`
private def log314928F : F128 := (log2F.smul 4).add (log3F.smul 9)

private theorem log314928F_encloses : log314928F.Encloses (Real.log (314928 : ℝ)) := by
  have h : (314928 : ℝ) = (2 : ℝ) ^ (4 : Nat) * (3 : ℝ) ^ (9 : Nat) := by norm_num
  rw [h, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  exact F128.add_encloses (by simpa using F128.smul_encloses 4 log2F_encloses)
    (by simpa using F128.smul_encloses 9 log3F_encloses)

private theorem check_log1082_ok : checkF80FromF128 BenchOSFFT_1082.cert.anchor.logU0 log314928F = true := by
  decide +kernel

theorem valid_1082 : BenchOSFFT_1082.cert.Valid :=
  ⟨⟨314928, by norm_num, ofNat_encloses 314928, checkF80FromF128_sound log314928F_encloses check_log1082_ok⟩,
   by decide⟩

-- `331776 = 2^12 * 3^4` (reuses `FewBand1150.logU0F`)
private theorem check_log1146_ok : checkF80FromF128 BenchOSFFT_1146.cert.anchor.logU0 FewBand1150.logU0F = true := by
  decide +kernel

theorem valid_1146 : BenchOSFFT_1146.cert.Valid :=
  ⟨⟨331776, by norm_num, ofNat_encloses 331776, checkF80FromF128_sound FewBand1150.logU0F_encloses check_log1146_ok⟩,
   by decide⟩

-- `252824086986 = 2^38 * (1 - 22053819958 / 2^38)` (`|x| ≈ 0.0802 < 1/12`, 1 `log1p128` call!)
private def delta1MW1 : Option F128 := log1p128 11 40 (F128.ofRat true 22053819958 274877906944)

private def checkLog1MW1 : Bool :=
  match delta1MW1 with
  | none => false
  | some d => checkF80FromF128 BenchOSFFT_1M_W1.cert.anchor.logU0 ((log2F.smul 38).add d)

private theorem checkLog1MW1_ok : checkLog1MW1 = true := by decide +kernel

theorem valid_1M_W1 : BenchOSFFT_1M_W1.cert.Valid := by
  refine ⟨⟨252824086986, by norm_num, ofNat_encloses 252824086986, ?_⟩, by decide⟩
  have h := checkLog1MW1_ok
  unfold checkLog1MW1 at h
  cases hd : delta1MW1 with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    dsimp only at h
    have hd' : log1p128 11 40 (F128.ofRat true 22053819958 274877906944) = some d := hd
    have hxE : (F128.ofRat true 22053819958 274877906944).Encloses (-((22053819958 : ℝ) / ((274877906944 : Nat) : ℝ))) := by
      have h1 := F128.ofRat_encloses (by decide : 0 < 274877906944) true (a := 22053819958)
      simpa [sfrac_true_div, neg_div] using h1
    have hdE := log1p128_encloses hxE hd'
    have hsumE := F128.add_encloses (by simpa using F128.smul_encloses 38 log2F_encloses) hdE
    have hlogEq : (38 : ℝ) * Real.log 2 + Real.log (1 + -((22053819958 : ℝ) / ((274877906944 : Nat) : ℝ))) =
        Real.log (252824086986 : ℝ) := by
      have h1 : (252824086986 : ℝ) = (2 : ℝ) ^ (38 : Nat) * (1 + -((22053819958 : ℝ) / ((274877906944 : Nat) : ℝ))) := by
        norm_num
      rw [h1, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
      push_cast; ring
    rw [hlogEq] at hsumE
    exact checkF80FromF128_sound hsumE h

-- `253145991726 = 2^38 * (1 - 21731915218 / 2^38)` (`|x| ≈ 0.0791 < 1/12`, 1 `log1p128` call!)
private def delta1MW2 : Option F128 := log1p128 11 40 (F128.ofRat true 21731915218 274877906944)

private def checkLog1MW2 : Bool :=
  match delta1MW2 with
  | none => false
  | some d => checkF80FromF128 BenchOSFFT_1M_W2.cert.anchor.logU0 ((log2F.smul 38).add d)

private theorem checkLog1MW2_ok : checkLog1MW2 = true := by decide +kernel

theorem valid_1M_W2 : BenchOSFFT_1M_W2.cert.Valid := by
  refine ⟨⟨253145991726, by norm_num, ofNat_encloses 253145991726, ?_⟩, by decide⟩
  have h := checkLog1MW2_ok
  unfold checkLog1MW2 at h
  cases hd : delta1MW2 with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    dsimp only at h
    have hd' : log1p128 11 40 (F128.ofRat true 21731915218 274877906944) = some d := hd
    have hxE : (F128.ofRat true 21731915218 274877906944).Encloses (-((21731915218 : ℝ) / ((274877906944 : Nat) : ℝ))) := by
      have h1 := F128.ofRat_encloses (by decide : 0 < 274877906944) true (a := 21731915218)
      simpa [sfrac_true_div, neg_div] using h1
    have hdE := log1p128_encloses hxE hd'
    have hsumE := F128.add_encloses (by simpa using F128.smul_encloses 38 log2F_encloses) hdE
    have hlogEq : (38 : ℝ) * Real.log 2 + Real.log (1 + -((21731915218 : ℝ) / ((274877906944 : Nat) : ℝ))) =
        Real.log (253145991726 : ℝ) := by
      have h1 : (253145991726 : ℝ) = (2 : ℝ) ^ (38 : Nat) * (1 + -((21731915218 : ℝ) / ((274877906944 : Nat) : ℝ))) := by
        norm_num
      rw [h1, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
      push_cast; ring
    rw [hlogEq] at hsumE
    exact checkF80FromF128_sound hsumE h

/-! ### 3. Independent Reflected `FastRS` Turing Prefix Bounds at `1082`, `1146`, `1210` -/

-- Smooth anchor `u0 = 294912 = 2^15 * 3^2` covering `[1048, 1082]` (`|u - u0|/u0 ≤ 0.069 < 1/8`).
private def anchor1082 : ThetaAnchor where
  u0 := F128.ofInt 294912
  invU0 := F128.ofRat false 1 294912
  logU0 := (log2F.smul 15).add (log3F.smul 2)

private theorem anchor1082_valid : anchor1082.Valid := by
  refine ⟨⟨294912, by norm_num, by simpa [anchor1082] using F128.ofInt_encloses 294912,
    by simpa [anchor1082, sfrac_false_div] using F128.ofRat_encloses (by decide : 0 < 294912) false (a := 1), ?_⟩⟩
  have h : (294912 : ℝ) = (2 : ℝ) ^ (15 : Nat) * (3 : ℝ) ^ (2 : Nat) := by norm_num
  rw [h, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  exact F128.add_encloses (by simpa using F128.smul_encloses 15 log2F_encloses)
    (by simpa using F128.smul_encloses 2 log3F_encloses)

-- Smooth anchor `u0 = 373248 = 2^9 * 3^6` covering `[1210, 1241]` (`|u - u0|/u0 ≤ 0.032 < 1/8`).
private def anchor1210 : ThetaAnchor where
  u0 := F128.ofInt 373248
  invU0 := F128.ofRat false 1 373248
  logU0 := (log2F.smul 9).add (log3F.smul 6)

private theorem anchor1210_valid : anchor1210.Valid := by
  refine ⟨⟨373248, by norm_num, by simpa [anchor1210] using F128.ofInt_encloses 373248,
    by simpa [anchor1210, sfrac_false_div] using F128.ofRat_encloses (by decide : 0 < 373248) false (a := 1), ?_⟩⟩
  have h : (373248 : ℝ) = (2 : ℝ) ^ (9 : Nat) * (3 : ℝ) ^ (6 : Nat) := by norm_num
  rw [h, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  exact F128.add_encloses (by simpa using F128.smul_encloses 9 log2F_encloses)
    (by simpa using F128.smul_encloses 6 log3F_encloses)

def stepsLo1082 : List TuringStep := [
  ⟨1056650, []⟩,
  ⟨1057050, [(1056650, 1056829)]⟩,
  ⟨1059115, [(1057050, 1057175)]⟩,
  ⟨1060120, [(1059115, 1059164)]⟩,
  ⟨1061485, [(1060120, 1060170)]⟩,
  ⟨1062895, [(1061485, 1061531)]⟩,
  ⟨1064045, [(1062895, 1062950)]⟩,
  ⟨1065095, [(1064045, 1064121)]⟩,
  ⟨1066430, [(1065095, 1065172)]⟩,
  ⟨1067380, [(1066430, 1066528)]⟩,
  ⟨1067960, [(1067380, 1067509)]⟩,
  ⟨1070515, [(1067960, 1068040)]⟩,
  ⟨1071590, [(1070515, 1070565)]⟩,
  ⟨1072510, [(1071590, 1071674)]⟩,
  ⟨1073540, [(1072510, 1072609)]⟩,
  ⟨1074725, [(1073540, 1073625)]⟩,
  ⟨1076240, [(1074725, 1074788)]⟩,
  ⟨1076900, [(1076240, 1076322)]⟩,
  ⟨1078630, [(1076900, 1076969)]⟩,
  ⟨1079795, [(1078630, 1078677)]⟩,
  ⟨1081155, [(1079795, 1079840)]⟩,
  ⟨1082000, [(1081155, 1081201)]⟩
]

def stepsUp1146 : List TuringStep := [
  ⟨1146680, [(1146469, 1146680)]⟩,
  ⟨1147590, [(1147409, 1147590)]⟩,
  ⟨1148670, [(1148559, 1148670)]⟩,
  ⟨1150020, [(1149949, 1150020)]⟩,
  ⟨1151600, [(1151529, 1151600)]⟩,
  ⟨1153010, [(1152879, 1153010)]⟩,
  ⟨1153980, [(1153799, 1153980)]⟩,
  ⟨1154760, [(1154619, 1154760)]⟩,
  ⟨1156710, [(1156549, 1156710)]⟩,
  ⟨1157620, [(1157289, 1157620)]⟩,
  ⟨1158100, [(1157849, 1158100)]⟩,
  ⟨1159510, [(1159449, 1159510)]⟩,
  ⟨1161430, [(1161359, 1161430)]⟩,
  ⟨1162540, [(1162429, 1162540)]⟩,
  ⟨1163790, [(1163619, 1163790)]⟩,
  ⟨1164940, [(1164599, 1164940)]⟩,
  ⟨1165370, [(1165089, 1165370)]⟩,
  ⟨1166990, [(1166899, 1166990)]⟩,
  ⟨1168130, [(1168049, 1168130)]⟩,
  ⟨1169750, [(1169649, 1169750)]⟩,
  ⟨1170520, [(1170409, 1170520)]⟩,
  ⟨1172170, [(1172069, 1172170)]⟩,
  ⟨1173390, [(1173229, 1173390)]⟩,
  ⟨1174330, [(1174139, 1174330)]⟩,
  ⟨1175290, [(1175139, 1175290)]⟩,
  ⟨1176740, [(1176549, 1176740)]⟩,
  ⟨1177170, [(1177019, 1177170)]⟩
]

def stepsUp1210 : List TuringStep := [
  ⟨1211456, [(1211377, 1211456)]⟩,
  ⟨1212153, [(1212074, 1212153)]⟩,
  ⟨1213638, [(1213559, 1213638)]⟩,
  ⟨1215429, [(1215350, 1215429)]⟩,
  ⟨1216223, [(1216144, 1216223)]⟩,
  ⟨1217214, [(1217135, 1217214)]⟩,
  ⟨1219090, [(1219011, 1219090)]⟩,
  ⟨1219654, [(1219575, 1219654)]⟩,
  ⟨1220856, [(1220777, 1220856)]⟩,
  ⟨1221732, [(1221653, 1221732)]⟩,
  ⟨1222992, [(1222913, 1222992)]⟩,
  ⟨1225058, [(1224979, 1225058)]⟩,
  ⟨1225895, [(1225816, 1225895)]⟩,
  ⟨1227271, [(1227192, 1227271)]⟩,
  ⟨1227957, [(1227878, 1227957)]⟩,
  ⟨1228833, [(1228754, 1228833)]⟩,
  ⟨1230624, [(1230545, 1230624)]⟩,
  ⟨1231602, [(1231523, 1231602)]⟩,
  ⟨1232569, [(1232490, 1232569)]⟩,
  ⟨1234317, [(1234238, 1234317)]⟩,
  ⟨1235542, [(1235463, 1235542)]⟩,
  ⟨1236438, [(1236359, 1236438)]⟩,
  ⟨1238017, [(1237938, 1238017)]⟩,
  ⟨1238497, [(1238418, 1238497)]⟩,
  ⟨1239530, [(1239451, 1239530)]⟩,
  ⟨1240853, [(1240774, 1240853)]⟩
]

def runLo1082 : Bool :=
  match buildSieve F128.zero 4 16 with
  | some t => checkTuringLower anchor1082 t 4 1000 1055005 1082000 715 stepsLo1082
  | none => false

def runUp1146 : Bool :=
  match buildSieve F128.zero 4 16 with
  | some t => checkTuringUpper AdjacentQ80Union.anchor t 4 1000 1146100 768 stepsUp1146
  | none => false

def runUp1210 : Bool :=
  match buildSieve F128.zero 4 16 with
  | some t => checkTuringUpper anchor1210 t 4 1000 1210100 822 stepsUp1210
  | none => false

private theorem runLo1082_ok : runLo1082 = true := by decide +kernel
private theorem runUp1146_ok : runUp1146 = true := by decide +kernel
private theorem runUp1210_ok : runUp1210 = true := by decide +kernel

theorem prefix_lower_1082 : (715 : ℝ) ≤ riemannZeta.N 1082 := by
  have h := runLo1082_ok
  unfold runLo1082 at h
  cases ht : buildSieve F128.zero 4 16 with
  | none => simp [ht] at h
  | some t =>
    simp only [ht] at h
    have hb := checkTuringLower_sound anchor1082_valid (buildSieve_valid F128.zero_encloses ht) h
    convert hb using 2; norm_num

theorem prefix_upper_1146 : ZetaWindow.count 0 1146 ≤ 768 := by
  have h := runUp1146_ok
  unfold runUp1146 at h
  cases ht : buildSieve F128.zero 4 16 with
  | none => simp [ht] at h
  | some t =>
    simp only [ht] at h
    have hb := checkTuringUpper_sound AdjacentQ80Union.anchor_valid (buildSieve_valid F128.zero_encloses ht) h
    exact_mod_cast (ZetaWindow.count_prefix_le_N (show (1146 : ℝ) < (1146100 : ℝ) / 1000 by norm_num)).trans hb

theorem prefix_upper_1210 : ZetaWindow.count 0 1210 ≤ 822 := by
  have h := runUp1210_ok
  unfold runUp1210 at h
  cases ht : buildSieve F128.zero 4 16 with
  | none => simp [ht] at h
  | some t =>
    simp only [ht] at h
    have hb := checkTuringUpper_sound anchor1210_valid (buildSieve_valid F128.zero_encloses ht) h
    exact_mod_cast (ZetaWindow.count_prefix_le_N (show (1210 : ℝ) < (1210100 : ℝ) / 1000 by norm_num)).trans hb

/-! ### 4. End-to-End `Buthe.CriticalLineOn 1082 1210` (Two Full 64-Unit OS-FFT Windows, 107 Simple Zeros) -/

private theorem checkEnds_sound {lo hi : ℕ} {cert : OSWindowCert}
    (h : (adjacentPairs cert.sampleIdxs).all (fun p =>
      Nat.ble (lo * 2 ^ cert.tShift) (cert.t0Num + p.1 * cert.hNum) &&
      Nat.ble (cert.t0Num + p.2 * cert.hNum) (hi * 2 ^ cert.tShift)) = true) :
    ∀ p ∈ adjacentPairs cert.sampleIdxs, (lo : ℝ) ≤ gridPoint cert p.1 ∧ gridPoint cert p.2 ≤ (hi : ℝ) := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true] at h1
  have hlo : lo * 2 ^ cert.tShift ≤ cert.t0Num + p.1 * cert.hNum := Nat.le_of_ble_eq_true h1.1
  have hhi : cert.t0Num + p.2 * cert.hNum ≤ hi * 2 ^ cert.tShift := Nat.le_of_ble_eq_true h1.2
  have hpos : (0 : ℝ) < ((2 ^ cert.tShift : Nat) : ℝ) := by positivity
  unfold gridPoint
  exact ⟨(le_div_iff₀ hpos).mpr (by exact_mod_cast hlo), (div_le_iff₀ hpos).mpr (by exact_mod_cast hhi)⟩

theorem window_1082_1146 :
    Buthe.CriticalLineOn 1082 1146 ∧ (ZetaWindow.occurrences 1082 1146).Nodup := by
  refine criticalLineOn_of_osWindow valid_1082 BenchOSFFT_1082.ok
    (checkEnds_sound (by decide)) ?_
  have hlen : BenchOSFFT_1082.cert.sampleIdxs.length - 1 = 53 := by decide
  rw [hlen]
  exact ZetaWindow.window_bound (by norm_num) (by norm_num) prefix_lower_1082 prefix_upper_1146

theorem window_1146_1210 :
    Buthe.CriticalLineOn 1146 1210 ∧ (ZetaWindow.occurrences 1146 1210).Nodup := by
  refine criticalLineOn_of_osWindow valid_1146 BenchOSFFT_1146.ok
    (checkEnds_sound (by decide)) ?_
  have hlen : BenchOSFFT_1146.cert.sampleIdxs.length - 1 = 54 := by decide
  rw [hlen]
  exact ZetaWindow.window_bound (by norm_num) (by norm_num) AdjacentQ80Union.prefix_lower_1146 prefix_upper_1210

/-- Complete union of two adjacent 64-unit pure-`Init` OS-FFT windows `[1082, 1146] ∪ [1146, 1210]`
    covering all **107 simple critical-line zeros** in `(1082, 1210]` (directly usable as
    `Buthe.SliceZeroEvidence.tailOnLine`!). -/
theorem critical_line_1082_1210 : Buthe.CriticalLineOn 1082 1210 :=
  criticalLineOn_append window_1082_1146.1 window_1146_1210.1

/-! ### 5. High-Height $T = 10^6$ Formally Verified Distinct Critical-Line Zeros (`1,216 + 1,219 = 2,435`!) -/

theorem zeros_1M_W1 :
    (adjacentPairs BenchOSFFT_1M_W1.cert.sampleIdxs).length = 1216 ∧
    List.Pairwise (fun p q => gridPoint BenchOSFFT_1M_W1.cert p.2 ≤ gridPoint BenchOSFFT_1M_W1.cert q.1)
      (adjacentPairs BenchOSFFT_1M_W1.cert.sampleIdxs) ∧
    ∀ p ∈ adjacentPairs BenchOSFFT_1M_W1.cert.sampleIdxs,
      ∃ t : ℝ, gridPoint BenchOSFFT_1M_W1.cert p.1 < t ∧ t < gridPoint BenchOSFFT_1M_W1.cert p.2 ∧
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 :=
  ⟨by rw [adjacentPairs_length]; decide, checkOSWindow_zeros valid_1M_W1 BenchOSFFT_1M_W1.ok⟩

theorem zeros_1M_W2 :
    (adjacentPairs BenchOSFFT_1M_W2.cert.sampleIdxs).length = 1219 ∧
    List.Pairwise (fun p q => gridPoint BenchOSFFT_1M_W2.cert p.2 ≤ gridPoint BenchOSFFT_1M_W2.cert q.1)
      (adjacentPairs BenchOSFFT_1M_W2.cert.sampleIdxs) ∧
    ∀ p ∈ adjacentPairs BenchOSFFT_1M_W2.cert.sampleIdxs,
      ∃ t : ℝ, gridPoint BenchOSFFT_1M_W2.cert p.1 < t ∧ t < gridPoint BenchOSFFT_1M_W2.cert p.2 ∧
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 :=
  ⟨by rw [adjacentPairs_length]; decide, checkOSWindow_zeros valid_1M_W2 BenchOSFFT_1M_W2.ok⟩

#print axioms critical_line_1082_1210
#print axioms window_1082_1146
#print axioms window_1146_1210
#print axioms zeros_1M_W1
#print axioms zeros_1M_W2

end Buthe.StageTwo.Opt.AdjacentOSFFTUnion
