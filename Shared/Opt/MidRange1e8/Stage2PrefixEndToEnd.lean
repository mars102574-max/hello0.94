import Opt.Stage2ClosedWindowDemo
import Opt.Stage2TopWindowGlue
import Opt.MidRange1e8.Stage2PrefixW0
import Opt.MidRange1e8.Stage2PrefixW1
import Opt.MidRange1e8.Stage2PrefixW2
import Opt.MidRange1e8.Stage2PrefixW3
import Opt.MidRange1e8.Stage2PrefixW4
import Opt.MidRange1e8.Stage2PrefixW5
import Opt.MidRange1e8.Stage2PrefixW6
import Opt.MidRange1e8.Stage2PrefixW7
import Opt.MidRange1e8.Stage2PrefixEM0
import Opt.MidRange1e8.Stage2PrefixEM1
import Opt.MidRange1e8.Stage2PrefixTail

/-!
# Continuous Stage-2 Prefix Extension `ValidWideZeroList 0 2000` (`1,517` Real Zeros)

Closes 8 consecutive Stage-2 windows `W0..W7` across `(1210, 2000]` (`695` real LMFDB zeros)
with standalone Turing zero-count bounds, `MidErrBand.Good`, `gvMidErrConstWeighted`,
multi-window `closedTopWindow_append`, and exact seam gluing onto `glued_0_1210_validWideZeroList`!
-/

namespace Buthe.Opt.MidRange1e8.Stage2PrefixEndToEnd
open Complex Real Buthe Buthe.StageTwo Buthe.StageTwo.ZetaWindow Buthe.StageTwo.Opt Native Enclosure
open Buthe.StageTwo.Opt.AdjacentOSFFTUnion Buthe.Opt.OneShotZeroBracket
open Buthe.Opt.Stage2ClosedWindowDemo Buthe.Opt.Stage2TopWindowGlue Buthe.Opt.OSFFTWithOAIRH
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedWeighted
open Buthe.Opt.Stage3BandlimitedKernel Buthe.Opt.Stage3BandlimitedEndToEnd
set_option maxRecDepth 262144
set_option maxHeartbeats 0

abbrev den : Nat := 1024

def W0_rows : List (Nat × Nat) := Stage2PrefixW0.rsBrackets
private theorem W0_hasZero : ∀ p ∈ W0_rows, ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)), riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := Stage2PrefixW0.rs_hasZero
def W0_band : MidErrBand := { base := 1239040, width := 96, count := 75, rows := W0_rows }
private theorem W0_geom_ok : checkOneShotGeomAux (1210 * den) (1300 * den) W0_band.rows = true := by decide +kernel
private theorem W0_band_ok : checkMidErrBandRows den W0_band.base W0_band.width W0_band.count W0_band.rows = true := by decide +kernel
private theorem W0_q30_ok : checkGVMidErrWeightedRatQ30 31500000000 44 den 549093174 [W0_band.virtualBox] = true := by decide +kernel

def W1_rows : List (Nat × Nat) := mergeBracketLists Stage2PrefixW1.rsBrackets Stage2PrefixEM0.emBrackets
private theorem W1_hasZero : ∀ p ∈ W1_rows, ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)), riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  intro p hp; rcases (mergeBracketLists_mem _ _ p).mp hp with h1 | h2
  · exact Stage2PrefixW1.rs_hasZero p h1
  · exact Stage2PrefixEM0.em_hasZero p h2
def W1_band : MidErrBand := { base := 1331200, width := 96, count := 86, rows := W1_rows }
private theorem W1_geom_ok : checkOneShotGeomAux (1300 * den) (1400 * den) W1_band.rows = true := by decide +kernel
private theorem W1_band_ok : checkMidErrBandRows den W1_band.base W1_band.width W1_band.count W1_band.rows = true := by decide +kernel
private theorem W1_q30_ok : checkGVMidErrWeightedRatQ30 31500000000 44 den 586035767 [W1_band.virtualBox] = true := by decide +kernel

def W2_rows : List (Nat × Nat) := Stage2PrefixW2.rsBrackets
private theorem W2_hasZero : ∀ p ∈ W2_rows, ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)), riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := Stage2PrefixW2.rs_hasZero
def W2_band : MidErrBand := { base := 1433600, width := 96, count := 86, rows := W2_rows }
private theorem W2_geom_ok : checkOneShotGeomAux (1400 * den) (1500 * den) W2_band.rows = true := by decide +kernel
private theorem W2_band_ok : checkMidErrBandRows den W2_band.base W2_band.width W2_band.count W2_band.rows = true := by decide +kernel
private theorem W2_q30_ok : checkGVMidErrWeightedRatQ30 31500000000 44 den 544174712 [W2_band.virtualBox] = true := by decide +kernel

def W3_rows : List (Nat × Nat) := Stage2PrefixW3.rsBrackets
private theorem W3_hasZero : ∀ p ∈ W3_rows, ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)), riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := Stage2PrefixW3.rs_hasZero
def W3_band : MidErrBand := { base := 1536000, width := 64, count := 88, rows := W3_rows }
private theorem W3_geom_ok : checkOneShotGeomAux (1500 * den) (1600 * den) W3_band.rows = true := by decide +kernel
private theorem W3_band_ok : checkMidErrBandRows den W3_band.base W3_band.width W3_band.count W3_band.rows = true := by decide +kernel
private theorem W3_q30_ok : checkGVMidErrWeightedRatQ30 31500000000 44 den 346471213 [W3_band.virtualBox] = true := by decide +kernel

def W4_rows : List (Nat × Nat) := Stage2PrefixW4.rsBrackets
private theorem W4_hasZero : ∀ p ∈ W4_rows, ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)), riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := Stage2PrefixW4.rs_hasZero
def W4_band : MidErrBand := { base := 1638400, width := 96, count := 89, rows := W4_rows }
private theorem W4_geom_ok : checkOneShotGeomAux (1600 * den) (1700 * den) W4_band.rows = true := by decide +kernel
private theorem W4_band_ok : checkMidErrBandRows den W4_band.base W4_band.width W4_band.count W4_band.rows = true := by decide +kernel
private theorem W4_q30_ok : checkGVMidErrWeightedRatQ30 31500000000 44 den 492760860 [W4_band.virtualBox] = true := by decide +kernel

def W5_rows : List (Nat × Nat) := Stage2PrefixW5.rsBrackets
private theorem W5_hasZero : ∀ p ∈ W5_rows, ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)), riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := Stage2PrefixW5.rs_hasZero
def W5_band : MidErrBand := { base := 1740800, width := 64, count := 89, rows := W5_rows }
private theorem W5_geom_ok : checkOneShotGeomAux (1700 * den) (1800 * den) W5_band.rows = true := by decide +kernel
private theorem W5_band_ok : checkMidErrBandRows den W5_band.base W5_band.width W5_band.count W5_band.rows = true := by decide +kernel
private theorem W5_q30_ok : checkGVMidErrWeightedRatQ30 31500000000 44 den 309182770 [W5_band.virtualBox] = true := by decide +kernel

def W6_rows : List (Nat × Nat) := Stage2PrefixW6.rsBrackets
private theorem W6_hasZero : ∀ p ∈ W6_rows, ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)), riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := Stage2PrefixW6.rs_hasZero
def W6_band : MidErrBand := { base := 1843200, width := 96, count := 90, rows := W6_rows }
private theorem W6_geom_ok : checkOneShotGeomAux (1800 * den) (1900 * den) W6_band.rows = true := by decide +kernel
private theorem W6_band_ok : checkMidErrBandRows den W6_band.base W6_band.width W6_band.count W6_band.rows = true := by decide +kernel
private theorem W6_q30_ok : checkGVMidErrWeightedRatQ30 31500000000 44 den 442929715 [W6_band.virtualBox] = true := by decide +kernel

def W7_rows : List (Nat × Nat) := mergeBracketLists Stage2PrefixW7.rsBrackets Stage2PrefixEM1.emBrackets
private theorem W7_hasZero : ∀ p ∈ W7_rows, ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)), riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  intro p hp; rcases (mergeBracketLists_mem _ _ p).mp hp with h1 | h2
  · exact Stage2PrefixW7.rs_hasZero p h1
  · exact Stage2PrefixEM1.em_hasZero p h2
def W7_band : MidErrBand := { base := 1945600, width := 96, count := 92, rows := W7_rows }
private theorem W7_geom_ok : checkOneShotGeomAux (1900 * den) (2000 * den) W7_band.rows = true := by decide +kernel
private theorem W7_band_ok : checkMidErrBandRows den W7_band.base W7_band.width W7_band.count W7_band.rows = true := by decide +kernel
private theorem W7_q30_ok : checkGVMidErrWeightedRatQ30 31500000000 44 den 428941892 [W7_band.virtualBox] = true := by decide +kernel

def allCertGains : List (Nat × Nat) := W0_rows ++ W1_rows ++ W2_rows ++ W3_rows ++ W4_rows ++ W5_rows ++ W6_rows ++ W7_rows ++ Stage2PrefixTail.tailBrackets

private theorem allCertGains_hasZero : ∀ g ∈ allCertGains,
    ∃ t ∈ Set.Ioo ((g.1 : ℝ) / (den : ℝ)) ((g.2 : ℝ) / (den : ℝ)),
      riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  intro g hg; unfold allCertGains at hg; simp only [List.mem_append] at hg
  rcases hg with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | ht
  · exact W0_hasZero g h0
  · exact W1_hasZero g h1
  · exact W2_hasZero g h2
  · exact W3_hasZero g h3
  · exact W4_hasZero g h4
  · exact W5_hasZero g h5
  · exact W6_hasZero g h6
  · exact W7_hasZero g h7
  · exact Stage2PrefixTail.tail_hasZero g ht

def W0_stepsHi : List TuringStep := [
  ⟨1331324, []⟩,
  ⟨1331447, []⟩,
  ⟨1331570, []⟩,
  ⟨1331686, []⟩,
  ⟨1331718, [(1331686, 1331718)]⟩,
  ⟨1331841, []⟩,
  ⟨1331964, []⟩,
  ⟨1332087, []⟩,
  ⟨1332210, []⟩,
  ⟨1332333, []⟩,
  ⟨1332456, []⟩,
  ⟨1332579, []⟩,
  ⟨1332702, []⟩,
  ⟨1332707, []⟩,
  ⟨1332755, [(1332707, 1332755)]⟩,
  ⟨1332878, []⟩,
  ⟨1333001, []⟩,
  ⟨1333124, []⟩,
  ⟨1333247, []⟩,
  ⟨1333370, []⟩,
  ⟨1333493, []⟩,
  ⟨1333587, []⟩,
  ⟨1333619, [(1333587, 1333619)]⟩,
  ⟨1333742, []⟩,
  ⟨1333865, []⟩,
  ⟨1333988, []⟩,
  ⟨1334111, []⟩,
  ⟨1334234, []⟩,
  ⟨1334357, []⟩,
  ⟨1334480, []⟩,
  ⟨1334536, []⟩,
  ⟨1334568, [(1334536, 1334568)]⟩,
  ⟨1334691, []⟩,
  ⟨1334814, []⟩,
  ⟨1334937, []⟩,
  ⟨1335060, []⟩,
  ⟨1335183, []⟩,
  ⟨1335306, []⟩,
  ⟨1335429, []⟩,
  ⟨1335552, []⟩,
  ⟨1335675, []⟩,
  ⟨1335798, []⟩,
  ⟨1335921, []⟩,
  ⟨1336044, []⟩,
  ⟨1336167, []⟩,
  ⟨1336290, []⟩,
  ⟨1336413, []⟩,
  ⟨1336536, []⟩,
  ⟨1336659, []⟩,
  ⟨1336715, []⟩,
  ⟨1336747, [(1336715, 1336747)]⟩,
  ⟨1336870, []⟩,
  ⟨1336993, []⟩,
  ⟨1337116, []⟩,
  ⟨1337239, []⟩,
  ⟨1337362, []⟩,
  ⟨1337485, []⟩,
  ⟨1337608, []⟩,
  ⟨1337731, []⟩,
  ⟨1337849, []⟩,
  ⟨1337881, [(1337849, 1337881)]⟩,
  ⟨1338004, []⟩,
  ⟨1338127, []⟩,
  ⟨1338250, []⟩,
  ⟨1338373, []⟩,
  ⟨1338496, []⟩,
  ⟨1338619, []⟩,
  ⟨1338626, []⟩,
  ⟨1338658, [(1338626, 1338658)]⟩,
  ⟨1338781, []⟩,
  ⟨1338904, []⟩,
  ⟨1339027, []⟩,
  ⟨1339150, []⟩,
  ⟨1339273, []⟩,
  ⟨1339396, []⟩,
  ⟨1339519, []⟩,
  ⟨1339642, []⟩,
  ⟨1339765, []⟩,
  ⟨1339888, []⟩,
  ⟨1340011, []⟩,
  ⟨1340134, []⟩,
  ⟨1340257, []⟩,
  ⟨1340380, []⟩,
  ⟨1340428, [(1340380, 1340428)]⟩,
  ⟨1340551, []⟩,
  ⟨1340674, []⟩,
  ⟨1340797, []⟩,
  ⟨1340824, []⟩,
  ⟨1340872, [(1340824, 1340872)]⟩,
  ⟨1340995, []⟩,
  ⟨1341118, []⟩,
  ⟨1341241, []⟩,
  ⟨1341364, []⟩,
  ⟨1341487, []⟩,
  ⟨1341610, []⟩,
  ⟨1341733, []⟩,
  ⟨1341856, []⟩,
  ⟨1341979, []⟩,
  ⟨1342102, []⟩,
  ⟨1342225, []⟩,
  ⟨1342348, []⟩,
  ⟨1342471, []⟩,
  ⟨1342506, []⟩,
  ⟨1342538, [(1342506, 1342538)]⟩,
  ⟨1342661, []⟩,
  ⟨1342784, []⟩,
  ⟨1342907, []⟩,
  ⟨1343030, []⟩,
  ⟨1343153, []⟩,
  ⟨1343276, []⟩,
  ⟨1343399, []⟩,
  ⟨1343438, []⟩,
  ⟨1343470, [(1343438, 1343470)]⟩,
  ⟨1343593, []⟩,
  ⟨1343716, []⟩,
  ⟨1343839, []⟩,
  ⟨1343962, []⟩,
  ⟨1344085, []⟩,
  ⟨1344208, []⟩,
  ⟨1344331, []⟩,
  ⟨1344454, []⟩,
  ⟨1344528, []⟩,
  ⟨1344560, [(1344528, 1344560)]⟩
]
private theorem W0_stepsHi_sub_ok : checkStepsGainsSubseq W0_stepsHi allCertGains = true := by decide +kernel
private theorem W0_turingHi_ok : checkTuringUpperGains Stage2PrefixW0.anchor den 1331201 (822 + W0_band.rows.length) W0_stepsHi = true := by decide +kernel
theorem W0_closed :
    ValidWideZeroList 1210 1300 (W0_band.rows.map (wideBoxOfRat den)) ∧
    ZetaWindow.count (1210 : ℝ) (1300 : ℝ) = W0_band.rows.length ∧
    W0_band.Good den ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ) (([W0_band].flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (549093174 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 1300 31500000000 := by
  have hHiLt : (1300 : ℝ) < (1331201 : ℝ) / (den : ℝ) := by unfold den; norm_num
  have hRight : ZetaWindow.count (0 : ℝ) (1300 : ℝ) ≤ 822 + W0_band.rows.length := by
    exact_mod_cast (ZetaWindow.count_prefix_le_N hHiLt).trans
      (checkTuringUpperGains_sound Stage2PrefixW0.anchor_valid
        (fun st hst g hg => allCertGains_hasZero g (checkStepsGainsSubseq_sound W0_stepsHi_sub_ok st hst g hg)) W0_turingHi_ok)
  have hSplit := ZetaWindow.count_append (by norm_num : (0 : ℝ) ≤ 1210) (by norm_num : (1210 : ℝ) ≤ 1300)
  have hCount : ZetaWindow.count (1210 : ℝ) (1300 : ℝ) ≤ W0_band.rows.length := by
    have h0 := glued_0_1210_validWideZeroList.2; omega
  exact closedStage2Window_of_oneShot_with_band (lo := 1210) (hi := 1300) (den := den)
    (H := 31500000000) (tMaxNum := 44) (limQ30 := 549093174) (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (band := W0_band)
    (by decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44
    W0_geom_ok W0_hasZero hCount W0_band_ok W0_q30_ok 31500000000

def W1_stepsHi : List TuringStep := [
  ⟨1433724, []⟩,
  ⟨1433847, []⟩,
  ⟨1433970, []⟩,
  ⟨1434021, []⟩,
  ⟨1434053, [(1434021, 1434053)]⟩,
  ⟨1434176, []⟩,
  ⟨1434299, []⟩,
  ⟨1434422, []⟩,
  ⟨1434545, []⟩,
  ⟨1434668, []⟩,
  ⟨1434791, []⟩,
  ⟨1434914, []⟩,
  ⟨1435037, []⟩,
  ⟨1435160, []⟩,
  ⟨1435283, []⟩,
  ⟨1435406, []⟩,
  ⟨1435529, []⟩,
  ⟨1435652, []⟩,
  ⟨1435775, []⟩,
  ⟨1435898, []⟩,
  ⟨1436021, []⟩,
  ⟨1436144, []⟩,
  ⟨1436202, []⟩,
  ⟨1436250, [(1436202, 1436250)]⟩,
  ⟨1436373, []⟩,
  ⟨1436496, []⟩,
  ⟨1436619, []⟩,
  ⟨1436621, []⟩,
  ⟨1436669, [(1436621, 1436669)]⟩,
  ⟨1436792, []⟩,
  ⟨1436915, []⟩,
  ⟨1437038, []⟩,
  ⟨1437161, []⟩,
  ⟨1437284, []⟩,
  ⟨1437407, []⟩,
  ⟨1437530, []⟩,
  ⟨1437653, []⟩,
  ⟨1437686, []⟩,
  ⟨1437718, [(1437686, 1437718)]⟩,
  ⟨1437841, []⟩,
  ⟨1437964, []⟩,
  ⟨1438087, []⟩,
  ⟨1438210, []⟩,
  ⟨1438333, []⟩,
  ⟨1438456, []⟩,
  ⟨1438579, []⟩,
  ⟨1438702, []⟩,
  ⟨1438825, []⟩,
  ⟨1438948, []⟩,
  ⟨1439071, []⟩,
  ⟨1439194, []⟩,
  ⟨1439317, []⟩,
  ⟨1439387, []⟩,
  ⟨1439419, [(1439387, 1439419)]⟩,
  ⟨1439542, []⟩,
  ⟨1439665, []⟩,
  ⟨1439788, []⟩,
  ⟨1439911, []⟩,
  ⟨1440034, []⟩,
  ⟨1440157, []⟩,
  ⟨1440280, []⟩,
  ⟨1440403, []⟩,
  ⟨1440526, []⟩,
  ⟨1440649, []⟩,
  ⟨1440772, []⟩,
  ⟨1440839, []⟩,
  ⟨1440871, [(1440839, 1440871)]⟩,
  ⟨1440994, []⟩,
  ⟨1441117, []⟩,
  ⟨1441240, []⟩,
  ⟨1441363, []⟩,
  ⟨1441486, []⟩,
  ⟨1441609, []⟩,
  ⟨1441732, []⟩,
  ⟨1441855, []⟩,
  ⟨1441916, []⟩,
  ⟨1441948, [(1441916, 1441948)]⟩,
  ⟨1442071, []⟩,
  ⟨1442194, []⟩,
  ⟨1442317, []⟩,
  ⟨1442440, []⟩,
  ⟨1442563, []⟩,
  ⟨1442686, []⟩,
  ⟨1442809, []⟩,
  ⟨1442932, []⟩,
  ⟨1443055, []⟩,
  ⟨1443120, []⟩,
  ⟨1443168, [(1443120, 1443168)]⟩,
  ⟨1443291, []⟩,
  ⟨1443414, []⟩,
  ⟨1443537, []⟩,
  ⟨1443660, []⟩,
  ⟨1443783, []⟩,
  ⟨1443841, []⟩,
  ⟨1443889, [(1443841, 1443889)]⟩,
  ⟨1444012, []⟩,
  ⟨1444135, []⟩,
  ⟨1444258, []⟩,
  ⟨1444381, []⟩,
  ⟨1444504, []⟩,
  ⟨1444627, []⟩,
  ⟨1444750, []⟩,
  ⟨1444873, []⟩,
  ⟨1444996, []⟩,
  ⟨1445111, []⟩,
  ⟨1445143, [(1445111, 1445143)]⟩,
  ⟨1445266, []⟩,
  ⟨1445389, []⟩,
  ⟨1445512, []⟩,
  ⟨1445635, []⟩,
  ⟨1445758, []⟩,
  ⟨1445837, []⟩,
  ⟨1445869, [(1445837, 1445869)]⟩,
  ⟨1445992, []⟩,
  ⟨1446115, []⟩,
  ⟨1446238, []⟩,
  ⟨1446361, []⟩,
  ⟨1446484, []⟩,
  ⟨1446607, []⟩,
  ⟨1446730, []⟩,
  ⟨1446853, []⟩,
  ⟨1446976, []⟩,
  ⟨1447099, []⟩,
  ⟨1447222, []⟩,
  ⟨1447345, []⟩,
  ⟨1447468, []⟩,
  ⟨1447591, []⟩,
  ⟨1447714, []⟩,
  ⟨1447759, []⟩,
  ⟨1447791, [(1447759, 1447791)]⟩
]
private theorem W1_stepsHi_sub_ok : checkStepsGainsSubseq W1_stepsHi allCertGains = true := by decide +kernel
private theorem W1_turingHi_ok : checkTuringUpperGains Stage2PrefixW1.anchor den 1433601 (897 + W1_band.rows.length) W1_stepsHi = true := by decide +kernel
def W1_stepsLo : List TuringStep := [
  ⟨1318324, [(1318292, 1318324)]⟩,
  ⟨1318367, []⟩,
  ⟨1318490, []⟩,
  ⟨1318613, []⟩,
  ⟨1318736, []⟩,
  ⟨1318859, []⟩,
  ⟨1318982, []⟩,
  ⟨1319105, []⟩,
  ⟨1319228, []⟩,
  ⟨1319351, []⟩,
  ⟨1319474, []⟩,
  ⟨1319597, []⟩,
  ⟨1319720, []⟩,
  ⟨1319843, []⟩,
  ⟨1319966, []⟩,
  ⟨1320089, []⟩,
  ⟨1320121, [(1320089, 1320121)]⟩,
  ⟨1320158, []⟩,
  ⟨1320281, []⟩,
  ⟨1320404, []⟩,
  ⟨1320527, []⟩,
  ⟨1320650, []⟩,
  ⟨1320773, []⟩,
  ⟨1320896, []⟩,
  ⟨1321019, []⟩,
  ⟨1321115, [(1321019, 1321115)]⟩,
  ⟨1321217, []⟩,
  ⟨1321340, []⟩,
  ⟨1321436, [(1321340, 1321436)]⟩,
  ⟨1321461, []⟩,
  ⟨1321584, []⟩,
  ⟨1321707, []⟩,
  ⟨1321830, []⟩,
  ⟨1321953, []⟩,
  ⟨1322076, []⟩,
  ⟨1322199, []⟩,
  ⟨1322322, []⟩,
  ⟨1322445, []⟩,
  ⟨1322568, []⟩,
  ⟨1322691, []⟩,
  ⟨1322814, []⟩,
  ⟨1322937, []⟩,
  ⟨1322969, [(1322937, 1322969)]⟩,
  ⟨1323046, []⟩,
  ⟨1323169, []⟩,
  ⟨1323292, []⟩,
  ⟨1323415, []⟩,
  ⟨1323538, []⟩,
  ⟨1323661, []⟩,
  ⟨1323784, []⟩,
  ⟨1323907, []⟩,
  ⟨1324030, []⟩,
  ⟨1324153, []⟩,
  ⟨1324276, []⟩,
  ⟨1324399, []⟩,
  ⟨1324522, []⟩,
  ⟨1324554, [(1324522, 1324554)]⟩,
  ⟨1324669, []⟩,
  ⟨1324792, []⟩,
  ⟨1324915, []⟩,
  ⟨1325038, []⟩,
  ⟨1325161, []⟩,
  ⟨1325193, [(1325161, 1325193)]⟩,
  ⟨1325208, []⟩,
  ⟨1325331, []⟩,
  ⟨1325454, []⟩,
  ⟨1325577, []⟩,
  ⟨1325700, []⟩,
  ⟨1325823, []⟩,
  ⟨1325946, []⟩,
  ⟨1326069, []⟩,
  ⟨1326192, []⟩,
  ⟨1326315, []⟩,
  ⟨1326438, []⟩,
  ⟨1326470, [(1326438, 1326470)]⟩,
  ⟨1326555, []⟩,
  ⟨1326678, []⟩,
  ⟨1326801, []⟩,
  ⟨1326924, []⟩,
  ⟨1327047, []⟩,
  ⟨1327170, []⟩,
  ⟨1327293, []⟩,
  ⟨1327416, []⟩,
  ⟨1327539, []⟩,
  ⟨1327662, []⟩,
  ⟨1327785, []⟩,
  ⟨1327908, []⟩,
  ⟨1327940, [(1327908, 1327940)]⟩,
  ⟨1328046, []⟩,
  ⟨1328169, []⟩,
  ⟨1328292, []⟩,
  ⟨1328415, []⟩,
  ⟨1328538, []⟩,
  ⟨1328661, []⟩,
  ⟨1328784, []⟩,
  ⟨1328907, []⟩,
  ⟨1329030, []⟩,
  ⟨1329153, []⟩,
  ⟨1329276, []⟩,
  ⟨1329399, []⟩,
  ⟨1329431, [(1329399, 1329431)]⟩,
  ⟨1329468, []⟩,
  ⟨1329591, []⟩,
  ⟨1329714, []⟩,
  ⟨1329837, []⟩,
  ⟨1329960, []⟩,
  ⟨1330083, []⟩,
  ⟨1330206, []⟩,
  ⟨1330329, []⟩,
  ⟨1330452, []⟩,
  ⟨1330575, []⟩,
  ⟨1330607, [(1330575, 1330607)]⟩,
  ⟨1330708, []⟩,
  ⟨1330831, []⟩,
  ⟨1330954, []⟩,
  ⟨1331077, []⟩,
  ⟨1331200, []⟩
]
private theorem W1_stepsLo_sub_ok : checkStepsGainsSubseq W1_stepsLo allCertGains = true := by decide +kernel
private theorem W1_turingLo_ok : checkTuringLowerGains Stage2PrefixW1.anchor den 1318292 (1300 * den) 897 W1_stepsLo = true := by decide +kernel
theorem W1_closed :
    ValidWideZeroList 1300 1400 (W1_band.rows.map (wideBoxOfRat den)) ∧
    ZetaWindow.count (1300 : ℝ) (1400 : ℝ) = W1_band.rows.length ∧
    W1_band.Good den ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ) (([W1_band].flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (586035767 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 1400 31500000000 := by
  have hCount : ZetaWindow.count (1300 : ℝ) (1400 : ℝ) ≤ W1_band.rows.length :=
    windowCount_le_of_turingGains (lo := 1300) (hi := 1400) (den := den)
      (loStartN := 1318292) (hiUpN := 1433601) (nLo := 897) (m := W1_band.rows.length)
      (by decide) (by omega) (by unfold den; omega)
      Stage2PrefixW1.anchor_valid Stage2PrefixW1.anchor_valid
      (fun st hst g hg => allCertGains_hasZero g (checkStepsGainsSubseq_sound W1_stepsLo_sub_ok st hst g hg))
      (fun st hst g hg => allCertGains_hasZero g (checkStepsGainsSubseq_sound W1_stepsHi_sub_ok st hst g hg))
      W1_turingLo_ok W1_turingHi_ok
  exact closedStage2Window_of_oneShot_with_band (lo := 1300) (hi := 1400) (den := den)
    (H := 31500000000) (tMaxNum := 44) (limQ30 := 586035767) (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (band := W1_band)
    (by decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44
    W1_geom_ok W1_hasZero hCount W1_band_ok W1_q30_ok 31500000000

def W2_stepsHi : List TuringStep := [
  ⟨1536124, []⟩,
  ⟨1536247, []⟩,
  ⟨1536336, []⟩,
  ⟨1536384, [(1536336, 1536384)]⟩,
  ⟨1536507, []⟩,
  ⟨1536630, []⟩,
  ⟨1536753, []⟩,
  ⟨1536876, []⟩,
  ⟨1536999, []⟩,
  ⟨1537122, []⟩,
  ⟨1537130, []⟩,
  ⟨1537162, [(1537130, 1537162)]⟩,
  ⟨1537285, []⟩,
  ⟨1537408, []⟩,
  ⟨1537531, []⟩,
  ⟨1537654, []⟩,
  ⟨1537777, []⟩,
  ⟨1537900, []⟩,
  ⟨1538023, []⟩,
  ⟨1538146, []⟩,
  ⟨1538269, []⟩,
  ⟨1538386, []⟩,
  ⟨1538418, [(1538386, 1538418)]⟩,
  ⟨1538541, []⟩,
  ⟨1538664, []⟩,
  ⟨1538787, []⟩,
  ⟨1538910, []⟩,
  ⟨1539033, []⟩,
  ⟨1539149, []⟩,
  ⟨1539181, [(1539149, 1539181)]⟩,
  ⟨1539304, []⟩,
  ⟨1539427, []⟩,
  ⟨1539550, []⟩,
  ⟨1539673, []⟩,
  ⟨1539796, []⟩,
  ⟨1539919, []⟩,
  ⟨1540042, []⟩,
  ⟨1540165, []⟩,
  ⟨1540288, []⟩,
  ⟨1540411, []⟩,
  ⟨1540534, []⟩,
  ⟨1540657, []⟩,
  ⟨1540780, []⟩,
  ⟨1540903, []⟩,
  ⟨1541026, []⟩,
  ⟨1541149, []⟩,
  ⟨1541272, []⟩,
  ⟨1541372, []⟩,
  ⟨1541404, [(1541372, 1541404)]⟩,
  ⟨1541527, []⟩,
  ⟨1541650, []⟩,
  ⟨1541773, []⟩,
  ⟨1541896, []⟩,
  ⟨1542019, []⟩,
  ⟨1542142, []⟩,
  ⟨1542265, []⟩,
  ⟨1542285, []⟩,
  ⟨1542317, [(1542285, 1542317)]⟩,
  ⟨1542440, []⟩,
  ⟨1542563, []⟩,
  ⟨1542686, []⟩,
  ⟨1542809, []⟩,
  ⟨1542932, []⟩,
  ⟨1543055, []⟩,
  ⟨1543178, []⟩,
  ⟨1543301, []⟩,
  ⟨1543424, []⟩,
  ⟨1543547, []⟩,
  ⟨1543569, []⟩,
  ⟨1543601, [(1543569, 1543601)]⟩,
  ⟨1543724, []⟩,
  ⟨1543847, []⟩,
  ⟨1543970, []⟩,
  ⟨1544093, []⟩,
  ⟨1544216, []⟩,
  ⟨1544339, []⟩,
  ⟨1544435, []⟩,
  ⟨1544467, [(1544435, 1544467)]⟩,
  ⟨1544590, []⟩,
  ⟨1544713, []⟩,
  ⟨1544836, []⟩,
  ⟨1544959, []⟩,
  ⟨1545082, []⟩,
  ⟨1545205, []⟩,
  ⟨1545328, []⟩,
  ⟨1545451, []⟩,
  ⟨1545487, []⟩,
  ⟨1545519, [(1545487, 1545519)]⟩,
  ⟨1545642, []⟩,
  ⟨1545765, []⟩,
  ⟨1545888, []⟩,
  ⟨1546011, []⟩,
  ⟨1546134, []⟩,
  ⟨1546257, []⟩,
  ⟨1546380, []⟩,
  ⟨1546503, []⟩,
  ⟨1546625, []⟩,
  ⟨1546657, [(1546625, 1546657)]⟩,
  ⟨1546780, []⟩,
  ⟨1546903, []⟩,
  ⟨1547026, []⟩,
  ⟨1547149, []⟩,
  ⟨1547272, []⟩,
  ⟨1547395, []⟩,
  ⟨1547518, []⟩,
  ⟨1547641, []⟩,
  ⟨1547764, []⟩,
  ⟨1547887, []⟩,
  ⟨1548010, []⟩,
  ⟨1548133, []⟩,
  ⟨1548193, []⟩,
  ⟨1548225, [(1548193, 1548225)]⟩,
  ⟨1548348, []⟩,
  ⟨1548471, []⟩,
  ⟨1548594, []⟩,
  ⟨1548717, []⟩,
  ⟨1548840, []⟩,
  ⟨1548876, []⟩,
  ⟨1548908, [(1548876, 1548908)]⟩
]
private theorem W2_stepsHi_sub_ok : checkStepsGainsSubseq W2_stepsHi allCertGains = true := by decide +kernel
private theorem W2_turingHi_ok : checkTuringUpperGains Stage2PrefixW2.anchor den 1536001 (983 + W2_band.rows.length) W2_stepsHi = true := by decide +kernel
def W2_stepsLo : List TuringStep := [
  ⟨1420638, [(1420606, 1420638)]⟩,
  ⟨1420724, []⟩,
  ⟨1420847, []⟩,
  ⟨1420970, []⟩,
  ⟨1421093, []⟩,
  ⟨1421216, []⟩,
  ⟨1421248, [(1421216, 1421248)]⟩,
  ⟨1421300, []⟩,
  ⟨1421423, []⟩,
  ⟨1421546, []⟩,
  ⟨1421669, []⟩,
  ⟨1421792, []⟩,
  ⟨1421915, []⟩,
  ⟨1422038, []⟩,
  ⟨1422161, []⟩,
  ⟨1422284, []⟩,
  ⟨1422407, []⟩,
  ⟨1422530, []⟩,
  ⟨1422653, []⟩,
  ⟨1422776, []⟩,
  ⟨1422899, []⟩,
  ⟨1422931, [(1422899, 1422931)]⟩,
  ⟨1422959, []⟩,
  ⟨1423082, []⟩,
  ⟨1423205, []⟩,
  ⟨1423328, []⟩,
  ⟨1423451, []⟩,
  ⟨1423574, []⟩,
  ⟨1423697, []⟩,
  ⟨1423820, []⟩,
  ⟨1423943, []⟩,
  ⟨1424066, []⟩,
  ⟨1424098, [(1424066, 1424098)]⟩,
  ⟨1424127, []⟩,
  ⟨1424250, []⟩,
  ⟨1424373, []⟩,
  ⟨1424496, []⟩,
  ⟨1424619, []⟩,
  ⟨1424742, []⟩,
  ⟨1424865, []⟩,
  ⟨1424988, []⟩,
  ⟨1425111, []⟩,
  ⟨1425234, []⟩,
  ⟨1425282, [(1425234, 1425282)]⟩,
  ⟨1425305, []⟩,
  ⟨1425428, []⟩,
  ⟨1425551, []⟩,
  ⟨1425674, []⟩,
  ⟨1425797, []⟩,
  ⟨1425920, []⟩,
  ⟨1426043, []⟩,
  ⟨1426091, [(1426043, 1426091)]⟩,
  ⟨1426122, []⟩,
  ⟨1426245, []⟩,
  ⟨1426368, []⟩,
  ⟨1426491, []⟩,
  ⟨1426614, []⟩,
  ⟨1426737, []⟩,
  ⟨1426860, []⟩,
  ⟨1426892, [(1426860, 1426892)]⟩,
  ⟨1426992, []⟩,
  ⟨1427115, []⟩,
  ⟨1427238, []⟩,
  ⟨1427361, []⟩,
  ⟨1427484, []⟩,
  ⟨1427607, []⟩,
  ⟨1427730, []⟩,
  ⟨1427853, []⟩,
  ⟨1427976, []⟩,
  ⟨1428099, []⟩,
  ⟨1428222, []⟩,
  ⟨1428345, []⟩,
  ⟨1428377, [(1428345, 1428377)]⟩,
  ⟨1428446, []⟩,
  ⟨1428569, []⟩,
  ⟨1428692, []⟩,
  ⟨1428815, []⟩,
  ⟨1428938, []⟩,
  ⟨1429061, []⟩,
  ⟨1429184, []⟩,
  ⟨1429307, []⟩,
  ⟨1429430, []⟩,
  ⟨1429553, []⟩,
  ⟨1429676, []⟩,
  ⟨1429799, []⟩,
  ⟨1429922, []⟩,
  ⟨1430045, []⟩,
  ⟨1430077, [(1430045, 1430077)]⟩,
  ⟨1430137, []⟩,
  ⟨1430260, []⟩,
  ⟨1430383, []⟩,
  ⟨1430506, []⟩,
  ⟨1430629, []⟩,
  ⟨1430752, []⟩,
  ⟨1430875, []⟩,
  ⟨1430998, []⟩,
  ⟨1431121, []⟩,
  ⟨1431244, []⟩,
  ⟨1431367, []⟩,
  ⟨1431399, [(1431367, 1431399)]⟩,
  ⟨1431410, []⟩,
  ⟨1431533, []⟩,
  ⟨1431656, []⟩,
  ⟨1431779, []⟩,
  ⟨1431902, []⟩,
  ⟨1432025, []⟩,
  ⟨1432148, []⟩,
  ⟨1432271, []⟩,
  ⟨1432394, []⟩,
  ⟨1432426, [(1432394, 1432426)]⟩,
  ⟨1432428, []⟩,
  ⟨1432551, []⟩,
  ⟨1432674, []⟩,
  ⟨1432797, []⟩,
  ⟨1432920, []⟩,
  ⟨1433043, []⟩,
  ⟨1433166, []⟩,
  ⟨1433289, []⟩,
  ⟨1433412, []⟩,
  ⟨1433460, [(1433412, 1433460)]⟩,
  ⟨1433477, []⟩,
  ⟨1433600, []⟩
]
private theorem W2_stepsLo_sub_ok : checkStepsGainsSubseq W2_stepsLo allCertGains = true := by decide +kernel
private theorem W2_turingLo_ok : checkTuringLowerGains Stage2PrefixW2.anchor den 1420606 (1400 * den) 983 W2_stepsLo = true := by decide +kernel
theorem W2_closed :
    ValidWideZeroList 1400 1500 (W2_band.rows.map (wideBoxOfRat den)) ∧
    ZetaWindow.count (1400 : ℝ) (1500 : ℝ) = W2_band.rows.length ∧
    W2_band.Good den ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ) (([W2_band].flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (544174712 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 1500 31500000000 := by
  have hCount : ZetaWindow.count (1400 : ℝ) (1500 : ℝ) ≤ W2_band.rows.length :=
    windowCount_le_of_turingGains (lo := 1400) (hi := 1500) (den := den)
      (loStartN := 1420606) (hiUpN := 1536001) (nLo := 983) (m := W2_band.rows.length)
      (by decide) (by omega) (by unfold den; omega)
      Stage2PrefixW2.anchor_valid Stage2PrefixW2.anchor_valid
      (fun st hst g hg => allCertGains_hasZero g (checkStepsGainsSubseq_sound W2_stepsLo_sub_ok st hst g hg))
      (fun st hst g hg => allCertGains_hasZero g (checkStepsGainsSubseq_sound W2_stepsHi_sub_ok st hst g hg))
      W2_turingLo_ok W2_turingHi_ok
  exact closedStage2Window_of_oneShot_with_band (lo := 1400) (hi := 1500) (den := den)
    (H := 31500000000) (tMaxNum := 44) (limQ30 := 544174712) (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (band := W2_band)
    (by decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44
    W2_geom_ok W2_hasZero hCount W2_band_ok W2_q30_ok 31500000000

def W3_stepsHi : List TuringStep := [
  ⟨1638425, []⟩,
  ⟨1638473, [(1638425, 1638473)]⟩,
  ⟨1638596, []⟩,
  ⟨1638719, []⟩,
  ⟨1638842, []⟩,
  ⟨1638965, []⟩,
  ⟨1639088, []⟩,
  ⟨1639211, []⟩,
  ⟨1639334, []⟩,
  ⟨1639457, []⟩,
  ⟨1639580, []⟩,
  ⟨1639703, []⟩,
  ⟨1639826, []⟩,
  ⟨1639949, []⟩,
  ⟨1640072, []⟩,
  ⟨1640195, []⟩,
  ⟨1640318, []⟩,
  ⟨1640342, []⟩,
  ⟨1640374, [(1640342, 1640374)]⟩,
  ⟨1640497, []⟩,
  ⟨1640620, []⟩,
  ⟨1640743, []⟩,
  ⟨1640866, []⟩,
  ⟨1640989, []⟩,
  ⟨1641112, []⟩,
  ⟨1641235, []⟩,
  ⟨1641267, []⟩,
  ⟨1641299, [(1641267, 1641299)]⟩,
  ⟨1641422, []⟩,
  ⟨1641545, []⟩,
  ⟨1641668, []⟩,
  ⟨1641791, []⟩,
  ⟨1641914, []⟩,
  ⟨1642037, []⟩,
  ⟨1642127, []⟩,
  ⟨1642159, [(1642127, 1642159)]⟩,
  ⟨1642282, []⟩,
  ⟨1642405, []⟩,
  ⟨1642528, []⟩,
  ⟨1642651, []⟩,
  ⟨1642774, []⟩,
  ⟨1642897, []⟩,
  ⟨1643020, []⟩,
  ⟨1643143, []⟩,
  ⟨1643266, []⟩,
  ⟨1643389, []⟩,
  ⟨1643512, []⟩,
  ⟨1643635, []⟩,
  ⟨1643758, []⟩,
  ⟨1643881, []⟩,
  ⟨1644004, []⟩,
  ⟨1644038, []⟩,
  ⟨1644070, [(1644038, 1644070)]⟩,
  ⟨1644193, []⟩,
  ⟨1644316, []⟩,
  ⟨1644439, []⟩,
  ⟨1644562, []⟩,
  ⟨1644685, []⟩,
  ⟨1644808, []⟩,
  ⟨1644828, []⟩,
  ⟨1644860, [(1644828, 1644860)]⟩,
  ⟨1644983, []⟩,
  ⟨1645106, []⟩,
  ⟨1645229, []⟩,
  ⟨1645352, []⟩,
  ⟨1645475, []⟩,
  ⟨1645598, []⟩,
  ⟨1645721, []⟩,
  ⟨1645844, []⟩,
  ⟨1645967, []⟩,
  ⟨1646090, []⟩,
  ⟨1646122, []⟩,
  ⟨1646154, [(1646122, 1646154)]⟩,
  ⟨1646277, []⟩,
  ⟨1646400, []⟩,
  ⟨1646523, []⟩,
  ⟨1646646, []⟩,
  ⟨1646769, []⟩,
  ⟨1646892, []⟩,
  ⟨1647015, []⟩,
  ⟨1647138, []⟩,
  ⟨1647261, []⟩,
  ⟨1647384, []⟩,
  ⟨1647432, []⟩,
  ⟨1647464, [(1647432, 1647464)]⟩,
  ⟨1647587, []⟩,
  ⟨1647710, []⟩,
  ⟨1647833, []⟩,
  ⟨1647956, []⟩,
  ⟨1648079, []⟩,
  ⟨1648202, []⟩,
  ⟨1648325, []⟩,
  ⟨1648448, []⟩,
  ⟨1648571, []⟩,
  ⟨1648595, []⟩,
  ⟨1648691, [(1648595, 1648691)]⟩,
  ⟨1648814, []⟩,
  ⟨1648852, []⟩,
  ⟨1648948, [(1648852, 1648948)]⟩,
  ⟨1649071, []⟩,
  ⟨1649194, []⟩,
  ⟨1649317, []⟩,
  ⟨1649440, []⟩,
  ⟨1649563, []⟩,
  ⟨1649686, []⟩,
  ⟨1649809, []⟩,
  ⟨1649932, []⟩,
  ⟨1650055, []⟩,
  ⟨1650096, []⟩,
  ⟨1650128, [(1650096, 1650128)]⟩,
  ⟨1650251, []⟩,
  ⟨1650374, []⟩,
  ⟨1650497, []⟩,
  ⟨1650620, []⟩,
  ⟨1650743, []⟩,
  ⟨1650866, []⟩,
  ⟨1650989, []⟩,
  ⟨1651112, []⟩,
  ⟨1651235, []⟩,
  ⟨1651358, []⟩,
  ⟨1651481, []⟩,
  ⟨1651604, []⟩,
  ⟨1651727, []⟩,
  ⟨1651777, []⟩,
  ⟨1651809, [(1651777, 1651809)]⟩
]
private theorem W3_stepsHi_sub_ok : checkStepsGainsSubseq W3_stepsHi allCertGains = true := by decide +kernel
private theorem W3_turingHi_ok : checkTuringUpperGains Stage2PrefixW3.anchor den 1638401 (1069 + W3_band.rows.length) W3_stepsHi = true := by decide +kernel
def W3_stepsLo : List TuringStep := [
  ⟨1521855, [(1521823, 1521855)]⟩,
  ⟨1521970, []⟩,
  ⟨1522093, []⟩,
  ⟨1522216, []⟩,
  ⟨1522339, []⟩,
  ⟨1522462, []⟩,
  ⟨1522585, []⟩,
  ⟨1522708, []⟩,
  ⟨1522831, []⟩,
  ⟨1522954, []⟩,
  ⟨1523077, []⟩,
  ⟨1523200, []⟩,
  ⟨1523323, []⟩,
  ⟨1523446, []⟩,
  ⟨1523569, []⟩,
  ⟨1523692, []⟩,
  ⟨1523815, []⟩,
  ⟨1523847, [(1523815, 1523847)]⟩,
  ⟨1523872, []⟩,
  ⟨1523995, []⟩,
  ⟨1524118, []⟩,
  ⟨1524241, []⟩,
  ⟨1524364, []⟩,
  ⟨1524487, []⟩,
  ⟨1524610, []⟩,
  ⟨1524733, []⟩,
  ⟨1524856, []⟩,
  ⟨1524979, []⟩,
  ⟨1525011, [(1524979, 1525011)]⟩,
  ⟨1525091, []⟩,
  ⟨1525214, []⟩,
  ⟨1525337, []⟩,
  ⟨1525460, []⟩,
  ⟨1525583, []⟩,
  ⟨1525706, []⟩,
  ⟨1525754, [(1525706, 1525754)]⟩,
  ⟨1525816, []⟩,
  ⟨1525939, []⟩,
  ⟨1526062, []⟩,
  ⟨1526185, []⟩,
  ⟨1526308, []⟩,
  ⟨1526431, []⟩,
  ⟨1526463, [(1526431, 1526463)]⟩,
  ⟨1526500, []⟩,
  ⟨1526623, []⟩,
  ⟨1526746, []⟩,
  ⟨1526869, []⟩,
  ⟨1526992, []⟩,
  ⟨1527115, []⟩,
  ⟨1527238, []⟩,
  ⟨1527361, []⟩,
  ⟨1527484, []⟩,
  ⟨1527607, []⟩,
  ⟨1527730, []⟩,
  ⟨1527853, []⟩,
  ⟨1527976, []⟩,
  ⟨1528008, [(1527976, 1528008)]⟩,
  ⟨1528048, []⟩,
  ⟨1528171, []⟩,
  ⟨1528294, []⟩,
  ⟨1528417, []⟩,
  ⟨1528540, []⟩,
  ⟨1528663, []⟩,
  ⟨1528786, []⟩,
  ⟨1528909, []⟩,
  ⟨1529032, []⟩,
  ⟨1529155, []⟩,
  ⟨1529187, [(1529155, 1529187)]⟩,
  ⟨1529261, []⟩,
  ⟨1529384, []⟩,
  ⟨1529507, []⟩,
  ⟨1529630, []⟩,
  ⟨1529753, []⟩,
  ⟨1529876, []⟩,
  ⟨1529999, []⟩,
  ⟨1530031, [(1529999, 1530031)]⟩,
  ⟨1530052, []⟩,
  ⟨1530175, []⟩,
  ⟨1530298, []⟩,
  ⟨1530421, []⟩,
  ⟨1530544, []⟩,
  ⟨1530667, []⟩,
  ⟨1530790, []⟩,
  ⟨1530913, []⟩,
  ⟨1531036, []⟩,
  ⟨1531159, []⟩,
  ⟨1531282, []⟩,
  ⟨1531405, []⟩,
  ⟨1531528, []⟩,
  ⟨1531651, []⟩,
  ⟨1531683, [(1531651, 1531683)]⟩,
  ⟨1531749, []⟩,
  ⟨1531872, []⟩,
  ⟨1531995, []⟩,
  ⟨1532118, []⟩,
  ⟨1532241, []⟩,
  ⟨1532364, []⟩,
  ⟨1532487, []⟩,
  ⟨1532610, []⟩,
  ⟨1532733, []⟩,
  ⟨1532856, []⟩,
  ⟨1532979, []⟩,
  ⟨1533011, [(1532979, 1533011)]⟩,
  ⟨1533062, []⟩,
  ⟨1533185, []⟩,
  ⟨1533308, []⟩,
  ⟨1533431, []⟩,
  ⟨1533554, []⟩,
  ⟨1533677, []⟩,
  ⟨1533709, [(1533677, 1533709)]⟩,
  ⟨1533771, []⟩,
  ⟨1533894, []⟩,
  ⟨1534017, []⟩,
  ⟨1534140, []⟩,
  ⟨1534263, []⟩,
  ⟨1534386, []⟩,
  ⟨1534509, []⟩,
  ⟨1534632, []⟩,
  ⟨1534755, []⟩,
  ⟨1534878, []⟩,
  ⟨1535001, []⟩,
  ⟨1535124, []⟩,
  ⟨1535247, []⟩,
  ⟨1535370, []⟩,
  ⟨1535493, []⟩,
  ⟨1535616, []⟩,
  ⟨1535648, [(1535616, 1535648)]⟩,
  ⟨1535754, []⟩,
  ⟨1535877, []⟩,
  ⟨1536000, []⟩
]
private theorem W3_stepsLo_sub_ok : checkStepsGainsSubseq W3_stepsLo allCertGains = true := by decide +kernel
private theorem W3_turingLo_ok : checkTuringLowerGains Stage2PrefixW3.anchor den 1521823 (1500 * den) 1069 W3_stepsLo = true := by decide +kernel
theorem W3_closed :
    ValidWideZeroList 1500 1600 (W3_band.rows.map (wideBoxOfRat den)) ∧
    ZetaWindow.count (1500 : ℝ) (1600 : ℝ) = W3_band.rows.length ∧
    W3_band.Good den ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ) (([W3_band].flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (346471213 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 1600 31500000000 := by
  have hCount : ZetaWindow.count (1500 : ℝ) (1600 : ℝ) ≤ W3_band.rows.length :=
    windowCount_le_of_turingGains (lo := 1500) (hi := 1600) (den := den)
      (loStartN := 1521823) (hiUpN := 1638401) (nLo := 1069) (m := W3_band.rows.length)
      (by decide) (by omega) (by unfold den; omega)
      Stage2PrefixW3.anchor_valid Stage2PrefixW3.anchor_valid
      (fun st hst g hg => allCertGains_hasZero g (checkStepsGainsSubseq_sound W3_stepsLo_sub_ok st hst g hg))
      (fun st hst g hg => allCertGains_hasZero g (checkStepsGainsSubseq_sound W3_stepsHi_sub_ok st hst g hg))
      W3_turingLo_ok W3_turingHi_ok
  exact closedStage2Window_of_oneShot_with_band (lo := 1500) (hi := 1600) (den := den)
    (H := 31500000000) (tMaxNum := 44) (limQ30 := 346471213) (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (band := W3_band)
    (by decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44
    W3_geom_ok W3_hasZero hCount W3_band_ok W3_q30_ok 31500000000

def W4_stepsHi : List TuringStep := [
  ⟨1740924, []⟩,
  ⟨1741047, []⟩,
  ⟨1741170, []⟩,
  ⟨1741293, []⟩,
  ⟨1741416, []⟩,
  ⟨1741539, []⟩,
  ⟨1741624, []⟩,
  ⟨1741656, [(1741624, 1741656)]⟩,
  ⟨1741779, []⟩,
  ⟨1741902, []⟩,
  ⟨1742025, []⟩,
  ⟨1742148, []⟩,
  ⟨1742271, []⟩,
  ⟨1742394, []⟩,
  ⟨1742517, []⟩,
  ⟨1742640, []⟩,
  ⟨1742653, []⟩,
  ⟨1742685, [(1742653, 1742685)]⟩,
  ⟨1742808, []⟩,
  ⟨1742931, []⟩,
  ⟨1743054, []⟩,
  ⟨1743177, []⟩,
  ⟨1743300, []⟩,
  ⟨1743423, []⟩,
  ⟨1743546, []⟩,
  ⟨1743669, []⟩,
  ⟨1743777, []⟩,
  ⟨1743809, [(1743777, 1743809)]⟩,
  ⟨1743932, []⟩,
  ⟨1744055, []⟩,
  ⟨1744178, []⟩,
  ⟨1744301, []⟩,
  ⟨1744424, []⟩,
  ⟨1744547, []⟩,
  ⟨1744670, []⟩,
  ⟨1744793, []⟩,
  ⟨1744916, []⟩,
  ⟨1745039, []⟩,
  ⟨1745162, []⟩,
  ⟨1745178, []⟩,
  ⟨1745210, [(1745178, 1745210)]⟩,
  ⟨1745333, []⟩,
  ⟨1745456, []⟩,
  ⟨1745579, []⟩,
  ⟨1745702, []⟩,
  ⟨1745825, []⟩,
  ⟨1745948, []⟩,
  ⟨1746071, []⟩,
  ⟨1746194, []⟩,
  ⟨1746317, []⟩,
  ⟨1746440, []⟩,
  ⟨1746563, []⟩,
  ⟨1746686, []⟩,
  ⟨1746809, []⟩,
  ⟨1746932, []⟩,
  ⟨1747055, []⟩,
  ⟨1747178, []⟩,
  ⟨1747190, []⟩,
  ⟨1747222, [(1747190, 1747222)]⟩,
  ⟨1747345, []⟩,
  ⟨1747468, []⟩,
  ⟨1747550, []⟩,
  ⟨1747598, [(1747550, 1747598)]⟩,
  ⟨1747721, []⟩,
  ⟨1747844, []⟩,
  ⟨1747967, []⟩,
  ⟨1748090, []⟩,
  ⟨1748213, []⟩,
  ⟨1748336, []⟩,
  ⟨1748459, []⟩,
  ⟨1748582, []⟩,
  ⟨1748705, []⟩,
  ⟨1748828, []⟩,
  ⟨1748886, []⟩,
  ⟨1748918, [(1748886, 1748918)]⟩,
  ⟨1749041, []⟩,
  ⟨1749164, []⟩,
  ⟨1749287, []⟩,
  ⟨1749410, []⟩,
  ⟨1749500, []⟩,
  ⟨1749532, [(1749500, 1749532)]⟩,
  ⟨1749655, []⟩,
  ⟨1749778, []⟩,
  ⟨1749901, []⟩,
  ⟨1750024, []⟩,
  ⟨1750147, []⟩,
  ⟨1750270, []⟩,
  ⟨1750393, []⟩,
  ⟨1750516, []⟩,
  ⟨1750639, []⟩,
  ⟨1750762, []⟩,
  ⟨1750800, []⟩,
  ⟨1750832, [(1750800, 1750832)]⟩,
  ⟨1750955, []⟩,
  ⟨1751078, []⟩,
  ⟨1751201, []⟩,
  ⟨1751324, []⟩,
  ⟨1751447, []⟩,
  ⟨1751570, []⟩,
  ⟨1751693, []⟩,
  ⟨1751816, []⟩,
  ⟨1751939, []⟩,
  ⟨1752062, []⟩,
  ⟨1752185, []⟩,
  ⟨1752189, []⟩,
  ⟨1752221, [(1752189, 1752221)]⟩,
  ⟨1752344, []⟩,
  ⟨1752467, []⟩,
  ⟨1752590, []⟩,
  ⟨1752713, []⟩,
  ⟨1752836, []⟩,
  ⟨1752959, []⟩,
  ⟨1753082, []⟩,
  ⟨1753205, []⟩,
  ⟨1753231, []⟩,
  ⟨1753263, [(1753231, 1753263)]⟩,
  ⟨1753386, []⟩,
  ⟨1753509, []⟩,
  ⟨1753632, []⟩,
  ⟨1753755, []⟩,
  ⟨1753878, []⟩,
  ⟨1754001, []⟩,
  ⟨1754124, []⟩,
  ⟨1754153, []⟩,
  ⟨1754185, [(1754153, 1754185)]⟩
]
private theorem W4_stepsHi_sub_ok : checkStepsGainsSubseq W4_stepsHi allCertGains = true := by decide +kernel
private theorem W4_turingHi_ok : checkTuringUpperGains Stage2PrefixW4.anchor den 1740801 (1157 + W4_band.rows.length) W4_stepsHi = true := by decide +kernel
def W4_stepsLo : List TuringStep := [
  ⟨1625108, [(1625076, 1625108)]⟩,
  ⟨1625156, []⟩,
  ⟨1625279, []⟩,
  ⟨1625402, []⟩,
  ⟨1625525, []⟩,
  ⟨1625648, []⟩,
  ⟨1625771, []⟩,
  ⟨1625894, []⟩,
  ⟨1626017, []⟩,
  ⟨1626140, []⟩,
  ⟨1626263, []⟩,
  ⟨1626295, [(1626263, 1626295)]⟩,
  ⟨1626380, []⟩,
  ⟨1626503, []⟩,
  ⟨1626626, []⟩,
  ⟨1626749, []⟩,
  ⟨1626872, []⟩,
  ⟨1626995, []⟩,
  ⟨1627118, []⟩,
  ⟨1627241, []⟩,
  ⟨1627364, []⟩,
  ⟨1627487, []⟩,
  ⟨1627519, [(1627487, 1627519)]⟩,
  ⟨1627639, []⟩,
  ⟨1627762, []⟩,
  ⟨1627885, []⟩,
  ⟨1628008, []⟩,
  ⟨1628131, []⟩,
  ⟨1628254, []⟩,
  ⟨1628377, []⟩,
  ⟨1628500, []⟩,
  ⟨1628623, []⟩,
  ⟨1628746, []⟩,
  ⟨1628869, []⟩,
  ⟨1628992, []⟩,
  ⟨1629040, [(1628992, 1629040)]⟩,
  ⟨1629092, []⟩,
  ⟨1629215, []⟩,
  ⟨1629338, []⟩,
  ⟨1629461, []⟩,
  ⟨1629509, [(1629461, 1629509)]⟩,
  ⟨1629614, []⟩,
  ⟨1629737, []⟩,
  ⟨1629860, []⟩,
  ⟨1629983, []⟩,
  ⟨1630106, []⟩,
  ⟨1630229, []⟩,
  ⟨1630352, []⟩,
  ⟨1630475, []⟩,
  ⟨1630598, []⟩,
  ⟨1630721, []⟩,
  ⟨1630844, []⟩,
  ⟨1630876, [(1630844, 1630876)]⟩,
  ⟨1630954, []⟩,
  ⟨1631077, []⟩,
  ⟨1631200, []⟩,
  ⟨1631323, []⟩,
  ⟨1631446, []⟩,
  ⟨1631569, []⟩,
  ⟨1631692, []⟩,
  ⟨1631815, []⟩,
  ⟨1631847, [(1631815, 1631847)]⟩,
  ⟨1631955, []⟩,
  ⟨1632078, []⟩,
  ⟨1632201, []⟩,
  ⟨1632324, []⟩,
  ⟨1632447, []⟩,
  ⟨1632570, []⟩,
  ⟨1632693, []⟩,
  ⟨1632725, [(1632693, 1632725)]⟩,
  ⟨1632816, []⟩,
  ⟨1632939, []⟩,
  ⟨1633062, []⟩,
  ⟨1633185, []⟩,
  ⟨1633308, []⟩,
  ⟨1633431, []⟩,
  ⟨1633554, []⟩,
  ⟨1633677, []⟩,
  ⟨1633800, []⟩,
  ⟨1633923, []⟩,
  ⟨1634046, []⟩,
  ⟨1634169, []⟩,
  ⟨1634292, []⟩,
  ⟨1634415, []⟩,
  ⟨1634538, []⟩,
  ⟨1634661, []⟩,
  ⟨1634784, []⟩,
  ⟨1634816, [(1634784, 1634816)]⟩,
  ⟨1634938, []⟩,
  ⟨1635061, []⟩,
  ⟨1635184, []⟩,
  ⟨1635307, []⟩,
  ⟨1635430, []⟩,
  ⟨1635553, []⟩,
  ⟨1635676, []⟩,
  ⟨1635799, []⟩,
  ⟨1635922, []⟩,
  ⟨1636045, []⟩,
  ⟨1636077, [(1636045, 1636077)]⟩,
  ⟨1636152, []⟩,
  ⟨1636275, []⟩,
  ⟨1636398, []⟩,
  ⟨1636521, []⟩,
  ⟨1636644, []⟩,
  ⟨1636767, []⟩,
  ⟨1636799, [(1636767, 1636799)]⟩,
  ⟨1636879, []⟩,
  ⟨1637002, []⟩,
  ⟨1637125, []⟩,
  ⟨1637248, []⟩,
  ⟨1637371, []⟩,
  ⟨1637494, []⟩,
  ⟨1637617, []⟩,
  ⟨1637740, []⟩,
  ⟨1637863, []⟩,
  ⟨1637986, []⟩,
  ⟨1638034, [(1637986, 1638034)]⟩,
  ⟨1638154, []⟩,
  ⟨1638277, []⟩,
  ⟨1638400, []⟩
]
private theorem W4_stepsLo_sub_ok : checkStepsGainsSubseq W4_stepsLo allCertGains = true := by decide +kernel
private theorem W4_turingLo_ok : checkTuringLowerGains Stage2PrefixW4.anchor den 1625076 (1600 * den) 1157 W4_stepsLo = true := by decide +kernel
theorem W4_closed :
    ValidWideZeroList 1600 1700 (W4_band.rows.map (wideBoxOfRat den)) ∧
    ZetaWindow.count (1600 : ℝ) (1700 : ℝ) = W4_band.rows.length ∧
    W4_band.Good den ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ) (([W4_band].flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (492760860 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 1700 31500000000 := by
  have hCount : ZetaWindow.count (1600 : ℝ) (1700 : ℝ) ≤ W4_band.rows.length :=
    windowCount_le_of_turingGains (lo := 1600) (hi := 1700) (den := den)
      (loStartN := 1625076) (hiUpN := 1740801) (nLo := 1157) (m := W4_band.rows.length)
      (by decide) (by omega) (by unfold den; omega)
      Stage2PrefixW4.anchor_valid Stage2PrefixW4.anchor_valid
      (fun st hst g hg => allCertGains_hasZero g (checkStepsGainsSubseq_sound W4_stepsLo_sub_ok st hst g hg))
      (fun st hst g hg => allCertGains_hasZero g (checkStepsGainsSubseq_sound W4_stepsHi_sub_ok st hst g hg))
      W4_turingLo_ok W4_turingHi_ok
  exact closedStage2Window_of_oneShot_with_band (lo := 1600) (hi := 1700) (den := den)
    (H := 31500000000) (tMaxNum := 44) (limQ30 := 492760860) (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (band := W4_band)
    (by decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44
    W4_geom_ok W4_hasZero hCount W4_band_ok W4_q30_ok 31500000000

def W5_stepsHi : List TuringStep := [
  ⟨1843209, []⟩,
  ⟨1843241, [(1843209, 1843241)]⟩,
  ⟨1843364, []⟩,
  ⟨1843487, []⟩,
  ⟨1843610, []⟩,
  ⟨1843733, []⟩,
  ⟨1843856, []⟩,
  ⟨1843979, []⟩,
  ⟨1844102, []⟩,
  ⟨1844225, []⟩,
  ⟨1844348, []⟩,
  ⟨1844471, []⟩,
  ⟨1844525, []⟩,
  ⟨1844557, [(1844525, 1844557)]⟩,
  ⟨1844680, []⟩,
  ⟨1844803, []⟩,
  ⟨1844926, []⟩,
  ⟨1845049, []⟩,
  ⟨1845172, []⟩,
  ⟨1845295, []⟩,
  ⟨1845418, []⟩,
  ⟨1845541, []⟩,
  ⟨1845573, [(1845541, 1845573)]⟩,
  ⟨1845696, []⟩,
  ⟨1845819, []⟩,
  ⟨1845942, []⟩,
  ⟨1846065, []⟩,
  ⟨1846188, []⟩,
  ⟨1846311, []⟩,
  ⟨1846434, []⟩,
  ⟨1846557, []⟩,
  ⟨1846680, []⟩,
  ⟨1846803, []⟩,
  ⟨1846926, []⟩,
  ⟨1847049, []⟩,
  ⟨1847072, []⟩,
  ⟨1847104, [(1847072, 1847104)]⟩,
  ⟨1847227, []⟩,
  ⟨1847350, []⟩,
  ⟨1847473, []⟩,
  ⟨1847596, []⟩,
  ⟨1847719, []⟩,
  ⟨1847842, []⟩,
  ⟨1847965, []⟩,
  ⟨1848088, []⟩,
  ⟨1848206, []⟩,
  ⟨1848238, [(1848206, 1848238)]⟩,
  ⟨1848361, []⟩,
  ⟨1848484, []⟩,
  ⟨1848607, []⟩,
  ⟨1848730, []⟩,
  ⟨1848853, []⟩,
  ⟨1848976, []⟩,
  ⟨1849099, []⟩,
  ⟨1849222, []⟩,
  ⟨1849345, []⟩,
  ⟨1849468, []⟩,
  ⟨1849591, []⟩,
  ⟨1849617, []⟩,
  ⟨1849665, [(1849617, 1849665)]⟩,
  ⟨1849788, []⟩,
  ⟨1849911, []⟩,
  ⟨1849912, []⟩,
  ⟨1849960, [(1849912, 1849960)]⟩,
  ⟨1850083, []⟩,
  ⟨1850206, []⟩,
  ⟨1850329, []⟩,
  ⟨1850452, []⟩,
  ⟨1850575, []⟩,
  ⟨1850698, []⟩,
  ⟨1850821, []⟩,
  ⟨1850944, []⟩,
  ⟨1851067, []⟩,
  ⟨1851190, []⟩,
  ⟨1851313, []⟩,
  ⟨1851436, []⟩,
  ⟨1851559, []⟩,
  ⟨1851682, []⟩,
  ⟨1851805, []⟩,
  ⟨1851928, []⟩,
  ⟨1852051, []⟩,
  ⟨1852100, []⟩,
  ⟨1852148, [(1852100, 1852148)]⟩,
  ⟨1852271, []⟩,
  ⟨1852394, []⟩,
  ⟨1852514, []⟩,
  ⟨1852562, [(1852514, 1852562)]⟩,
  ⟨1852685, []⟩,
  ⟨1852808, []⟩,
  ⟨1852931, []⟩,
  ⟨1853054, []⟩,
  ⟨1853177, []⟩,
  ⟨1853300, []⟩,
  ⟨1853423, []⟩,
  ⟨1853536, []⟩,
  ⟨1853568, [(1853536, 1853568)]⟩,
  ⟨1853691, []⟩,
  ⟨1853814, []⟩,
  ⟨1853937, []⟩,
  ⟨1854060, []⟩,
  ⟨1854183, []⟩,
  ⟨1854306, []⟩,
  ⟨1854319, []⟩,
  ⟨1854351, [(1854319, 1854351)]⟩,
  ⟨1854474, []⟩,
  ⟨1854597, []⟩,
  ⟨1854720, []⟩,
  ⟨1854843, []⟩,
  ⟨1854966, []⟩,
  ⟨1855089, []⟩,
  ⟨1855212, []⟩,
  ⟨1855335, []⟩,
  ⟨1855458, []⟩,
  ⟨1855581, []⟩,
  ⟨1855704, []⟩,
  ⟨1855827, []⟩,
  ⟨1855902, []⟩,
  ⟨1855934, [(1855902, 1855934)]⟩
]
private theorem W5_stepsHi_sub_ok : checkStepsGainsSubseq W5_stepsHi allCertGains = true := by decide +kernel
private theorem W5_turingHi_ok : checkTuringUpperGains Stage2PrefixW5.anchor den 1843201 (1246 + W5_band.rows.length) W5_stepsHi = true := by decide +kernel
def W5_stepsLo : List TuringStep := [
  ⟨1726911, [(1726879, 1726911)]⟩,
  ⟨1726979, []⟩,
  ⟨1727102, []⟩,
  ⟨1727225, []⟩,
  ⟨1727348, []⟩,
  ⟨1727471, []⟩,
  ⟨1727594, []⟩,
  ⟨1727717, []⟩,
  ⟨1727840, []⟩,
  ⟨1727963, []⟩,
  ⟨1728086, []⟩,
  ⟨1728209, []⟩,
  ⟨1728332, []⟩,
  ⟨1728455, []⟩,
  ⟨1728578, []⟩,
  ⟨1728610, [(1728578, 1728610)]⟩,
  ⟨1728714, []⟩,
  ⟨1728837, []⟩,
  ⟨1728960, []⟩,
  ⟨1729083, []⟩,
  ⟨1729206, []⟩,
  ⟨1729329, []⟩,
  ⟨1729452, []⟩,
  ⟨1729484, [(1729452, 1729484)]⟩,
  ⟨1729502, []⟩,
  ⟨1729625, []⟩,
  ⟨1729748, []⟩,
  ⟨1729871, []⟩,
  ⟨1729994, []⟩,
  ⟨1730117, []⟩,
  ⟨1730240, []⟩,
  ⟨1730272, [(1730240, 1730272)]⟩,
  ⟨1730383, []⟩,
  ⟨1730506, []⟩,
  ⟨1730629, []⟩,
  ⟨1730752, []⟩,
  ⟨1730875, []⟩,
  ⟨1730998, []⟩,
  ⟨1731121, []⟩,
  ⟨1731244, []⟩,
  ⟨1731367, []⟩,
  ⟨1731490, []⟩,
  ⟨1731613, []⟩,
  ⟨1731661, [(1731613, 1731661)]⟩,
  ⟨1731727, []⟩,
  ⟨1731850, []⟩,
  ⟨1731973, []⟩,
  ⟨1732096, []⟩,
  ⟨1732128, [(1732096, 1732128)]⟩,
  ⟨1732194, []⟩,
  ⟨1732317, []⟩,
  ⟨1732440, []⟩,
  ⟨1732563, []⟩,
  ⟨1732686, []⟩,
  ⟨1732809, []⟩,
  ⟨1732932, []⟩,
  ⟨1733055, []⟩,
  ⟨1733178, []⟩,
  ⟨1733301, []⟩,
  ⟨1733424, []⟩,
  ⟨1733547, []⟩,
  ⟨1733670, []⟩,
  ⟨1733702, [(1733670, 1733702)]⟩,
  ⟨1733797, []⟩,
  ⟨1733920, []⟩,
  ⟨1734043, []⟩,
  ⟨1734166, []⟩,
  ⟨1734289, []⟩,
  ⟨1734412, []⟩,
  ⟨1734535, []⟩,
  ⟨1734658, []⟩,
  ⟨1734690, [(1734658, 1734690)]⟩,
  ⟨1734795, []⟩,
  ⟨1734918, []⟩,
  ⟨1735041, []⟩,
  ⟨1735164, []⟩,
  ⟨1735287, []⟩,
  ⟨1735410, []⟩,
  ⟨1735533, []⟩,
  ⟨1735656, []⟩,
  ⟨1735779, []⟩,
  ⟨1735902, []⟩,
  ⟨1736025, []⟩,
  ⟨1736148, []⟩,
  ⟨1736271, []⟩,
  ⟨1736394, []⟩,
  ⟨1736517, []⟩,
  ⟨1736549, [(1736517, 1736549)]⟩,
  ⟨1736621, []⟩,
  ⟨1736744, []⟩,
  ⟨1736867, []⟩,
  ⟨1736990, []⟩,
  ⟨1737113, []⟩,
  ⟨1737236, []⟩,
  ⟨1737359, []⟩,
  ⟨1737391, [(1737359, 1737391)]⟩,
  ⟨1737448, []⟩,
  ⟨1737571, []⟩,
  ⟨1737694, []⟩,
  ⟨1737817, []⟩,
  ⟨1737940, []⟩,
  ⟨1738063, []⟩,
  ⟨1738095, [(1738063, 1738095)]⟩,
  ⟨1738150, []⟩,
  ⟨1738273, []⟩,
  ⟨1738396, []⟩,
  ⟨1738519, []⟩,
  ⟨1738642, []⟩,
  ⟨1738765, []⟩,
  ⟨1738888, []⟩,
  ⟨1739011, []⟩,
  ⟨1739134, []⟩,
  ⟨1739257, []⟩,
  ⟨1739380, []⟩,
  ⟨1739503, []⟩,
  ⟨1739626, []⟩,
  ⟨1739749, []⟩,
  ⟨1739872, []⟩,
  ⟨1739995, []⟩,
  ⟨1740027, [(1739995, 1740027)]⟩,
  ⟨1740135, []⟩,
  ⟨1740258, []⟩,
  ⟨1740381, []⟩,
  ⟨1740504, []⟩,
  ⟨1740627, []⟩,
  ⟨1740750, []⟩,
  ⟨1740782, [(1740750, 1740782)]⟩,
  ⟨1740800, []⟩
]
private theorem W5_stepsLo_sub_ok : checkStepsGainsSubseq W5_stepsLo allCertGains = true := by decide +kernel
private theorem W5_turingLo_ok : checkTuringLowerGains Stage2PrefixW5.anchor den 1726879 (1700 * den) 1246 W5_stepsLo = true := by decide +kernel
theorem W5_closed :
    ValidWideZeroList 1700 1800 (W5_band.rows.map (wideBoxOfRat den)) ∧
    ZetaWindow.count (1700 : ℝ) (1800 : ℝ) = W5_band.rows.length ∧
    W5_band.Good den ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ) (([W5_band].flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (309182770 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 1800 31500000000 := by
  have hCount : ZetaWindow.count (1700 : ℝ) (1800 : ℝ) ≤ W5_band.rows.length :=
    windowCount_le_of_turingGains (lo := 1700) (hi := 1800) (den := den)
      (loStartN := 1726879) (hiUpN := 1843201) (nLo := 1246) (m := W5_band.rows.length)
      (by decide) (by omega) (by unfold den; omega)
      Stage2PrefixW5.anchor_valid Stage2PrefixW5.anchor_valid
      (fun st hst g hg => allCertGains_hasZero g (checkStepsGainsSubseq_sound W5_stepsLo_sub_ok st hst g hg))
      (fun st hst g hg => allCertGains_hasZero g (checkStepsGainsSubseq_sound W5_stepsHi_sub_ok st hst g hg))
      W5_turingLo_ok W5_turingHi_ok
  exact closedStage2Window_of_oneShot_with_band (lo := 1700) (hi := 1800) (den := den)
    (H := 31500000000) (tMaxNum := 44) (limQ30 := 309182770) (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (band := W5_band)
    (by decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44
    W5_geom_ok W5_hasZero hCount W5_band_ok W5_q30_ok 31500000000

def W6_stepsHi : List TuringStep := [
  ⟨1945654, [(1945601, 1945654)]⟩,
  ⟨1945777, []⟩,
  ⟨1945900, []⟩,
  ⟨1946023, []⟩,
  ⟨1946146, []⟩,
  ⟨1946170, []⟩,
  ⟨1946202, [(1946170, 1946202)]⟩,
  ⟨1946325, []⟩,
  ⟨1946448, []⟩,
  ⟨1946571, []⟩,
  ⟨1946694, []⟩,
  ⟨1946817, []⟩,
  ⟨1946940, []⟩,
  ⟨1947063, []⟩,
  ⟨1947186, []⟩,
  ⟨1947309, []⟩,
  ⟨1947432, []⟩,
  ⟨1947521, []⟩,
  ⟨1947553, [(1947521, 1947553)]⟩,
  ⟨1947676, []⟩,
  ⟨1947799, []⟩,
  ⟨1947922, []⟩,
  ⟨1948045, []⟩,
  ⟨1948168, []⟩,
  ⟨1948291, []⟩,
  ⟨1948414, []⟩,
  ⟨1948456, []⟩,
  ⟨1948488, [(1948456, 1948488)]⟩,
  ⟨1948611, []⟩,
  ⟨1948734, []⟩,
  ⟨1948857, []⟩,
  ⟨1948980, []⟩,
  ⟨1949103, []⟩,
  ⟨1949226, []⟩,
  ⟨1949349, []⟩,
  ⟨1949472, []⟩,
  ⟨1949595, []⟩,
  ⟨1949718, []⟩,
  ⟨1949771, []⟩,
  ⟨1949803, [(1949771, 1949803)]⟩,
  ⟨1949926, []⟩,
  ⟨1950049, []⟩,
  ⟨1950172, []⟩,
  ⟨1950295, []⟩,
  ⟨1950418, []⟩,
  ⟨1950541, []⟩,
  ⟨1950664, []⟩,
  ⟨1950787, []⟩,
  ⟨1950910, []⟩,
  ⟨1951033, []⟩,
  ⟨1951156, []⟩,
  ⟨1951279, []⟩,
  ⟨1951402, []⟩,
  ⟨1951525, []⟩,
  ⟨1951648, []⟩,
  ⟨1951771, []⟩,
  ⟨1951833, []⟩,
  ⟨1951865, [(1951833, 1951865)]⟩,
  ⟨1951988, []⟩,
  ⟨1952111, []⟩,
  ⟨1952234, []⟩,
  ⟨1952332, []⟩,
  ⟨1952380, [(1952332, 1952380)]⟩,
  ⟨1952503, []⟩,
  ⟨1952626, []⟩,
  ⟨1952749, []⟩,
  ⟨1952872, []⟩,
  ⟨1952995, []⟩,
  ⟨1953093, []⟩,
  ⟨1953125, [(1953093, 1953125)]⟩,
  ⟨1953248, []⟩,
  ⟨1953371, []⟩,
  ⟨1953494, []⟩,
  ⟨1953617, []⟩,
  ⟨1953740, []⟩,
  ⟨1953863, []⟩,
  ⟨1953986, []⟩,
  ⟨1954109, []⟩,
  ⟨1954219, []⟩,
  ⟨1954251, [(1954219, 1954251)]⟩,
  ⟨1954374, []⟩,
  ⟨1954497, []⟩,
  ⟨1954620, []⟩,
  ⟨1954743, []⟩,
  ⟨1954866, []⟩,
  ⟨1954989, []⟩,
  ⟨1955112, []⟩,
  ⟨1955235, []⟩,
  ⟨1955277, []⟩,
  ⟨1955309, [(1955277, 1955309)]⟩,
  ⟨1955432, []⟩,
  ⟨1955555, []⟩,
  ⟨1955678, []⟩,
  ⟨1955801, []⟩,
  ⟨1955924, []⟩,
  ⟨1956047, []⟩,
  ⟨1956170, []⟩,
  ⟨1956293, []⟩,
  ⟨1956416, []⟩,
  ⟨1956539, []⟩,
  ⟨1956575, []⟩,
  ⟨1956607, [(1956575, 1956607)]⟩,
  ⟨1956730, []⟩,
  ⟨1956853, []⟩,
  ⟨1956976, []⟩,
  ⟨1957099, []⟩,
  ⟨1957222, []⟩,
  ⟨1957345, []⟩,
  ⟨1957468, []⟩,
  ⟨1957570, []⟩,
  ⟨1957602, [(1957570, 1957602)]⟩,
  ⟨1957725, []⟩,
  ⟨1957848, []⟩,
  ⟨1957971, []⟩,
  ⟨1958094, []⟩,
  ⟨1958217, []⟩,
  ⟨1958340, []⟩,
  ⟨1958463, []⟩,
  ⟨1958586, []⟩,
  ⟨1958709, []⟩,
  ⟨1958832, []⟩,
  ⟨1958955, []⟩,
  ⟨1959078, []⟩,
  ⟨1959083, []⟩,
  ⟨1959115, [(1959083, 1959115)]⟩
]
private theorem W6_stepsHi_sub_ok : checkStepsGainsSubseq W6_stepsHi allCertGains = true := by decide +kernel
private theorem W6_turingHi_ok : checkTuringUpperGains Stage2PrefixW6.anchor den 1945601 (1335 + W6_band.rows.length) W6_stepsHi = true := by decide +kernel
def W6_stepsLo : List TuringStep := [
  ⟨1829954, [(1829922, 1829954)]⟩,
  ⟨1830009, []⟩,
  ⟨1830132, []⟩,
  ⟨1830255, []⟩,
  ⟨1830378, []⟩,
  ⟨1830501, []⟩,
  ⟨1830624, []⟩,
  ⟨1830747, []⟩,
  ⟨1830870, []⟩,
  ⟨1830993, []⟩,
  ⟨1831116, []⟩,
  ⟨1831148, [(1831116, 1831148)]⟩,
  ⟨1831184, []⟩,
  ⟨1831307, []⟩,
  ⟨1831430, []⟩,
  ⟨1831553, []⟩,
  ⟨1831676, []⟩,
  ⟨1831799, []⟩,
  ⟨1831922, []⟩,
  ⟨1832045, []⟩,
  ⟨1832168, []⟩,
  ⟨1832200, [(1832168, 1832200)]⟩,
  ⟨1832297, []⟩,
  ⟨1832420, []⟩,
  ⟨1832543, []⟩,
  ⟨1832666, []⟩,
  ⟨1832789, []⟩,
  ⟨1832912, []⟩,
  ⟨1833035, []⟩,
  ⟨1833158, []⟩,
  ⟨1833281, []⟩,
  ⟨1833404, []⟩,
  ⟨1833436, [(1833404, 1833436)]⟩,
  ⟨1833491, []⟩,
  ⟨1833614, []⟩,
  ⟨1833737, []⟩,
  ⟨1833860, []⟩,
  ⟨1833983, []⟩,
  ⟨1834106, []⟩,
  ⟨1834229, []⟩,
  ⟨1834261, [(1834229, 1834261)]⟩,
  ⟨1834270, []⟩,
  ⟨1834393, []⟩,
  ⟨1834516, []⟩,
  ⟨1834639, []⟩,
  ⟨1834762, []⟩,
  ⟨1834885, []⟩,
  ⟨1835008, []⟩,
  ⟨1835131, []⟩,
  ⟨1835254, []⟩,
  ⟨1835377, []⟩,
  ⟨1835500, []⟩,
  ⟨1835623, []⟩,
  ⟨1835655, [(1835623, 1835655)]⟩,
  ⟨1835693, []⟩,
  ⟨1835816, []⟩,
  ⟨1835939, []⟩,
  ⟨1836062, []⟩,
  ⟨1836185, []⟩,
  ⟨1836308, []⟩,
  ⟨1836431, []⟩,
  ⟨1836554, []⟩,
  ⟨1836586, [(1836554, 1836586)]⟩,
  ⟨1836608, []⟩,
  ⟨1836731, []⟩,
  ⟨1836854, []⟩,
  ⟨1836977, []⟩,
  ⟨1837100, []⟩,
  ⟨1837223, []⟩,
  ⟨1837255, [(1837223, 1837255)]⟩,
  ⟨1837350, []⟩,
  ⟨1837473, []⟩,
  ⟨1837596, []⟩,
  ⟨1837719, []⟩,
  ⟨1837842, []⟩,
  ⟨1837965, []⟩,
  ⟨1838088, []⟩,
  ⟨1838211, []⟩,
  ⟨1838334, []⟩,
  ⟨1838457, []⟩,
  ⟨1838580, []⟩,
  ⟨1838703, []⟩,
  ⟨1838826, []⟩,
  ⟨1838949, []⟩,
  ⟨1839072, []⟩,
  ⟨1839195, []⟩,
  ⟨1839318, []⟩,
  ⟨1839441, []⟩,
  ⟨1839564, []⟩,
  ⟨1839596, [(1839564, 1839596)]⟩,
  ⟨1839636, []⟩,
  ⟨1839759, []⟩,
  ⟨1839882, []⟩,
  ⟨1840005, []⟩,
  ⟨1840128, []⟩,
  ⟨1840251, []⟩,
  ⟨1840374, []⟩,
  ⟨1840497, []⟩,
  ⟨1840529, [(1840497, 1840529)]⟩,
  ⟨1840549, []⟩,
  ⟨1840672, []⟩,
  ⟨1840795, []⟩,
  ⟨1840918, []⟩,
  ⟨1841041, []⟩,
  ⟨1841164, []⟩,
  ⟨1841287, []⟩,
  ⟨1841319, [(1841287, 1841319)]⟩,
  ⟨1841413, []⟩,
  ⟨1841536, []⟩,
  ⟨1841659, []⟩,
  ⟨1841782, []⟩,
  ⟨1841905, []⟩,
  ⟨1842028, []⟩,
  ⟨1842151, []⟩,
  ⟨1842274, []⟩,
  ⟨1842397, []⟩,
  ⟨1842429, [(1842397, 1842429)]⟩,
  ⟨1842462, []⟩,
  ⟨1842585, []⟩,
  ⟨1842708, []⟩,
  ⟨1842831, []⟩,
  ⟨1842954, []⟩,
  ⟨1843077, []⟩,
  ⟨1843200, []⟩
]
private theorem W6_stepsLo_sub_ok : checkStepsGainsSubseq W6_stepsLo allCertGains = true := by decide +kernel
private theorem W6_turingLo_ok : checkTuringLowerGains Stage2PrefixW6.anchor den 1829922 (1800 * den) 1335 W6_stepsLo = true := by decide +kernel
theorem W6_closed :
    ValidWideZeroList 1800 1900 (W6_band.rows.map (wideBoxOfRat den)) ∧
    ZetaWindow.count (1800 : ℝ) (1900 : ℝ) = W6_band.rows.length ∧
    W6_band.Good den ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ) (([W6_band].flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (442929715 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 1900 31500000000 := by
  have hCount : ZetaWindow.count (1800 : ℝ) (1900 : ℝ) ≤ W6_band.rows.length :=
    windowCount_le_of_turingGains (lo := 1800) (hi := 1900) (den := den)
      (loStartN := 1829922) (hiUpN := 1945601) (nLo := 1335) (m := W6_band.rows.length)
      (by decide) (by omega) (by unfold den; omega)
      Stage2PrefixW6.anchor_valid Stage2PrefixW6.anchor_valid
      (fun st hst g hg => allCertGains_hasZero g (checkStepsGainsSubseq_sound W6_stepsLo_sub_ok st hst g hg))
      (fun st hst g hg => allCertGains_hasZero g (checkStepsGainsSubseq_sound W6_stepsHi_sub_ok st hst g hg))
      W6_turingLo_ok W6_turingHi_ok
  exact closedStage2Window_of_oneShot_with_band (lo := 1800) (hi := 1900) (den := den)
    (H := 31500000000) (tMaxNum := 44) (limQ30 := 442929715) (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (band := W6_band)
    (by decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44
    W6_geom_ok W6_hasZero hCount W6_band_ok W6_q30_ok 31500000000

def W7_stepsHi : List TuringStep := [
  ⟨2048124, []⟩,
  ⟨2048247, []⟩,
  ⟨2048370, []⟩,
  ⟨2048429, []⟩,
  ⟨2048461, [(2048429, 2048461)]⟩,
  ⟨2048584, []⟩,
  ⟨2048707, []⟩,
  ⟨2048830, []⟩,
  ⟨2048936, []⟩,
  ⟨2048968, [(2048936, 2048968)]⟩,
  ⟨2049091, []⟩,
  ⟨2049214, []⟩,
  ⟨2049337, []⟩,
  ⟨2049460, []⟩,
  ⟨2049583, []⟩,
  ⟨2049706, []⟩,
  ⟨2049829, []⟩,
  ⟨2049952, []⟩,
  ⟨2050075, []⟩,
  ⟨2050198, []⟩,
  ⟨2050321, []⟩,
  ⟨2050444, []⟩,
  ⟨2050567, []⟩,
  ⟨2050690, []⟩,
  ⟨2050813, []⟩,
  ⟨2050936, []⟩,
  ⟨2050950, []⟩,
  ⟨2050982, [(2050950, 2050982)]⟩,
  ⟨2051105, []⟩,
  ⟨2051228, []⟩,
  ⟨2051351, []⟩,
  ⟨2051474, []⟩,
  ⟨2051597, []⟩,
  ⟨2051720, []⟩,
  ⟨2051843, []⟩,
  ⟨2051966, []⟩,
  ⟨2052089, []⟩,
  ⟨2052212, []⟩,
  ⟨2052223, []⟩,
  ⟨2052255, [(2052223, 2052255)]⟩,
  ⟨2052378, []⟩,
  ⟨2052501, []⟩,
  ⟨2052624, []⟩,
  ⟨2052747, []⟩,
  ⟨2052870, []⟩,
  ⟨2052993, []⟩,
  ⟨2053116, []⟩,
  ⟨2053184, []⟩,
  ⟨2053216, [(2053184, 2053216)]⟩,
  ⟨2053339, []⟩,
  ⟨2053462, []⟩,
  ⟨2053585, []⟩,
  ⟨2053708, []⟩,
  ⟨2053831, []⟩,
  ⟨2053954, []⟩,
  ⟨2054027, []⟩,
  ⟨2054059, [(2054027, 2054059)]⟩,
  ⟨2054182, []⟩,
  ⟨2054305, []⟩,
  ⟨2054428, []⟩,
  ⟨2054551, []⟩,
  ⟨2054674, []⟩,
  ⟨2054797, []⟩,
  ⟨2054920, []⟩,
  ⟨2055043, []⟩,
  ⟨2055166, []⟩,
  ⟨2055280, []⟩,
  ⟨2055312, [(2055280, 2055312)]⟩,
  ⟨2055435, []⟩,
  ⟨2055558, []⟩,
  ⟨2055681, []⟩,
  ⟨2055804, []⟩,
  ⟨2055927, []⟩,
  ⟨2056050, []⟩,
  ⟨2056173, []⟩,
  ⟨2056296, []⟩,
  ⟨2056419, []⟩,
  ⟨2056542, []⟩,
  ⟨2056604, []⟩,
  ⟨2056636, [(2056604, 2056636)]⟩,
  ⟨2056759, []⟩,
  ⟨2056882, []⟩,
  ⟨2057005, []⟩,
  ⟨2057128, []⟩,
  ⟨2057251, []⟩,
  ⟨2057374, []⟩,
  ⟨2057381, []⟩,
  ⟨2057413, [(2057381, 2057413)]⟩,
  ⟨2057536, []⟩,
  ⟨2057659, []⟩,
  ⟨2057782, []⟩,
  ⟨2057905, []⟩,
  ⟨2058028, []⟩,
  ⟨2058151, []⟩,
  ⟨2058274, []⟩,
  ⟨2058381, []⟩,
  ⟨2058413, [(2058381, 2058413)]⟩,
  ⟨2058536, []⟩,
  ⟨2058659, []⟩,
  ⟨2058782, []⟩,
  ⟨2058905, []⟩,
  ⟨2059028, []⟩,
  ⟨2059151, []⟩,
  ⟨2059269, []⟩,
  ⟨2059301, [(2059269, 2059301)]⟩,
  ⟨2059424, []⟩,
  ⟨2059547, []⟩,
  ⟨2059670, []⟩,
  ⟨2059793, []⟩,
  ⟨2059916, []⟩,
  ⟨2060039, []⟩,
  ⟨2060162, []⟩,
  ⟨2060285, []⟩,
  ⟨2060408, []⟩,
  ⟨2060531, []⟩,
  ⟨2060654, []⟩,
  ⟨2060777, []⟩,
  ⟨2060824, []⟩,
  ⟨2060856, [(2060824, 2060856)]⟩
]
private theorem W7_stepsHi_sub_ok : checkStepsGainsSubseq W7_stepsHi allCertGains = true := by decide +kernel
private theorem W7_turingHi_ok : checkTuringUpperGains Stage2PrefixW7.anchor den 2048001 (1425 + W7_band.rows.length) W7_stepsHi = true := by decide +kernel
def W7_stepsLo : List TuringStep := [
  ⟨1932359, [(1932327, 1932359)]⟩,
  ⟨1932362, []⟩,
  ⟨1932485, []⟩,
  ⟨1932608, []⟩,
  ⟨1932731, []⟩,
  ⟨1932854, []⟩,
  ⟨1932977, []⟩,
  ⟨1933100, []⟩,
  ⟨1933132, [(1933100, 1933132)]⟩,
  ⟨1933150, []⟩,
  ⟨1933273, []⟩,
  ⟨1933396, []⟩,
  ⟨1933519, []⟩,
  ⟨1933642, []⟩,
  ⟨1933765, []⟩,
  ⟨1933888, []⟩,
  ⟨1934011, []⟩,
  ⟨1934134, []⟩,
  ⟨1934257, []⟩,
  ⟨1934289, [(1934257, 1934289)]⟩,
  ⟨1934315, []⟩,
  ⟨1934438, []⟩,
  ⟨1934561, []⟩,
  ⟨1934684, []⟩,
  ⟨1934807, []⟩,
  ⟨1934930, []⟩,
  ⟨1935053, []⟩,
  ⟨1935176, []⟩,
  ⟨1935299, []⟩,
  ⟨1935422, []⟩,
  ⟨1935545, []⟩,
  ⟨1935668, []⟩,
  ⟨1935764, [(1935668, 1935764)]⟩,
  ⟨1935816, []⟩,
  ⟨1935939, []⟩,
  ⟨1936035, [(1935939, 1936035)]⟩,
  ⟨1936079, []⟩,
  ⟨1936202, []⟩,
  ⟨1936325, []⟩,
  ⟨1936448, []⟩,
  ⟨1936571, []⟩,
  ⟨1936694, []⟩,
  ⟨1936817, []⟩,
  ⟨1936940, []⟩,
  ⟨1937063, []⟩,
  ⟨1937095, [(1937063, 1937095)]⟩,
  ⟨1937174, []⟩,
  ⟨1937297, []⟩,
  ⟨1937420, []⟩,
  ⟨1937543, []⟩,
  ⟨1937666, []⟩,
  ⟨1937789, []⟩,
  ⟨1937912, []⟩,
  ⟨1938035, []⟩,
  ⟨1938158, []⟩,
  ⟨1938281, []⟩,
  ⟨1938313, [(1938281, 1938313)]⟩,
  ⟨1938413, []⟩,
  ⟨1938536, []⟩,
  ⟨1938659, []⟩,
  ⟨1938782, []⟩,
  ⟨1938905, []⟩,
  ⟨1939028, []⟩,
  ⟨1939151, []⟩,
  ⟨1939274, []⟩,
  ⟨1939397, []⟩,
  ⟨1939520, []⟩,
  ⟨1939643, []⟩,
  ⟨1939766, []⟩,
  ⟨1939889, []⟩,
  ⟨1940012, []⟩,
  ⟨1940044, [(1940012, 1940044)]⟩,
  ⟨1940071, []⟩,
  ⟨1940194, []⟩,
  ⟨1940317, []⟩,
  ⟨1940440, []⟩,
  ⟨1940563, []⟩,
  ⟨1940686, []⟩,
  ⟨1940809, []⟩,
  ⟨1940932, []⟩,
  ⟨1941055, []⟩,
  ⟨1941178, []⟩,
  ⟨1941210, [(1941178, 1941210)]⟩,
  ⟨1941227, []⟩,
  ⟨1941350, []⟩,
  ⟨1941473, []⟩,
  ⟨1941596, []⟩,
  ⟨1941719, []⟩,
  ⟨1941842, []⟩,
  ⟨1941965, []⟩,
  ⟨1942088, []⟩,
  ⟨1942120, [(1942088, 1942120)]⟩,
  ⟨1942177, []⟩,
  ⟨1942300, []⟩,
  ⟨1942423, []⟩,
  ⟨1942546, []⟩,
  ⟨1942669, []⟩,
  ⟨1942792, []⟩,
  ⟨1942915, []⟩,
  ⟨1943038, []⟩,
  ⟨1943070, [(1943038, 1943070)]⟩,
  ⟨1943155, []⟩,
  ⟨1943278, []⟩,
  ⟨1943401, []⟩,
  ⟨1943524, []⟩,
  ⟨1943647, []⟩,
  ⟨1943770, []⟩,
  ⟨1943893, []⟩,
  ⟨1944016, []⟩,
  ⟨1944139, []⟩,
  ⟨1944262, []⟩,
  ⟨1944385, []⟩,
  ⟨1944417, [(1944385, 1944417)]⟩,
  ⟨1944493, []⟩,
  ⟨1944616, []⟩,
  ⟨1944739, []⟩,
  ⟨1944862, []⟩,
  ⟨1944985, []⟩,
  ⟨1945108, []⟩,
  ⟨1945231, []⟩,
  ⟨1945354, []⟩,
  ⟨1945477, []⟩,
  ⟨1945600, []⟩
]
private theorem W7_stepsLo_sub_ok : checkStepsGainsSubseq W7_stepsLo allCertGains = true := by decide +kernel
private theorem W7_turingLo_ok : checkTuringLowerGains Stage2PrefixW7.anchor den 1932327 (1900 * den) 1425 W7_stepsLo = true := by decide +kernel
theorem W7_closed :
    ValidWideZeroList 1900 2000 (W7_band.rows.map (wideBoxOfRat den)) ∧
    ZetaWindow.count (1900 : ℝ) (2000 : ℝ) = W7_band.rows.length ∧
    W7_band.Good den ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ) (([W7_band].flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (428941892 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 2000 31500000000 := by
  have hCount : ZetaWindow.count (1900 : ℝ) (2000 : ℝ) ≤ W7_band.rows.length :=
    windowCount_le_of_turingGains (lo := 1900) (hi := 2000) (den := den)
      (loStartN := 1932327) (hiUpN := 2048001) (nLo := 1425) (m := W7_band.rows.length)
      (by decide) (by omega) (by unfold den; omega)
      Stage2PrefixW7.anchor_valid Stage2PrefixW7.anchor_valid
      (fun st hst g hg => allCertGains_hasZero g (checkStepsGainsSubseq_sound W7_stepsLo_sub_ok st hst g hg))
      (fun st hst g hg => allCertGains_hasZero g (checkStepsGainsSubseq_sound W7_stepsHi_sub_ok st hst g hg))
      W7_turingLo_ok W7_turingHi_ok
  exact closedStage2Window_of_oneShot_with_band (lo := 1900) (hi := 2000) (den := den)
    (H := 31500000000) (tMaxNum := 44) (limQ30 := 428941892) (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (band := W7_band)
    (by decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44
    W7_geom_ok W7_hasZero hCount W7_band_ok W7_q30_ok 31500000000

private theorem seam1_1_ok : (([W0_band]).flatMap MidErrBand.rows).all (fun p => Nat.ble p.2 (1300 * den)) = true := by decide +kernel
private theorem seam2_1_ok : (([W1_band]).flatMap MidErrBand.rows).all (fun p => Nat.blt (1300 * den) p.1) = true := by decide +kernel
private theorem mid_1_ok : checkGVMidErrWeightedRatQ30 31500000000 44 den 1135128941 (([W0_band] ++ [W1_band]).map MidErrBand.virtualBox) = true := by decide +kernel

theorem chain_1210_1400 :
    ValidWideZeroList 1210 1400 ((([W0_band] ++ [W1_band]).flatMap MidErrBand.rows).map (wideBoxOfRat den)) ∧
    ZetaWindow.count (1210 : ℝ) (1400 : ℝ) = (([W0_band] ++ [W1_band]).flatMap MidErrBand.rows).length ∧
    (∀ b ∈ [W0_band] ++ [W1_band], b.Good den) ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ) ((([W0_band] ++ [W1_band]).flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (1135128941 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 1400 31500000000 :=
  closedTopWindow_append (lo := 1210) (mid := 1300) (hi := 1400) (den := den)
    (H := 31500000000) (tMaxNum := 44) (limQ30 := 1135128941) (tailHeight := 31500000000)
    (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (bs1 := [W0_band]) (bs2 := [W1_band])
    (by decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44 (by omega) (by omega)
    (by simpa using W0_closed.1) (by simpa using W1_closed.1)
    (by simpa using W0_closed.2.1) (by simpa using W1_closed.2.1)
    (fun b hb => by simpa [List.mem_singleton.mp hb] using W0_closed.2.2.1)
    (fun b hb => by simpa [List.mem_singleton.mp hb] using W1_closed.2.2.1)
    seam1_1_ok seam2_1_ok mid_1_ok

private theorem seam1_2_ok : (([W0_band] ++ [W1_band]).flatMap MidErrBand.rows).all (fun p => Nat.ble p.2 (1400 * den)) = true := by decide +kernel
private theorem seam2_2_ok : (([W2_band]).flatMap MidErrBand.rows).all (fun p => Nat.blt (1400 * den) p.1) = true := by decide +kernel
private theorem mid_2_ok : checkGVMidErrWeightedRatQ30 31500000000 44 den 1679303653 (([W0_band] ++ [W1_band] ++ [W2_band]).map MidErrBand.virtualBox) = true := by decide +kernel

theorem chain_1210_1500 :
    ValidWideZeroList 1210 1500 ((([W0_band] ++ [W1_band] ++ [W2_band]).flatMap MidErrBand.rows).map (wideBoxOfRat den)) ∧
    ZetaWindow.count (1210 : ℝ) (1500 : ℝ) = (([W0_band] ++ [W1_band] ++ [W2_band]).flatMap MidErrBand.rows).length ∧
    (∀ b ∈ [W0_band] ++ [W1_band] ++ [W2_band], b.Good den) ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ) ((([W0_band] ++ [W1_band] ++ [W2_band]).flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (1679303653 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 1500 31500000000 :=
  closedTopWindow_append (lo := 1210) (mid := 1400) (hi := 1500) (den := den)
    (H := 31500000000) (tMaxNum := 44) (limQ30 := 1679303653) (tailHeight := 31500000000)
    (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (bs1 := [W0_band] ++ [W1_band]) (bs2 := [W2_band])
    (by decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44 (by omega) (by omega)
    chain_1210_1400.1 (by simpa using W2_closed.1)
    chain_1210_1400.2.1 (by simpa using W2_closed.2.1)
    chain_1210_1400.2.2.1
    (fun b hb => by simpa [List.mem_singleton.mp hb] using W2_closed.2.2.1)
    seam1_2_ok seam2_2_ok mid_2_ok

private theorem seam1_3_ok : (([W0_band] ++ [W1_band] ++ [W2_band]).flatMap MidErrBand.rows).all (fun p => Nat.ble p.2 (1500 * den)) = true := by decide +kernel
private theorem seam2_3_ok : (([W3_band]).flatMap MidErrBand.rows).all (fun p => Nat.blt (1500 * den) p.1) = true := by decide +kernel
private theorem mid_3_ok : checkGVMidErrWeightedRatQ30 31500000000 44 den 2025774866 (([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band]).map MidErrBand.virtualBox) = true := by decide +kernel

theorem chain_1210_1600 :
    ValidWideZeroList 1210 1600 ((([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band]).flatMap MidErrBand.rows).map (wideBoxOfRat den)) ∧
    ZetaWindow.count (1210 : ℝ) (1600 : ℝ) = (([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band]).flatMap MidErrBand.rows).length ∧
    (∀ b ∈ [W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band], b.Good den) ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ) ((([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band]).flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (2025774866 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 1600 31500000000 :=
  closedTopWindow_append (lo := 1210) (mid := 1500) (hi := 1600) (den := den)
    (H := 31500000000) (tMaxNum := 44) (limQ30 := 2025774866) (tailHeight := 31500000000)
    (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (bs1 := [W0_band] ++ [W1_band] ++ [W2_band]) (bs2 := [W3_band])
    (by decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44 (by omega) (by omega)
    chain_1210_1500.1 (by simpa using W3_closed.1)
    chain_1210_1500.2.1 (by simpa using W3_closed.2.1)
    chain_1210_1500.2.2.1
    (fun b hb => by simpa [List.mem_singleton.mp hb] using W3_closed.2.2.1)
    seam1_3_ok seam2_3_ok mid_3_ok

private theorem seam1_4_ok : (([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band]).flatMap MidErrBand.rows).all (fun p => Nat.ble p.2 (1600 * den)) = true := by decide +kernel
private theorem seam2_4_ok : (([W4_band]).flatMap MidErrBand.rows).all (fun p => Nat.blt (1600 * den) p.1) = true := by decide +kernel
private theorem mid_4_ok : checkGVMidErrWeightedRatQ30 31500000000 44 den 2518535726 (([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band]).map MidErrBand.virtualBox) = true := by decide +kernel

theorem chain_1210_1700 :
    ValidWideZeroList 1210 1700 ((([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band]).flatMap MidErrBand.rows).map (wideBoxOfRat den)) ∧
    ZetaWindow.count (1210 : ℝ) (1700 : ℝ) = (([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band]).flatMap MidErrBand.rows).length ∧
    (∀ b ∈ [W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band], b.Good den) ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ) ((([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band]).flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (2518535726 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 1700 31500000000 :=
  closedTopWindow_append (lo := 1210) (mid := 1600) (hi := 1700) (den := den)
    (H := 31500000000) (tMaxNum := 44) (limQ30 := 2518535726) (tailHeight := 31500000000)
    (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (bs1 := [W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band]) (bs2 := [W4_band])
    (by decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44 (by omega) (by omega)
    chain_1210_1600.1 (by simpa using W4_closed.1)
    chain_1210_1600.2.1 (by simpa using W4_closed.2.1)
    chain_1210_1600.2.2.1
    (fun b hb => by simpa [List.mem_singleton.mp hb] using W4_closed.2.2.1)
    seam1_4_ok seam2_4_ok mid_4_ok

private theorem seam1_5_ok : (([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band]).flatMap MidErrBand.rows).all (fun p => Nat.ble p.2 (1700 * den)) = true := by decide +kernel
private theorem seam2_5_ok : (([W5_band]).flatMap MidErrBand.rows).all (fun p => Nat.blt (1700 * den) p.1) = true := by decide +kernel
private theorem mid_5_ok : checkGVMidErrWeightedRatQ30 31500000000 44 den 2827718496 (([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band]).map MidErrBand.virtualBox) = true := by decide +kernel

theorem chain_1210_1800 :
    ValidWideZeroList 1210 1800 ((([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band]).flatMap MidErrBand.rows).map (wideBoxOfRat den)) ∧
    ZetaWindow.count (1210 : ℝ) (1800 : ℝ) = (([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band]).flatMap MidErrBand.rows).length ∧
    (∀ b ∈ [W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band], b.Good den) ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ) ((([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band]).flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (2827718496 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 1800 31500000000 :=
  closedTopWindow_append (lo := 1210) (mid := 1700) (hi := 1800) (den := den)
    (H := 31500000000) (tMaxNum := 44) (limQ30 := 2827718496) (tailHeight := 31500000000)
    (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (bs1 := [W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band]) (bs2 := [W5_band])
    (by decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44 (by omega) (by omega)
    chain_1210_1700.1 (by simpa using W5_closed.1)
    chain_1210_1700.2.1 (by simpa using W5_closed.2.1)
    chain_1210_1700.2.2.1
    (fun b hb => by simpa [List.mem_singleton.mp hb] using W5_closed.2.2.1)
    seam1_5_ok seam2_5_ok mid_5_ok

private theorem seam1_6_ok : (([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band]).flatMap MidErrBand.rows).all (fun p => Nat.ble p.2 (1800 * den)) = true := by decide +kernel
private theorem seam2_6_ok : (([W6_band]).flatMap MidErrBand.rows).all (fun p => Nat.blt (1800 * den) p.1) = true := by decide +kernel
private theorem mid_6_ok : checkGVMidErrWeightedRatQ30 31500000000 44 den 3270648211 (([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band] ++ [W6_band]).map MidErrBand.virtualBox) = true := by decide +kernel

theorem chain_1210_1900 :
    ValidWideZeroList 1210 1900 ((([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band] ++ [W6_band]).flatMap MidErrBand.rows).map (wideBoxOfRat den)) ∧
    ZetaWindow.count (1210 : ℝ) (1900 : ℝ) = (([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band] ++ [W6_band]).flatMap MidErrBand.rows).length ∧
    (∀ b ∈ [W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band] ++ [W6_band], b.Good den) ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ) ((([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band] ++ [W6_band]).flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (3270648211 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 1900 31500000000 :=
  closedTopWindow_append (lo := 1210) (mid := 1800) (hi := 1900) (den := den)
    (H := 31500000000) (tMaxNum := 44) (limQ30 := 3270648211) (tailHeight := 31500000000)
    (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (bs1 := [W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band]) (bs2 := [W6_band])
    (by decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44 (by omega) (by omega)
    chain_1210_1800.1 (by simpa using W6_closed.1)
    chain_1210_1800.2.1 (by simpa using W6_closed.2.1)
    chain_1210_1800.2.2.1
    (fun b hb => by simpa [List.mem_singleton.mp hb] using W6_closed.2.2.1)
    seam1_6_ok seam2_6_ok mid_6_ok

private theorem seam1_7_ok : (([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band] ++ [W6_band]).flatMap MidErrBand.rows).all (fun p => Nat.ble p.2 (1900 * den)) = true := by decide +kernel
private theorem seam2_7_ok : (([W7_band]).flatMap MidErrBand.rows).all (fun p => Nat.blt (1900 * den) p.1) = true := by decide +kernel
private theorem mid_7_ok : checkGVMidErrWeightedRatQ30 31500000000 44 den 3699590103 (([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band] ++ [W6_band] ++ [W7_band]).map MidErrBand.virtualBox) = true := by decide +kernel

theorem closedWindow_1210_2000 :
    ValidWideZeroList 1210 2000 ((([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band] ++ [W6_band] ++ [W7_band]).flatMap MidErrBand.rows).map (wideBoxOfRat den)) ∧
    ZetaWindow.count (1210 : ℝ) (2000 : ℝ) = (([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band] ++ [W6_band] ++ [W7_band]).flatMap MidErrBand.rows).length ∧
    (∀ b ∈ [W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band] ++ [W6_band] ++ [W7_band], b.Good den) ∧
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ) ((([W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band] ++ [W6_band] ++ [W7_band]).flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (3699590103 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 2000 31500000000 :=
  closedTopWindow_append (lo := 1210) (mid := 1900) (hi := 2000) (den := den)
    (H := 31500000000) (tMaxNum := 44) (limQ30 := 3699590103) (tailHeight := 31500000000)
    (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (bs1 := [W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band] ++ [W6_band]) (bs2 := [W7_band])
    (by decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44 (by omega) (by omega)
    chain_1210_1900.1 (by simpa using W7_closed.1)
    chain_1210_1900.2.1 (by simpa using W7_closed.2.1)
    chain_1210_1900.2.2.1
    (fun b hb => by simpa [List.mem_singleton.mp hb] using W7_closed.2.2.1)
    seam1_7_ok seam2_7_ok mid_7_ok

def bands_1210_2000 : List MidErrBand := [W0_band] ++ [W1_band] ++ [W2_band] ++ [W3_band] ++ [W4_band] ++ [W5_band] ++ [W6_band] ++ [W7_band]

private theorem seam_0_1210_lo_ok : (bands2_1146_1210_Q20.flatMap MidErrBand.rows).all (fun p => Nat.ble p.2 (1210 * 2 ^ 20)) = true := by decide +kernel
private theorem seam_1210_2000_hi_ok : (bands_1210_2000.flatMap MidErrBand.rows).all (fun p => Nat.blt (1210 * den) p.1) = true := by decide +kernel
private theorem len_1210_2000_eq : (bands_1210_2000.flatMap MidErrBand.rows).length = 695 := by decide +kernel

/-- **Headline Continuous Stage-2 Prefix Extension (`ValidWideZeroList 0 2000`, `1,517` Real Zeros)**:
    Glues `Stage2ClosedWindowDemo.glued_0_1210_validWideZeroList` (`822` zeros on `(0, 1210]`) with
    8 consecutive closed Stage-2 windows (`695` zeros on `(1210, 2000]`) across seam `1210`! -/
theorem glued_0_2000_validWideZeroList :
    ValidWideZeroList 0 2000
      ((boxesThrough 1146 (First800Rows.boxes.map simpleBox) ++
        (bands2_1146_1210_Q20.flatMap MidErrBand.rows).map (wideBoxOfRat (2 ^ 20))) ++
        (bands_1210_2000.flatMap MidErrBand.rows).map (wideBoxOfRat den)) ∧
    ZetaWindow.count (0 : ℝ) (2000 : ℝ) = 1517 := by
  have h0 : ZetaWindow.Certified ((0 : ℕ) : ℝ) ((1146 : ℕ) : ℝ)
      (boxesThrough 1146 (First800Rows.boxes.map simpleBox)) := by simpa using certified_0_1146
  refine ⟨?_, ?_⟩
  · refine validWideZeroList_append (by decide) (by decide)
      glued_0_1210_validWideZeroList.1 closedWindow_1210_2000.1 ?_ ?_
    · intro b hb
      rcases List.mem_append.mp hb with h1 | h2
      · exact (show b.upper ≤ ((1146 : ℕ) : ℚ) by exact_mod_cast (h0.fits b h1).2).trans (by norm_num)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
        have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp seam_0_1210_lo_ok p hp)
        unfold wideBoxOfRat
        exact (div_le_iff₀ (by positivity : (0 : ℚ) < ((2 ^ 20 : Nat) : ℚ))).mpr (by exact_mod_cast hle)
    · intro b hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      have hgt := Nat.blt_eq.mp (List.all_eq_true.mp seam_1210_2000_hi_ok p hp)
      unfold wideBoxOfRat
      exact (lt_div_iff₀ (by unfold den; norm_num : (0 : ℚ) < (den : ℚ))).mpr (by exact_mod_cast hgt)
  · rw [← ZetaWindow.count_append (by norm_num : (0 : ℝ) ≤ 1210) (by norm_num : (1210 : ℝ) ≤ 2000),
      glued_0_1210_validWideZeroList.2, closedWindow_1210_2000.2.1]
    change 822 + (bands_1210_2000.flatMap MidErrBand.rows).length = 1517
    rw [len_1210_2000_eq]

end Buthe.Opt.MidRange1e8.Stage2PrefixEndToEnd
