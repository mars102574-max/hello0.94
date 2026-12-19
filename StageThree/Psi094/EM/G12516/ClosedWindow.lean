import Psi094.EM.G12516.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G12516.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G12516.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G12516 Generated.Psi094.EM.G12516.Core Generated.Psi094.EM.G12516.Phase3
set_option maxRecDepth 262144
set_option maxHeartbeats 0

private theorem hCore : buildBluesteinCore40 alpha96 cert.K cert.M cert.cIdx = some core :=
  checkBluesteinCore_sound core_ok

private theorem hSieve :
    sieveDirectFull tcNum cert.tShift cert.R beta96 step2Neg du96 maxGap96 invHalfDu48
      cert.ν cert.K halfDu96 = some fullPb := by
  have s0 : sieveDirectSteps tcNum cert.tShift cert.R beta96 step2Neg du96 maxGap96 invHalfDu48
      1023 (initSieveState cert.K halfDu96 beta96) = some C0.stOut_0 := by
    rw [eq_of_sieveStateBeq link_init]; exact checkSieveChunkV4_sound C0.chunk_0_ok
  have s1 := sieveDirectSteps_chain s0 (by rw [eq_of_sieveStateBeq link_0_1]; exact checkSieveChunkV4_sound C0.chunk_1_ok)
  have s2 := sieveDirectSteps_chain s1 (by rw [stripChunks_prependChunks, eq_of_sieveStateBeq link_1_2]; exact checkSieveChunkV4_sound C0.chunk_2_ok)
  have s3 := sieveDirectSteps_chain s2 (by rw [stripChunks_prependChunks, eq_of_sieveStateBeq link_2_3]; exact checkSieveChunkV4_sound C0.chunk_3_ok)
  exact sieveDirectFull_of_chain (by simpa using s3)
    (by rw [stripChunks_prependChunks, eq_of_sieveStateBeq link_3_fin]; exact checkSieveFinish_sound C0.fin_ok)


def logNuDelta : F128 := (log1p128 32 48 (F128.ofRat true 1 4096)).getD F128.zero
def logNu128 : F128 := ((log2F.smul 12).add (log3F.smul 0)).add logNuDelta
theorem logNuDelta_ok : log1p128 32 48 (F128.ofRat true 1 4096) = some logNuDelta := by decide +kernel
private theorem hLogNu : logNu128.Encloses (Real.log (cert.ν : ℝ)) := by
  have hνEq : (cert.ν : ℝ) = ((2 : ℝ) ^ 12 * (3 : ℝ) ^ 0) * (1 + sfrac true 1 4096) := by
    unfold sfrac cert; norm_num
  have h1p : (0 : ℝ) < 1 + sfrac true 1 4096 := by unfold sfrac; norm_num
  have hdE := log1p128_encloses (F128.ofRat_encloses (by decide : 0 < 4096) true (a := 1)) logNuDelta_ok
  have hbE := F128.add_encloses (by simpa using F128.smul_encloses 12 log2F_encloses) (by simpa using F128.smul_encloses 0 log3F_encloses)
  have hsum := F128.add_encloses hbE hdE
  have hlog : ((12 : ℝ) * Real.log 2 + (0 : ℝ) * Real.log 3) + Real.log (1 + sfrac true 1 4096) = Real.log (cert.ν : ℝ) := by
    rw [hνEq, Real.log_mul (by positivity) h1p.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; rfl
  rw [zero_mul] at hlog; rw [hlog] at hsum; exact hsum


def anc := _root_.Psi094.Tail.anchor 11 9
open Generated.Psi094.EM.G12516.Stencil
private theorem log_interval : |Real.log (cert.ν:ℝ) - (lc:ℝ)/2^128| ≤ (lr:ℝ)/2^128 :=
  _root_.Psi094.Rotate.recenter hLogNu (by decide +kernel)

theorem ready : Ready cert := by
  unfold Ready
  exact ⟨rfl,rfl,by decide,by decide⟩


private theorem bank0_ok : certified (sampleOK cert epsGrid48) bank0 :=
  _root_.Psi094.Rotate.checkGridStencilsOSFFT_sound log_interval hCore (_root_.Psi094.Q40.pbSpec_of_sieveDirectFull rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) page0

private theorem bank1_ok : certified (sampleOK cert epsGrid48) bank1 :=
  _root_.Psi094.Rotate.checkGridStencilsOSFFT_sound log_interval hCore (_root_.Psi094.Q40.pbSpec_of_sieveDirectFull rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) page1

private theorem bank2_ok : certified (sampleOK cert epsGrid48) bank2 :=
  _root_.Psi094.Rotate.checkGridStencilsOSFFT_sound log_interval hCore (_root_.Psi094.Q40.pbSpec_of_sieveDirectFull rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) page2

private theorem bank3_ok : certified (sampleOK cert epsGrid48) bank3 :=
  _root_.Psi094.Rotate.checkGridStencilsOSFFT_sound log_interval hCore (_root_.Psi094.Q40.pbSpec_of_sieveDirectFull rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) page3

private theorem bank4_ok : certified (sampleOK cert epsGrid48) bank4 :=
  _root_.Psi094.Rotate.checkGridStencilsOSFFT_sound log_interval hCore (_root_.Psi094.Q40.pbSpec_of_sieveDirectFull rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) page4

private theorem bank5_ok : certified (sampleOK cert epsGrid48) bank5 :=
  _root_.Psi094.Rotate.checkGridStencilsOSFFT_sound log_interval hCore (_root_.Psi094.Q40.pbSpec_of_sieveDirectFull rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) page5

private theorem bank6_ok : certified (sampleOK cert epsGrid48) bank6 :=
  _root_.Psi094.Rotate.checkGridStencilsOSFFT_sound log_interval hCore (_root_.Psi094.Q40.pbSpec_of_sieveDirectFull rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) page6

private theorem bank7_ok : certified (sampleOK cert epsGrid48) bank7 :=
  _root_.Psi094.Rotate.checkGridStencilsOSFFT_sound log_interval hCore (_root_.Psi094.Q40.pbSpec_of_sieveDirectFull rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) page7

private theorem bank8_ok : certified (sampleOK cert epsGrid48) bank8 :=
  _root_.Psi094.Rotate.checkGridStencilsOSFFT_sound log_interval hCore (_root_.Psi094.Q40.pbSpec_of_sieveDirectFull rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) page8

private theorem bank9_ok : certified (sampleOK cert epsGrid48) bank9 :=
  _root_.Psi094.Rotate.checkGridStencilsOSFFT_sound log_interval hCore (_root_.Psi094.Q40.pbSpec_of_sieveDirectFull rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) page9

def setOfPairs0 : List Pair := [
  ⟨13124361410, 13124361412, v22, v22⟩,
  ⟨13125327280, 13125327282, v41, v41⟩,
  ⟨13126018883, 13126018885, v55, v55⟩,
  ⟨13127278675, 13127278677, v81, v81⟩,
  ⟨13128533764, 13128533766, v107, v107⟩,
  ⟨13129385461, 13129385463, v124, v124⟩,
  ⟨13129782534, 13129782536, v132, v132⟩,
  ⟨13130738962, 13130738964, v151, v151⟩,
  ⟨13131601943, 13131601945, v169, v169⟩,
  ⟨13131905393, 13131905395, v175, v175⟩]
def setOfPairs1 : List Pair := [
  ⟨13133127282, 13133127284, v200, v200⟩,
  ⟨13134319081, 13134319083, v224, v224⟩,
  ⟨13134907156, 13134907158, v236, v236⟩,
  ⟨13135585803, 13135585805, v250, v250⟩,
  ⟨13137275750, 13137275752, v284, v284⟩,
  ⟨13137767708, 13137767710, v294, v294⟩,
  ⟨13138266089, 13138266091, v305, v305⟩,
  ⟨13139511619, 13139511621, v330, v330⟩,
  ⟨13140192399, 13140192401, v344, v344⟩,
  ⟨13141521104, 13141521106, v371, v371⟩]
def setOfPairs2 : List Pair := [
  ⟨13141934222, 13141934224, v379, v379⟩,
  ⟨13142614817, 13142614819, v393, v393⟩,
  ⟨13143169117, 13143169119, v404, v404⟩,
  ⟨13144279956, 13144279958, v427, v427⟩,
  ⟨13145438595, 13145438597, v450, v450⟩,
  ⟨13146797482, 13146797484, v478, v478⟩,
  ⟨13147242125, 13147242127, v487, v487⟩,
  ⟨13148335433, 13148335435, v509, v509⟩,
  ⟨13148912904, 13148912906, v521, v521⟩,
  ⟨13149590867, 13149590869, v535, v535⟩]
def setOfPairs3 : List Pair := [
  ⟨13150707327, 13150707329, v558, v558⟩,
  ⟨13151224774, 13151224776, v568, v568⟩,
  ⟨13152282506, 13152282508, v590, v590⟩,
  ⟨13153182169, 13153182171, v608, v608⟩,
  ⟨13154075518, 13154075520, v626, v626⟩,
  ⟨13154934083, 13154934085, v644, v644⟩,
  ⟨13155743771, 13155743773, v660, v660⟩,
  ⟨13156649247, 13156649249, v679, v679⟩,
  ⟨13158184909, 13158184911, v710, v710⟩,
  ⟨13158487887, 13158487889, v716, v716⟩]
def setOfPairs4 : List Pair := [
  ⟨13159495421, 13159495423, v736, v736⟩,
  ⟨13159911375, 13159911377, v745, v745⟩,
  ⟨13160941207, 13160941209, v766, v766⟩,
  ⟨13161776799, 13161776801, v783, v783⟩,
  ⟨13162733855, 13162733857, v802, v802⟩,
  ⟨13162920757, 13162920759, v806, v806⟩,
  ⟨13165018010, 13165018012, v849, v849⟩,
  ⟨13165463097, 13165463099, v858, v858⟩,
  ⟨13166552640, 13166552642, v880, v880⟩,
  ⟨13167157585, 13167157587, v892, v892⟩]
def setOfPairs5 : List Pair := [
  ⟨13167963372, 13167963374, v909, v909⟩,
  ⟨13168528347, 13168528349, v920, v920⟩,
  ⟨13169913843, 13169913845, v948, v948⟩,
  ⟨13170611478, 13170611480, v963, v963⟩,
  ⟨13171421120, 13171421122, v979, v979⟩,
  ⟨13172096231, 13172096233, v993, v993⟩,
  ⟨13172813003, 13172813005, v1007, v1007⟩,
  ⟨13173860918, 13173860920, v1029, v1029⟩,
  ⟨13175298120, 13175298122, v1058, v1058⟩,
  ⟨13175938758, 13175938760, v1071, v1071⟩]
def setOfPairs6 : List Pair := [
  ⟨13176619163, 13176619165, v1085, v1085⟩,
  ⟨13177980495, 13177980497, v1113, v1113⟩,
  ⟨13178481847, 13178481849, v1123, v1123⟩,
  ⟨13179105784, 13179105786, v1135, v1135⟩,
  ⟨13179738460, 13179738462, v1148, v1148⟩,
  ⟨13180588799, 13180588801, v1166, v1166⟩,
  ⟨13181853692, 13181853694, v1191, v1191⟩,
  ⟨13182687368, 13182687370, v1208, v1208⟩,
  ⟨13183732674, 13183732676, v1230, v1230⟩,
  ⟨13184431705, 13184431707, v1244, v1244⟩]
def setOfPairs7 : List Pair := [
  ⟨13185509924, 13185509926, v1266, v1266⟩,
  ⟨13186309070, 13186309072, v1282, v1282⟩,
  ⟨13186884975, 13186884977, v1294, v1294⟩,
  ⟨13188123884, 13188123886, v1319, v1319⟩,
  ⟨13188876877, 13188876879, v1334, v1334⟩,
  ⟨13189476354, 13189476356, v1346, v1346⟩,
  ⟨13190474139, 13190474141, v1367, v1367⟩,
  ⟨13191153107, 13191153109, v1381, v1381⟩,
  ⟨13191920571, 13191920573, v1396, v1396⟩,
  ⟨13192804485, 13192804487, v1414, v1414⟩]
def setOfPairs8 : List Pair := [
  ⟨13194461987, 13194461989, v1448, v1448⟩,
  ⟨13195318933, 13195318935, v1465, v1465⟩,
  ⟨13196010011, 13196010013, v1479, v1479⟩,
  ⟨13196297485, 13196297487, v1485, v1485⟩,
  ⟨13197291327, 13197291329, v1505, v1505⟩,
  ⟨13198388210, 13198388212, v1528, v1528⟩,
  ⟨13198898304, 13198898306, v1538, v1538⟩,
  ⟨13200175676, 13200175678, v1564, v1564⟩,
  ⟨13200541195, 13200541197, v1572, v1572⟩,
  ⟨13201662003, 13201662005, v1594, v1594⟩]
def setOfPairs9 : List Pair := [
  ⟨13202956938, 13202956940, v1621, v1621⟩,
  ⟨13203444576, 13203444578, v1631, v1631⟩,
  ⟨13204341829, 13204341831, v1649, v1649⟩,
  ⟨13205291458, 13205291460, v1668, v1668⟩,
  ⟨13206657477, 13206657479, v1696, v1696⟩,
  ⟨13206849236, 13206849238, v1700, v1700⟩,
  ⟨13207891074, 13207891076, v1721, v1721⟩,
  ⟨13208664317, 13208664319, v1737, v1737⟩,
  ⟨13209469223, 13209469225, v1753, v1753⟩,
  ⟨13209665520, 13209665522, v1757, v1757⟩]
def setOfPairs10 : List Pair := [
  ⟨13211381529, 13211381531, v1792, v1792⟩,
  ⟨13212257805, 13212257807, v1810, v1810⟩,
  ⟨13213351025, 13213351027, v1832, v1832⟩,
  ⟨13214122822, 13214122824, v1848, v1848⟩,
  ⟨13214780726, 13214780728, v1861, v1861⟩,
  ⟨13215963407, 13215963409, v1885, v1885⟩,
  ⟨13216275565, 13216275567, v1892, v1892⟩,
  ⟨13217013959, 13217013961, v1907, v1907⟩,
  ⟨13218278385, 13218278387, v1932, v1932⟩,
  ⟨13219423898, 13219423900, v1956, v1956⟩]
def setOfPairs11 : List Pair := [
  ⟨13219804909, 13219804911, v1963, v1963⟩,
  ⟨13220350064, 13220350066, v1975, v1975⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111]
private theorem covered : covers (bank0 ++ bank1 ++ bank2 ++ bank3 ++ bank4 ++ bank5 ++ bank6 ++ bank7 ++ bank8 ++ bank9) keys (runs data) = true := by decide +kernel
private theorem samples : certified (sampleOK cert epsGrid48) (runs data) :=
  covers_sound covered (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append bank0_ok bank1_ok) bank2_ok) bank3_ok) bank4_ok) bank5_ok) bank6_ok) bank7_ok) bank8_ok) bank9_ok)
private theorem signsPart0 : setOfPairs0.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart1 : setOfPairs1.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart2 : setOfPairs2.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart3 : setOfPairs3.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart4 : setOfPairs4.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart5 : setOfPairs5.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart6 : setOfPairs6.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart7 : setOfPairs7.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart8 : setOfPairs8.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart9 : setOfPairs9.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart10 : setOfPairs10.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart11 : setOfPairs11.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signs : data.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by
  simp only [data,List.all_append,signsPart0,signsPart1,signsPart2,signsPart3,signsPart4,signsPart5,signsPart6,signsPart7,signsPart8,signsPart9,signsPart10,signsPart11,Bool.true_and]

def raw : List (Nat × Nat) := [(13124361410,13124361412),
  (13125327280,13125327282),
  (13126018883,13126018885),
  (13127278675,13127278677),
  (13128533764,13128533766),
  (13129385461,13129385463),
  (13129782534,13129782536),
  (13130738962,13130738964),
  (13131601943,13131601945),
  (13131905393,13131905395),
  (13133127282,13133127284),
  (13134319081,13134319083),
  (13134907156,13134907158),
  (13135585803,13135585805),
  (13137275750,13137275752),
  (13137767708,13137767710),
  (13138266089,13138266091),
  (13139511619,13139511621),
  (13140192399,13140192401),
  (13141521104,13141521106),
  (13141934222,13141934224),
  (13142614817,13142614819),
  (13143169117,13143169119),
  (13144279956,13144279958),
  (13145438595,13145438597),
  (13146797482,13146797484),
  (13147242125,13147242127),
  (13148335433,13148335435),
  (13148912904,13148912906),
  (13149590867,13149590869),
  (13150707327,13150707329),
  (13151224774,13151224776),
  (13152282506,13152282508),
  (13153182169,13153182171),
  (13154075518,13154075520),
  (13154934083,13154934085),
  (13155743771,13155743773),
  (13156649247,13156649249),
  (13158184909,13158184911),
  (13158487887,13158487889),
  (13159495421,13159495423),
  (13159911375,13159911377),
  (13160941207,13160941209),
  (13161776799,13161776801),
  (13162733855,13162733857),
  (13162920757,13162920759),
  (13165018010,13165018012),
  (13165463097,13165463099),
  (13166552640,13166552642),
  (13167157585,13167157587),
  (13167963372,13167963374),
  (13168528347,13168528349),
  (13169913843,13169913845),
  (13170611478,13170611480),
  (13171421120,13171421122),
  (13172096231,13172096233),
  (13172813003,13172813005),
  (13173860918,13173860920),
  (13175298120,13175298122),
  (13175938758,13175938760),
  (13176619163,13176619165),
  (13177980495,13177980497),
  (13178481847,13178481849),
  (13179105784,13179105786),
  (13179738460,13179738462),
  (13180588799,13180588801),
  (13181853692,13181853694),
  (13182687368,13182687370),
  (13183732674,13183732676),
  (13184431705,13184431707),
  (13185509924,13185509926),
  (13186309070,13186309072),
  (13186884975,13186884977),
  (13188123884,13188123886),
  (13188876877,13188876879),
  (13189476354,13189476356),
  (13190474139,13190474141),
  (13191153107,13191153109),
  (13191920571,13191920573),
  (13192804485,13192804487),
  (13194461987,13194461989),
  (13195318933,13195318935),
  (13196010011,13196010013),
  (13196297485,13196297487),
  (13197291327,13197291329),
  (13198388210,13198388212),
  (13198898304,13198898306),
  (13200175676,13200175678),
  (13200541195,13200541197),
  (13201662003,13201662005),
  (13202956938,13202956940),
  (13203444576,13203444578),
  (13204341829,13204341831),
  (13205291458,13205291460),
  (13206657477,13206657479),
  (13206849236,13206849238),
  (13207891074,13207891076),
  (13208664317,13208664319),
  (13209469223,13209469225),
  (13209665520,13209665522),
  (13211381529,13211381531),
  (13212257805,13212257807),
  (13213351025,13213351027),
  (13214122822,13214122824),
  (13214780726,13214780728),
  (13215963407,13215963409),
  (13216275565,13216275567),
  (13217013959,13217013961),
  (13218278385,13218278387),
  (13219423898,13219423900),
  (13219804909,13219804911),
  (13220350064,13220350066)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G12516.ClosedWindow
