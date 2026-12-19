import Psi094.EM.G13712.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G13712.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G13712.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G13712 Generated.Psi094.EM.G13712.Core Generated.Psi094.EM.G13712.Phase3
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


def anc := _root_.Psi094.Tail.anchor 16 6
open Generated.Psi094.EM.G13712.Stencil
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
  ⟨14378417528, 14378417530, v21, v21⟩,
  ⟨14379401400, 14379401402, v41, v41⟩,
  ⟨14380041421, 14380041423, v54, v54⟩,
  ⟨14381908269, 14381908271, v92, v92⟩,
  ⟨14382360038, 14382360040, v101, v101⟩,
  ⟨14383510967, 14383510969, v124, v124⟩,
  ⟨14383932412, 14383932414, v133, v133⟩,
  ⟨14384699110, 14384699112, v149, v149⟩,
  ⟨14385639975, 14385639977, v168, v168⟩,
  ⟨14386360917, 14386360919, v182, v182⟩]
def setOfPairs1 : List Pair := [
  ⟨14387621581, 14387621583, v208, v208⟩,
  ⟨14387999412, 14387999414, v216, v216⟩,
  ⟨14388747033, 14388747035, v231, v231⟩,
  ⟨14390108321, 14390108323, v259, v259⟩,
  ⟨14390843626, 14390843628, v274, v274⟩,
  ⟨14391385372, 14391385374, v285, v285⟩,
  ⟨14392702612, 14392702614, v311, v311⟩,
  ⟨14393728710, 14393728712, v332, v332⟩,
  ⟨14394501820, 14394501822, v348, v348⟩,
  ⟨14395276432, 14395276434, v364, v364⟩]
def setOfPairs2 : List Pair := [
  ⟨14395764905, 14395764907, v374, v374⟩,
  ⟨14396390034, 14396390036, v386, v386⟩,
  ⟨14397741303, 14397741305, v414, v414⟩,
  ⟨14398109550, 14398109552, v421, v421⟩,
  ⟨14399164781, 14399164783, v443, v443⟩,
  ⟨14400481102, 14400481104, v470, v470⟩,
  ⟨14401373572, 14401373574, v488, v488⟩,
  ⟨14402086502, 14402086504, v502, v502⟩,
  ⟨14402851137, 14402851139, v518, v518⟩,
  ⟨14403784800, 14403784802, v537, v537⟩]
def setOfPairs3 : List Pair := [
  ⟨14404245952, 14404245954, v546, v546⟩,
  ⟨14405354125, 14405354127, v569, v569⟩,
  ⟨14406503944, 14406503946, v592, v592⟩,
  ⟨14407086572, 14407086574, v604, v604⟩,
  ⟨14407613293, 14407613295, v615, v615⟩,
  ⟨14408529001, 14408529003, v633, v633⟩,
  ⟨14409272928, 14409272930, v649, v649⟩,
  ⟨14411042879, 14411042881, v685, v685⟩,
  ⟨14411628215, 14411628217, v696, v696⟩,
  ⟨14412236183, 14412236185, v709, v709⟩]
def setOfPairs4 : List Pair := [
  ⟨14413291093, 14413291095, v730, v730⟩,
  ⟨14413961983, 14413961985, v744, v744⟩,
  ⟨14415020007, 14415020009, v765, v765⟩,
  ⟨14415256039, 14415256041, v770, v770⟩,
  ⟨14416056297, 14416056299, v787, v787⟩,
  ⟨14417304777, 14417304779, v812, v812⟩,
  ⟨14418313420, 14418313422, v833, v833⟩,
  ⟨14419071181, 14419071183, v848, v848⟩,
  ⟨14420083619, 14420083621, v869, v869⟩,
  ⟨14421043211, 14421043213, v888, v888⟩]
def setOfPairs5 : List Pair := [
  ⟨14421395654, 14421395656, v895, v895⟩,
  ⟨14422673845, 14422673847, v921, v921⟩,
  ⟨14423563719, 14423563721, v939, v939⟩,
  ⟨14424506823, 14424506825, v959, v959⟩,
  ⟨14424706287, 14424706289, v963, v963⟩,
  ⟨14426008702, 14426008704, v989, v989⟩,
  ⟨14426374084, 14426374086, v996, v996⟩,
  ⟨14427443902, 14427443904, v1018, v1018⟩,
  ⟨14428306999, 14428307001, v1036, v1036⟩,
  ⟨14429437214, 14429437216, v1059, v1059⟩]
def setOfPairs6 : List Pair := [
  ⟨14430841598, 14430841600, v1087, v1087⟩,
  ⟨14431339838, 14431339840, v1098, v1098⟩,
  ⟨14432071550, 14432071552, v1112, v1112⟩,
  ⟨14432454296, 14432454298, v1120, v1120⟩,
  ⟨14433400588, 14433400590, v1139, v1139⟩,
  ⟨14434657400, 14434657402, v1165, v1165⟩,
  ⟨14435119943, 14435119945, v1174, v1174⟩,
  ⟨14436414726, 14436414728, v1201, v1201⟩,
  ⟨14436672302, 14436672304, v1206, v1206⟩,
  ⟨14437799549, 14437799551, v1229, v1229⟩]
def setOfPairs7 : List Pair := [
  ⟨14439002451, 14439002453, v1253, v1253⟩,
  ⟨14439735165, 14439735167, v1268, v1268⟩,
  ⟨14440401884, 14440401886, v1282, v1282⟩,
  ⟨14441702551, 14441702553, v1308, v1308⟩,
  ⟨14442482096, 14442482098, v1324, v1324⟩,
  ⟨14442838863, 14442838865, v1331, v1331⟩,
  ⟨14444236849, 14444236851, v1360, v1360⟩,
  ⟨14444502258, 14444502260, v1365, v1365⟩,
  ⟨14445133421, 14445133423, v1378, v1378⟩,
  ⟨14446042054, 14446042056, v1397, v1397⟩]
def setOfPairs8 : List Pair := [
  ⟨14447562498, 14447562500, v1428, v1428⟩,
  ⟨14448688035, 14448688037, v1450, v1450⟩,
  ⟨14449057959, 14449057961, v1458, v1458⟩,
  ⟨14449903374, 14449903376, v1475, v1475⟩,
  ⟨14451027024, 14451027026, v1498, v1498⟩,
  ⟨14451596182, 14451596184, v1510, v1510⟩,
  ⟨14452318505, 14452318507, v1524, v1524⟩,
  ⟨14453357992, 14453357994, v1545, v1545⟩,
  ⟨14454012410, 14454012412, v1559, v1559⟩,
  ⟨14455381360, 14455381362, v1587, v1587⟩]
def setOfPairs9 : List Pair := [
  ⟨14455595479, 14455595481, v1591, v1591⟩,
  ⟨14456402991, 14456402993, v1607, v1607⟩,
  ⟨14457521433, 14457521435, v1630, v1630⟩,
  ⟨14458673615, 14458673617, v1654, v1654⟩,
  ⟨14459821833, 14459821835, v1677, v1677⟩,
  ⟨14460278960, 14460278962, v1686, v1686⟩,
  ⟨14461201353, 14461201355, v1705, v1705⟩,
  ⟨14461968269, 14461968271, v1721, v1721⟩,
  ⟨14462475280, 14462475282, v1731, v1731⟩,
  ⟨14463321934, 14463321936, v1748, v1748⟩]
def setOfPairs10 : List Pair := [
  ⟨14464425694, 14464425696, v1771, v1771⟩,
  ⟨14465165390, 14465165392, v1786, v1786⟩,
  ⟨14465937473, 14465937475, v1801, v1801⟩,
  ⟨14467531390, 14467531392, v1834, v1834⟩,
  ⟨14467972181, 14467972183, v1843, v1843⟩,
  ⟨14468930776, 14468930778, v1862, v1862⟩,
  ⟨14469596737, 14469596739, v1876, v1876⟩,
  ⟨14470137606, 14470137608, v1887, v1887⟩,
  ⟨14471699343, 14471699345, v1919, v1919⟩,
  ⟨14472469160, 14472469162, v1934, v1934⟩]
def setOfPairs11 : List Pair := [
  ⟨14472845556, 14472845558, v1942, v1942⟩,
  ⟨14473528542, 14473528544, v1956, v1956⟩,
  ⟨14474470447, 14474470449, v1975, v1975⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111, 112, 112]
private theorem covered : covers (bank0 ++ bank1 ++ bank2 ++ bank3 ++ bank4 ++ bank5 ++ bank6 ++ bank7 ++ bank8 ++ bank9) keys (runs data) = true := by decide +kernel
private theorem samples : certified (sampleOK cert epsGrid48) (runs data) :=
  covers_sound covered (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append bank0_ok bank1_ok) bank2_ok) bank3_ok) bank4_ok) bank5_ok) bank6_ok) bank7_ok) bank8_ok) bank9_ok)
private theorem signsPart0 : setOfPairs0.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart1 : setOfPairs1.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart2 : setOfPairs2.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart3 : setOfPairs3.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart4 : setOfPairs4.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart5 : setOfPairs5.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart6 : setOfPairs6.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart7 : setOfPairs7.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart8 : setOfPairs8.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart9 : setOfPairs9.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart10 : setOfPairs10.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart11 : setOfPairs11.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signs : data.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by
  simp only [data,List.all_append,signsPart0,signsPart1,signsPart2,signsPart3,signsPart4,signsPart5,signsPart6,signsPart7,signsPart8,signsPart9,signsPart10,signsPart11,Bool.true_and]

def raw : List (Nat × Nat) := [(14378417528,14378417530),
  (14379401400,14379401402),
  (14380041421,14380041423),
  (14381908269,14381908271),
  (14382360038,14382360040),
  (14383510967,14383510969),
  (14383932412,14383932414),
  (14384699110,14384699112),
  (14385639975,14385639977),
  (14386360917,14386360919),
  (14387621581,14387621583),
  (14387999412,14387999414),
  (14388747033,14388747035),
  (14390108321,14390108323),
  (14390843626,14390843628),
  (14391385372,14391385374),
  (14392702612,14392702614),
  (14393728710,14393728712),
  (14394501820,14394501822),
  (14395276432,14395276434),
  (14395764905,14395764907),
  (14396390034,14396390036),
  (14397741303,14397741305),
  (14398109550,14398109552),
  (14399164781,14399164783),
  (14400481102,14400481104),
  (14401373572,14401373574),
  (14402086502,14402086504),
  (14402851137,14402851139),
  (14403784800,14403784802),
  (14404245952,14404245954),
  (14405354125,14405354127),
  (14406503944,14406503946),
  (14407086572,14407086574),
  (14407613293,14407613295),
  (14408529001,14408529003),
  (14409272928,14409272930),
  (14411042879,14411042881),
  (14411628215,14411628217),
  (14412236183,14412236185),
  (14413291093,14413291095),
  (14413961983,14413961985),
  (14415020007,14415020009),
  (14415256039,14415256041),
  (14416056297,14416056299),
  (14417304777,14417304779),
  (14418313420,14418313422),
  (14419071181,14419071183),
  (14420083619,14420083621),
  (14421043211,14421043213),
  (14421395654,14421395656),
  (14422673845,14422673847),
  (14423563719,14423563721),
  (14424506823,14424506825),
  (14424706287,14424706289),
  (14426008702,14426008704),
  (14426374084,14426374086),
  (14427443902,14427443904),
  (14428306999,14428307001),
  (14429437214,14429437216),
  (14430841598,14430841600),
  (14431339838,14431339840),
  (14432071550,14432071552),
  (14432454296,14432454298),
  (14433400588,14433400590),
  (14434657400,14434657402),
  (14435119943,14435119945),
  (14436414726,14436414728),
  (14436672302,14436672304),
  (14437799549,14437799551),
  (14439002451,14439002453),
  (14439735165,14439735167),
  (14440401884,14440401886),
  (14441702551,14441702553),
  (14442482096,14442482098),
  (14442838863,14442838865),
  (14444236849,14444236851),
  (14444502258,14444502260),
  (14445133421,14445133423),
  (14446042054,14446042056),
  (14447562498,14447562500),
  (14448688035,14448688037),
  (14449057959,14449057961),
  (14449903374,14449903376),
  (14451027024,14451027026),
  (14451596182,14451596184),
  (14452318505,14452318507),
  (14453357992,14453357994),
  (14454012410,14454012412),
  (14455381360,14455381362),
  (14455595479,14455595481),
  (14456402991,14456402993),
  (14457521433,14457521435),
  (14458673615,14458673617),
  (14459821833,14459821835),
  (14460278960,14460278962),
  (14461201353,14461201355),
  (14461968269,14461968271),
  (14462475280,14462475282),
  (14463321934,14463321936),
  (14464425694,14464425696),
  (14465165390,14465165392),
  (14465937473,14465937475),
  (14467531390,14467531392),
  (14467972181,14467972183),
  (14468930776,14468930778),
  (14469596737,14469596739),
  (14470137606,14470137608),
  (14471699343,14471699345),
  (14472469160,14472469162),
  (14472845556,14472845558),
  (14473528542,14473528544),
  (14474470447,14474470449)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G13712.ClosedWindow
