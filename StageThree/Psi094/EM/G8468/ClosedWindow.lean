import Psi094.EM.G8468.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G8468.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G8468.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G8468 Generated.Psi094.EM.G8468.Core Generated.Psi094.EM.G8468.Phase3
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


def anc := _root_.Psi094.Tail.anchor 13 7
open Generated.Psi094.EM.G8468.Stencil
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

def setOfPairs0 : List Pair := [
  ⟨8879807457, 8879807459, v23, v23⟩,
  ⟨8880643759, 8880643761, v40, v40⟩,
  ⟨8881738048, 8881738050, v63, v63⟩,
  ⟨8882335847, 8882335849, v75, v75⟩,
  ⟨8883647814, 8883647816, v101, v101⟩,
  ⟨8884145716, 8884145718, v112, v112⟩,
  ⟨8885027096, 8885027098, v130, v130⟩,
  ⟨8885820704, 8885820706, v146, v146⟩,
  ⟨8886514163, 8886514165, v160, v160⟩,
  ⟨8888678785, 8888678787, v204, v204⟩]
def setOfPairs1 : List Pair := [
  ⟨8889186326, 8889186328, v214, v214⟩,
  ⟨8889745392, 8889745394, v225, v225⟩,
  ⟨8890711084, 8890711086, v245, v245⟩,
  ⟨8891632469, 8891632471, v264, v264⟩,
  ⟨8892446773, 8892446775, v280, v280⟩,
  ⟨8893289639, 8893289641, v298, v298⟩,
  ⟨8894008793, 8894008795, v312, v312⟩,
  ⟨8895575950, 8895575952, v344, v344⟩,
  ⟨8895814030, 8895814032, v349, v349⟩,
  ⟨8897308199, 8897308201, v379, v379⟩]
def setOfPairs2 : List Pair := [
  ⟨8897934493, 8897934495, v392, v392⟩,
  ⟨8898945245, 8898945247, v413, v413⟩,
  ⟨8900097598, 8900097600, v436, v436⟩,
  ⟨8901039141, 8901039143, v455, v455⟩,
  ⟨8901713821, 8901713823, v469, v469⟩,
  ⟨8902447580, 8902447582, v484, v484⟩,
  ⟨8903249840, 8903249842, v500, v500⟩,
  ⟨8903990920, 8903990922, v515, v515⟩,
  ⟨8905132853, 8905132855, v539, v539⟩,
  ⟨8906419548, 8906419550, v565, v565⟩]
def setOfPairs3 : List Pair := [
  ⟨8907183376, 8907183378, v580, v580⟩,
  ⟨8908732995, 8908732997, v612, v612⟩,
  ⟨8909005784, 8909005786, v617, v617⟩,
  ⟨8909806775, 8909806777, v634, v634⟩,
  ⟨8910418588, 8910418590, v646, v646⟩,
  ⟨8911800306, 8911800308, v674, v674⟩,
  ⟨8912737180, 8912737182, v693, v693⟩,
  ⟨8913512167, 8913512169, v709, v709⟩,
  ⟨8914262037, 8914262039, v724, v724⟩,
  ⟨8914897253, 8914897255, v737, v737⟩]
def setOfPairs4 : List Pair := [
  ⟨8916595612, 8916595614, v772, v772⟩,
  ⟨8917183494, 8917183496, v784, v784⟩,
  ⟨8918415192, 8918415194, v809, v809⟩,
  ⟨8919380883, 8919380885, v828, v828⟩,
  ⟨8919874933, 8919874935, v838, v838⟩,
  ⟨8920832074, 8920832076, v858, v858⟩,
  ⟨8921643051, 8921643053, v874, v874⟩,
  ⟨8922548238, 8922548240, v893, v893⟩,
  ⟨8922967748, 8922967750, v901, v901⟩,
  ⟨8924606686, 8924606688, v935, v935⟩]
def setOfPairs5 : List Pair := [
  ⟨8925727737, 8925727739, v958, v958⟩,
  ⟨8926716759, 8926716761, v978, v978⟩,
  ⟨8926976662, 8926976664, v983, v983⟩,
  ⟨8928208483, 8928208485, v1008, v1008⟩,
  ⟨8929159734, 8929159736, v1027, v1027⟩,
  ⟨8930219220, 8930219222, v1049, v1049⟩,
  ⟨8930791829, 8930791831, v1061, v1061⟩,
  ⟨8931599357, 8931599359, v1077, v1077⟩,
  ⟨8932812892, 8932812894, v1102, v1102⟩,
  ⟨8933388573, 8933388575, v1113, v1113⟩]
def setOfPairs6 : List Pair := [
  ⟨8934081631, 8934081633, v1128, v1128⟩,
  ⟨8935648556, 8935648558, v1159, v1159⟩,
  ⟨8936891047, 8936891049, v1185, v1185⟩,
  ⟨8937623273, 8937623275, v1200, v1200⟩,
  ⟨8938138327, 8938138329, v1210, v1210⟩,
  ⟨8939312502, 8939312504, v1234, v1234⟩,
  ⟨8939718726, 8939718728, v1242, v1242⟩,
  ⟨8940562642, 8940562644, v1259, v1259⟩,
  ⟨8942047760, 8942047762, v1290, v1290⟩,
  ⟨8942607693, 8942607695, v1301, v1301⟩]
def setOfPairs7 : List Pair := [
  ⟨8943478479, 8943478481, v1319, v1319⟩,
  ⟨8944764414, 8944764416, v1345, v1345⟩,
  ⟨8945628315, 8945628317, v1362, v1362⟩,
  ⟨8946777218, 8946777220, v1386, v1386⟩,
  ⟨8947090804, 8947090806, v1392, v1392⟩,
  ⟨8948317100, 8948317102, v1417, v1417⟩,
  ⟨8949640357, 8949640359, v1444, v1444⟩,
  ⟨8950086316, 8950086318, v1453, v1453⟩,
  ⟨8950679663, 8950679665, v1465, v1465⟩,
  ⟨8951430815, 8951430817, v1480, v1480⟩]
def setOfPairs8 : List Pair := [
  ⟨8952509495, 8952509497, v1502, v1502⟩,
  ⟨8953850356, 8953850358, v1530, v1530⟩,
  ⟨8955040990, 8955040992, v1554, v1554⟩,
  ⟨8955852644, 8955852646, v1570, v1570⟩,
  ⟨8956453828, 8956453830, v1583, v1583⟩,
  ⟨8957529048, 8957529050, v1605, v1605⟩,
  ⟨8958340335, 8958340337, v1621, v1621⟩,
  ⟨8958772793, 8958772795, v1630, v1630⟩,
  ⟨8960399988, 8960399990, v1663, v1663⟩,
  ⟨8960730067, 8960730069, v1670, v1670⟩]
def setOfPairs9 : List Pair := [
  ⟨8961855576, 8961855578, v1693, v1693⟩,
  ⟨8962922625, 8962922627, v1714, v1714⟩,
  ⟨8963626513, 8963626515, v1729, v1729⟩,
  ⟨8964596559, 8964596561, v1748, v1748⟩,
  ⟨8966103120, 8966103122, v1779, v1779⟩,
  ⟨8966846476, 8966846478, v1794, v1794⟩,
  ⟨8967460588, 8967460590, v1807, v1807⟩,
  ⟨8968160871, 8968160873, v1821, v1821⟩,
  ⟨8969160170, 8969160172, v1841, v1841⟩,
  ⟨8970085371, 8970085373, v1860, v1860⟩]
def setOfPairs10 : List Pair := [
  ⟨8970703521, 8970703523, v1873, v1873⟩,
  ⟨8971681486, 8971681488, v1892, v1892⟩,
  ⟨8973217459, 8973217461, v1924, v1924⟩,
  ⟨8974355824, 8974355826, v1947, v1947⟩,
  ⟨8974681726, 8974681728, v1954, v1954⟩,
  ⟨8975768746, 8975768748, v1976, v1976⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105]
private theorem covered : covers (bank0 ++ bank1 ++ bank2 ++ bank3 ++ bank4 ++ bank5 ++ bank6 ++ bank7 ++ bank8) keys (runs data) = true := by decide +kernel
private theorem samples : certified (sampleOK cert epsGrid48) (runs data) :=
  covers_sound covered (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append bank0_ok bank1_ok) bank2_ok) bank3_ok) bank4_ok) bank5_ok) bank6_ok) bank7_ok) bank8_ok)
private theorem signsPart0 : setOfPairs0.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart1 : setOfPairs1.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart2 : setOfPairs2.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart3 : setOfPairs3.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart4 : setOfPairs4.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart5 : setOfPairs5.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart6 : setOfPairs6.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart7 : setOfPairs7.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart8 : setOfPairs8.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart9 : setOfPairs9.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart10 : setOfPairs10.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signs : data.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by
  simp only [data,List.all_append,signsPart0,signsPart1,signsPart2,signsPart3,signsPart4,signsPart5,signsPart6,signsPart7,signsPart8,signsPart9,signsPart10,Bool.true_and]

def raw : List (Nat × Nat) := [(8879807457,8879807459),
  (8880643759,8880643761),
  (8881738048,8881738050),
  (8882335847,8882335849),
  (8883647814,8883647816),
  (8884145716,8884145718),
  (8885027096,8885027098),
  (8885820704,8885820706),
  (8886514163,8886514165),
  (8888678785,8888678787),
  (8889186326,8889186328),
  (8889745392,8889745394),
  (8890711084,8890711086),
  (8891632469,8891632471),
  (8892446773,8892446775),
  (8893289639,8893289641),
  (8894008793,8894008795),
  (8895575950,8895575952),
  (8895814030,8895814032),
  (8897308199,8897308201),
  (8897934493,8897934495),
  (8898945245,8898945247),
  (8900097598,8900097600),
  (8901039141,8901039143),
  (8901713821,8901713823),
  (8902447580,8902447582),
  (8903249840,8903249842),
  (8903990920,8903990922),
  (8905132853,8905132855),
  (8906419548,8906419550),
  (8907183376,8907183378),
  (8908732995,8908732997),
  (8909005784,8909005786),
  (8909806775,8909806777),
  (8910418588,8910418590),
  (8911800306,8911800308),
  (8912737180,8912737182),
  (8913512167,8913512169),
  (8914262037,8914262039),
  (8914897253,8914897255),
  (8916595612,8916595614),
  (8917183494,8917183496),
  (8918415192,8918415194),
  (8919380883,8919380885),
  (8919874933,8919874935),
  (8920832074,8920832076),
  (8921643051,8921643053),
  (8922548238,8922548240),
  (8922967748,8922967750),
  (8924606686,8924606688),
  (8925727737,8925727739),
  (8926716759,8926716761),
  (8926976662,8926976664),
  (8928208483,8928208485),
  (8929159734,8929159736),
  (8930219220,8930219222),
  (8930791829,8930791831),
  (8931599357,8931599359),
  (8932812892,8932812894),
  (8933388573,8933388575),
  (8934081631,8934081633),
  (8935648556,8935648558),
  (8936891047,8936891049),
  (8937623273,8937623275),
  (8938138327,8938138329),
  (8939312502,8939312504),
  (8939718726,8939718728),
  (8940562642,8940562644),
  (8942047760,8942047762),
  (8942607693,8942607695),
  (8943478479,8943478481),
  (8944764414,8944764416),
  (8945628315,8945628317),
  (8946777218,8946777220),
  (8947090804,8947090806),
  (8948317100,8948317102),
  (8949640357,8949640359),
  (8950086316,8950086318),
  (8950679663,8950679665),
  (8951430815,8951430817),
  (8952509495,8952509497),
  (8953850356,8953850358),
  (8955040990,8955040992),
  (8955852644,8955852646),
  (8956453828,8956453830),
  (8957529048,8957529050),
  (8958340335,8958340337),
  (8958772793,8958772795),
  (8960399988,8960399990),
  (8960730067,8960730069),
  (8961855576,8961855578),
  (8962922625,8962922627),
  (8963626513,8963626515),
  (8964596559,8964596561),
  (8966103120,8966103122),
  (8966846476,8966846478),
  (8967460588,8967460590),
  (8968160871,8968160873),
  (8969160170,8969160172),
  (8970085371,8970085373),
  (8970703521,8970703523),
  (8971681486,8971681488),
  (8973217459,8973217461),
  (8974355824,8974355826),
  (8974681726,8974681728),
  (8975768746,8975768748)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G8468.ClosedWindow
