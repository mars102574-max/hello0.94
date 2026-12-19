import Psi094.EM.G11780.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G11780.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G11780.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G11780 Generated.Psi094.EM.G11780.Core Generated.Psi094.EM.G11780.Phase3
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


def anc := _root_.Psi094.Tail.anchor 14 7
open Generated.Psi094.EM.G11780.Stencil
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
  ⟨12352888903, 12352888905, v27, v27⟩,
  ⟨12353794222, 12353794224, v46, v46⟩,
  ⟨12354899512, 12354899514, v68, v68⟩,
  ⟨12356048081, 12356048083, v92, v92⟩,
  ⟨12356644882, 12356644884, v104, v104⟩,
  ⟨12357416708, 12357416710, v119, v119⟩,
  ⟨12358671941, 12358671943, v145, v145⟩,
  ⟨12359367900, 12359367902, v159, v159⟩,
  ⟨12360592708, 12360592710, v184, v184⟩,
  ⟨12360853827, 12360853829, v189, v189⟩]
def setOfPairs1 : List Pair := [
  ⟨12362115923, 12362115925, v215, v215⟩,
  ⟨12362674297, 12362674299, v226, v226⟩,
  ⟨12363560544, 12363560546, v244, v244⟩,
  ⟨12364168878, 12364168880, v257, v257⟩,
  ⟨12365089100, 12365089102, v276, v276⟩,
  ⟨12366433071, 12366433073, v303, v303⟩,
  ⟨12367659808, 12367659810, v328, v328⟩,
  ⟨12368381303, 12368381305, v343, v343⟩,
  ⟨12368952791, 12368952793, v354, v354⟩,
  ⟨12369906658, 12369906660, v374, v374⟩]
def setOfPairs2 : List Pair := [
  ⟨12370264138, 12370264140, v381, v381⟩,
  ⟨12371500363, 12371500365, v406, v406⟩,
  ⟨12372643445, 12372643447, v429, v429⟩,
  ⟨12373186341, 12373186343, v440, v440⟩,
  ⟨12373933252, 12373933254, v455, v455⟩,
  ⟨12374725730, 12374725732, v472, v472⟩,
  ⟨12376297799, 12376297801, v504, v504⟩,
  ⟨12376815923, 12376815925, v514, v514⟩,
  ⟨12377472205, 12377472207, v527, v527⟩,
  ⟨12379089490, 12379089492, v560, v560⟩]
def setOfPairs3 : List Pair := [
  ⟨12379601490, 12379601492, v571, v571⟩,
  ⟨12380222115, 12380222117, v583, v583⟩,
  ⟨12381272311, 12381272313, v605, v605⟩,
  ⟨12381720785, 12381720787, v614, v614⟩,
  ⟨12382394803, 12382394805, v628, v628⟩,
  ⟨12383726221, 12383726223, v655, v655⟩,
  ⟨12384605419, 12384605421, v673, v673⟩,
  ⟨12385918439, 12385918441, v699, v699⟩,
  ⟨12386514026, 12386514028, v711, v711⟩,
  ⟨12387469051, 12387469053, v731, v731⟩]
def setOfPairs4 : List Pair := [
  ⟨12388065498, 12388065500, v743, v743⟩,
  ⟨12389076166, 12389076168, v764, v764⟩,
  ⟨12390058456, 12390058458, v784, v784⟩,
  ⟨12390468854, 12390468856, v792, v792⟩,
  ⟨12391750424, 12391750426, v818, v818⟩,
  ⟨12392585666, 12392585668, v835, v835⟩,
  ⟨12393250527, 12393250529, v848, v848⟩,
  ⟨12393708594, 12393708596, v858, v858⟩,
  ⟨12395132389, 12395132391, v887, v887⟩,
  ⟨12396532925, 12396532927, v915, v915⟩]
def setOfPairs5 : List Pair := [
  ⟨12397265943, 12397265945, v930, v930⟩,
  ⟨12397870538, 12397870540, v942, v942⟩,
  ⟨12398486334, 12398486336, v955, v955⟩,
  ⟨12399555555, 12399555557, v977, v977⟩,
  ⟨12400458496, 12400458498, v995, v995⟩,
  ⟨12400762327, 12400762329, v1001, v1001⟩,
  ⟨12402010616, 12402010618, v1027, v1027⟩,
  ⟨12402856766, 12402856768, v1044, v1044⟩,
  ⟨12404061155, 12404061157, v1068, v1068⟩,
  ⟨12404885817, 12404885819, v1085, v1085⟩]
def setOfPairs6 : List Pair := [
  ⟨12405814126, 12405814128, v1104, v1104⟩,
  ⟨12406556380, 12406556382, v1119, v1119⟩,
  ⟨12407187570, 12407187572, v1132, v1132⟩,
  ⟨12408468484, 12408468486, v1158, v1158⟩,
  ⟨12409446388, 12409446390, v1178, v1178⟩,
  ⟨12410020801, 12410020803, v1190, v1190⟩,
  ⟨12410536774, 12410536776, v1200, v1200⟩,
  ⟨12411398921, 12411398923, v1218, v1218⟩,
  ⟨12412392107, 12412392109, v1238, v1238⟩,
  ⟨12413392173, 12413392175, v1258, v1258⟩]
def setOfPairs7 : List Pair := [
  ⟨12414789491, 12414789493, v1287, v1287⟩,
  ⟨12415257297, 12415257299, v1296, v1296⟩,
  ⟨12416555206, 12416555208, v1323, v1323⟩,
  ⟨12417206890, 12417206892, v1336, v1336⟩,
  ⟨12417817142, 12417817144, v1348, v1348⟩,
  ⟨12418259744, 12418259746, v1357, v1357⟩,
  ⟨12419477755, 12419477757, v1382, v1382⟩,
  ⟨12420656500, 12420656502, v1406, v1406⟩,
  ⟨12421244931, 12421244933, v1418, v1418⟩,
  ⟨12421987378, 12421987380, v1433, v1433⟩]
def setOfPairs8 : List Pair := [
  ⟨12423256763, 12423256765, v1459, v1459⟩,
  ⟨12423782563, 12423782565, v1470, v1470⟩,
  ⟨12425101632, 12425101634, v1497, v1497⟩,
  ⟨12425930403, 12425930405, v1513, v1513⟩,
  ⟨12426674461, 12426674463, v1529, v1529⟩,
  ⟨12427749185, 12427749187, v1550, v1550⟩,
  ⟨12428205596, 12428205598, v1560, v1560⟩,
  ⟨12429145386, 12429145388, v1579, v1579⟩,
  ⟨12429937564, 12429937566, v1595, v1595⟩,
  ⟨12430860281, 12430860283, v1614, v1614⟩]
def setOfPairs9 : List Pair := [
  ⟨12431091675, 12431091677, v1618, v1618⟩,
  ⟨12433281055, 12433281057, v1663, v1663⟩,
  ⟨12433919545, 12433919547, v1676, v1676⟩,
  ⟨12434585820, 12434585822, v1689, v1689⟩,
  ⟨12435260701, 12435260703, v1703, v1703⟩,
  ⟨12436118606, 12436118608, v1721, v1721⟩,
  ⟨12437280055, 12437280057, v1744, v1744⟩,
  ⟨12437758966, 12437758968, v1754, v1754⟩,
  ⟨12438943796, 12438943798, v1778, v1778⟩,
  ⟨12439485457, 12439485459, v1789, v1789⟩]
def setOfPairs10 : List Pair := [
  ⟨12440481253, 12440481255, v1809, v1809⟩,
  ⟨12441282336, 12441282338, v1826, v1826⟩,
  ⟨12442211145, 12442211147, v1845, v1845⟩,
  ⟨12443180387, 12443180389, v1864, v1864⟩,
  ⟨12444563880, 12444563882, v1892, v1892⟩,
  ⟨12444958023, 12444958025, v1900, v1900⟩,
  ⟨12446340910, 12446340912, v1929, v1929⟩,
  ⟨12446558481, 12446558483, v1933, v1933⟩,
  ⟨12447332838, 12447332840, v1949, v1949⟩,
  ⟨12448292149, 12448292151, v1968, v1968⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109]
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
private theorem signs : data.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by
  simp only [data,List.all_append,signsPart0,signsPart1,signsPart2,signsPart3,signsPart4,signsPart5,signsPart6,signsPart7,signsPart8,signsPart9,signsPart10,Bool.true_and]

def raw : List (Nat × Nat) := [(12352888903,12352888905),
  (12353794222,12353794224),
  (12354899512,12354899514),
  (12356048081,12356048083),
  (12356644882,12356644884),
  (12357416708,12357416710),
  (12358671941,12358671943),
  (12359367900,12359367902),
  (12360592708,12360592710),
  (12360853827,12360853829),
  (12362115923,12362115925),
  (12362674297,12362674299),
  (12363560544,12363560546),
  (12364168878,12364168880),
  (12365089100,12365089102),
  (12366433071,12366433073),
  (12367659808,12367659810),
  (12368381303,12368381305),
  (12368952791,12368952793),
  (12369906658,12369906660),
  (12370264138,12370264140),
  (12371500363,12371500365),
  (12372643445,12372643447),
  (12373186341,12373186343),
  (12373933252,12373933254),
  (12374725730,12374725732),
  (12376297799,12376297801),
  (12376815923,12376815925),
  (12377472205,12377472207),
  (12379089490,12379089492),
  (12379601490,12379601492),
  (12380222115,12380222117),
  (12381272311,12381272313),
  (12381720785,12381720787),
  (12382394803,12382394805),
  (12383726221,12383726223),
  (12384605419,12384605421),
  (12385918439,12385918441),
  (12386514026,12386514028),
  (12387469051,12387469053),
  (12388065498,12388065500),
  (12389076166,12389076168),
  (12390058456,12390058458),
  (12390468854,12390468856),
  (12391750424,12391750426),
  (12392585666,12392585668),
  (12393250527,12393250529),
  (12393708594,12393708596),
  (12395132389,12395132391),
  (12396532925,12396532927),
  (12397265943,12397265945),
  (12397870538,12397870540),
  (12398486334,12398486336),
  (12399555555,12399555557),
  (12400458496,12400458498),
  (12400762327,12400762329),
  (12402010616,12402010618),
  (12402856766,12402856768),
  (12404061155,12404061157),
  (12404885817,12404885819),
  (12405814126,12405814128),
  (12406556380,12406556382),
  (12407187570,12407187572),
  (12408468484,12408468486),
  (12409446388,12409446390),
  (12410020801,12410020803),
  (12410536774,12410536776),
  (12411398921,12411398923),
  (12412392107,12412392109),
  (12413392173,12413392175),
  (12414789491,12414789493),
  (12415257297,12415257299),
  (12416555206,12416555208),
  (12417206890,12417206892),
  (12417817142,12417817144),
  (12418259744,12418259746),
  (12419477755,12419477757),
  (12420656500,12420656502),
  (12421244931,12421244933),
  (12421987378,12421987380),
  (12423256763,12423256765),
  (12423782563,12423782565),
  (12425101632,12425101634),
  (12425930403,12425930405),
  (12426674461,12426674463),
  (12427749185,12427749187),
  (12428205596,12428205598),
  (12429145386,12429145388),
  (12429937564,12429937566),
  (12430860281,12430860283),
  (12431091675,12431091677),
  (12433281055,12433281057),
  (12433919545,12433919547),
  (12434585820,12434585822),
  (12435260701,12435260703),
  (12436118606,12436118608),
  (12437280055,12437280057),
  (12437758966,12437758968),
  (12438943796,12438943798),
  (12439485457,12439485459),
  (12440481253,12440481255),
  (12441282336,12441282338),
  (12442211145,12442211147),
  (12443180387,12443180389),
  (12444563880,12444563882),
  (12444958023,12444958025),
  (12446340910,12446340912),
  (12446558481,12446558483),
  (12447332838,12447332840),
  (12448292149,12448292151)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G11780.ClosedWindow
