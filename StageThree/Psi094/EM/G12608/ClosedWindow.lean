import Psi094.EM.G12608.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G12608.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G12608.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G12608 Generated.Psi094.EM.G12608.Core Generated.Psi094.EM.G12608.Phase3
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
open Generated.Psi094.EM.G12608.Stencil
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
  ⟨13221582415, 13221582417, v37, v37⟩,
  ⟨13222769906, 13222769908, v61, v61⟩,
  ⟨13223674827, 13223674829, v80, v80⟩,
  ⟨13224519439, 13224519441, v97, v97⟩,
  ⟨13225546656, 13225546658, v118, v118⟩,
  ⟨13225770732, 13225770734, v122, v122⟩,
  ⟨13227000749, 13227000751, v147, v147⟩,
  ⟨13227572937, 13227572939, v159, v159⟩,
  ⟨13228261982, 13228261984, v173, v173⟩,
  ⟨13229291918, 13229291920, v194, v194⟩]
def setOfPairs1 : List Pair := [
  ⟨13230213602, 13230213604, v213, v213⟩,
  ⟨13231534348, 13231534350, v239, v239⟩,
  ⟨13232546737, 13232546739, v260, v260⟩,
  ⟨13232947661, 13232947663, v268, v268⟩,
  ⟨13233703642, 13233703644, v284, v284⟩,
  ⟨13234556512, 13234556514, v301, v301⟩,
  ⟨13235845251, 13235845253, v327, v327⟩,
  ⟨13236715009, 13236715011, v345, v345⟩,
  ⟨13237051385, 13237051387, v352, v352⟩,
  ⟨13237818968, 13237818970, v367, v367⟩]
def setOfPairs2 : List Pair := [
  ⟨13239028248, 13239028250, v392, v392⟩,
  ⟨13239621762, 13239621764, v404, v404⟩,
  ⟨13240563334, 13240563336, v423, v423⟩,
  ⟨13241891717, 13241891719, v450, v450⟩,
  ⟨13242905423, 13242905425, v471, v471⟩,
  ⟨13243538977, 13243538979, v484, v484⟩,
  ⟨13244457911, 13244457913, v502, v502⟩,
  ⟨13245068193, 13245068195, v515, v515⟩,
  ⟨13245484585, 13245484587, v523, v523⟩,
  ⟨13246828574, 13246828576, v551, v551⟩]
def setOfPairs3 : List Pair := [
  ⟨13247398330, 13247398332, v562, v562⟩,
  ⟨13248598947, 13248598949, v587, v587⟩,
  ⟨13249435717, 13249435719, v604, v604⟩,
  ⟨13250235587, 13250235589, v620, v620⟩,
  ⟨13251177954, 13251177956, v639, v639⟩,
  ⟨13252318602, 13252318604, v662, v662⟩,
  ⟨13252967774, 13252967776, v675, v675⟩,
  ⟨13253715720, 13253715722, v691, v691⟩,
  ⟨13254667458, 13254667460, v710, v710⟩,
  ⟨13255778384, 13255778386, v733, v733⟩]
def setOfPairs4 : List Pair := [
  ⟨13256242411, 13256242413, v742, v742⟩,
  ⟨13256977464, 13256977466, v757, v757⟩,
  ⟨13257802577, 13257802579, v774, v774⟩,
  ⟨13258338521, 13258338523, v785, v785⟩,
  ⟨13260525546, 13260525548, v829, v829⟩,
  ⟨13260826236, 13260826238, v835, v835⟩,
  ⟨13261581640, 13261581642, v851, v851⟩,
  ⟨13262636183, 13262636185, v872, v872⟩,
  ⟨13263281830, 13263281832, v885, v885⟩,
  ⟨13264056487, 13264056489, v901, v901⟩]
def setOfPairs5 : List Pair := [
  ⟨13264790294, 13264790296, v916, v916⟩,
  ⟨13266025516, 13266025518, v941, v941⟩,
  ⟨13266469085, 13266469087, v950, v950⟩,
  ⟨13267711778, 13267711780, v975, v975⟩,
  ⟨13268119738, 13268119740, v984, v984⟩,
  ⟨13269707244, 13269707246, v1016, v1016⟩,
  ⟨13269950918, 13269950920, v1021, v1021⟩,
  ⟨13271080852, 13271080854, v1044, v1044⟩,
  ⟨13272490278, 13272490280, v1073, v1073⟩,
  ⟨13272895571, 13272895573, v1081, v1081⟩]
def setOfPairs6 : List Pair := [
  ⟨13273858121, 13273858123, v1101, v1101⟩,
  ⟨13274443206, 13274443208, v1112, v1112⟩,
  ⟨13274889476, 13274889478, v1121, v1121⟩,
  ⟨13276258128, 13276258130, v1149, v1149⟩,
  ⟨13276839071, 13276839073, v1161, v1161⟩,
  ⟨13277880839, 13277880841, v1182, v1182⟩,
  ⟨13278952813, 13278952815, v1204, v1204⟩,
  ⟨13280321368, 13280321370, v1232, v1232⟩,
  ⟨13280736408, 13280736410, v1240, v1240⟩,
  ⟨13281396589, 13281396591, v1254, v1254⟩]
def setOfPairs7 : List Pair := [
  ⟨13282110270, 13282110272, v1268, v1268⟩,
  ⟨13283309239, 13283309241, v1293, v1293⟩,
  ⟨13283988177, 13283988179, v1307, v1307⟩,
  ⟨13285122509, 13285122511, v1330, v1330⟩,
  ⟨13285721529, 13285721531, v1342, v1342⟩,
  ⟨13286364680, 13286364682, v1355, v1355⟩,
  ⟨13287133382, 13287133384, v1371, v1371⟩,
  ⟨13288413806, 13288413808, v1397, v1397⟩,
  ⟨13289467717, 13289467719, v1418, v1418⟩,
  ⟨13290665621, 13290665623, v1442, v1442⟩]
def setOfPairs8 : List Pair := [
  ⟨13291050102, 13291050104, v1450, v1450⟩,
  ⟨13291739757, 13291739759, v1464, v1464⟩,
  ⟨13292945700, 13292945702, v1489, v1489⟩,
  ⟨13293541935, 13293541937, v1501, v1501⟩,
  ⟨13294254442, 13294254444, v1515, v1515⟩,
  ⟨13294685835, 13294685837, v1524, v1524⟩,
  ⟨13296289641, 13296289643, v1557, v1557⟩,
  ⟨13297164867, 13297164869, v1575, v1575⟩,
  ⟨13298013082, 13298013084, v1592, v1592⟩,
  ⟨13298861019, 13298861021, v1609, v1609⟩]
def setOfPairs9 : List Pair := [
  ⟨13299666439, 13299666441, v1626, v1626⟩,
  ⟨13300529827, 13300529829, v1643, v1643⟩,
  ⟨13301728867, 13301728869, v1668, v1668⟩,
  ⟨13302117202, 13302117204, v1675, v1675⟩,
  ⟨13303184336, 13303184338, v1697, v1697⟩,
  ⟨13303912843, 13303912845, v1712, v1712⟩,
  ⟨13304724927, 13304724929, v1728, v1728⟩,
  ⟨13305359952, 13305359954, v1741, v1741⟩,
  ⟨13306234229, 13306234231, v1759, v1759⟩,
  ⟨13307563590, 13307563592, v1786, v1786⟩]
def setOfPairs10 : List Pair := [
  ⟨13308576639, 13308576641, v1807, v1807⟩,
  ⟨13309702018, 13309702020, v1830, v1830⟩,
  ⟨13310157094, 13310157096, v1839, v1839⟩,
  ⟨13310850410, 13310850412, v1853, v1853⟩,
  ⟨13311599201, 13311599203, v1868, v1868⟩,
  ⟨13312263714, 13312263716, v1882, v1882⟩,
  ⟨13313704360, 13313704362, v1911, v1911⟩,
  ⟨13314414040, 13314414042, v1926, v1926⟩,
  ⟨13314843328, 13314843330, v1934, v1934⟩,
  ⟨13315960656, 13315960658, v1957, v1957⟩]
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

def raw : List (Nat × Nat) := [(13221582415,13221582417),
  (13222769906,13222769908),
  (13223674827,13223674829),
  (13224519439,13224519441),
  (13225546656,13225546658),
  (13225770732,13225770734),
  (13227000749,13227000751),
  (13227572937,13227572939),
  (13228261982,13228261984),
  (13229291918,13229291920),
  (13230213602,13230213604),
  (13231534348,13231534350),
  (13232546737,13232546739),
  (13232947661,13232947663),
  (13233703642,13233703644),
  (13234556512,13234556514),
  (13235845251,13235845253),
  (13236715009,13236715011),
  (13237051385,13237051387),
  (13237818968,13237818970),
  (13239028248,13239028250),
  (13239621762,13239621764),
  (13240563334,13240563336),
  (13241891717,13241891719),
  (13242905423,13242905425),
  (13243538977,13243538979),
  (13244457911,13244457913),
  (13245068193,13245068195),
  (13245484585,13245484587),
  (13246828574,13246828576),
  (13247398330,13247398332),
  (13248598947,13248598949),
  (13249435717,13249435719),
  (13250235587,13250235589),
  (13251177954,13251177956),
  (13252318602,13252318604),
  (13252967774,13252967776),
  (13253715720,13253715722),
  (13254667458,13254667460),
  (13255778384,13255778386),
  (13256242411,13256242413),
  (13256977464,13256977466),
  (13257802577,13257802579),
  (13258338521,13258338523),
  (13260525546,13260525548),
  (13260826236,13260826238),
  (13261581640,13261581642),
  (13262636183,13262636185),
  (13263281830,13263281832),
  (13264056487,13264056489),
  (13264790294,13264790296),
  (13266025516,13266025518),
  (13266469085,13266469087),
  (13267711778,13267711780),
  (13268119738,13268119740),
  (13269707244,13269707246),
  (13269950918,13269950920),
  (13271080852,13271080854),
  (13272490278,13272490280),
  (13272895571,13272895573),
  (13273858121,13273858123),
  (13274443206,13274443208),
  (13274889476,13274889478),
  (13276258128,13276258130),
  (13276839071,13276839073),
  (13277880839,13277880841),
  (13278952813,13278952815),
  (13280321368,13280321370),
  (13280736408,13280736410),
  (13281396589,13281396591),
  (13282110270,13282110272),
  (13283309239,13283309241),
  (13283988177,13283988179),
  (13285122509,13285122511),
  (13285721529,13285721531),
  (13286364680,13286364682),
  (13287133382,13287133384),
  (13288413806,13288413808),
  (13289467717,13289467719),
  (13290665621,13290665623),
  (13291050102,13291050104),
  (13291739757,13291739759),
  (13292945700,13292945702),
  (13293541935,13293541937),
  (13294254442,13294254444),
  (13294685835,13294685837),
  (13296289641,13296289643),
  (13297164867,13297164869),
  (13298013082,13298013084),
  (13298861019,13298861021),
  (13299666439,13299666441),
  (13300529827,13300529829),
  (13301728867,13301728869),
  (13302117202,13302117204),
  (13303184336,13303184338),
  (13303912843,13303912845),
  (13304724927,13304724929),
  (13305359952,13305359954),
  (13306234229,13306234231),
  (13307563590,13307563592),
  (13308576639,13308576641),
  (13309702018,13309702020),
  (13310157094,13310157096),
  (13310850410,13310850412),
  (13311599201,13311599203),
  (13312263714,13312263716),
  (13313704360,13313704362),
  (13314414040,13314414042),
  (13314843328,13314843330),
  (13315960656,13315960658)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G12608.ClosedWindow
