import Psi094.EM.G15276.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G15276.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G15276.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G15276 Generated.Psi094.EM.G15276.Core Generated.Psi094.EM.G15276.Phase3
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


def anc := _root_.Psi094.Tail.anchor 2 15
open Generated.Psi094.EM.G15276.Stencil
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
  ⟨16019062790, 16019062792, v35, v35⟩,
  ⟨16019572776, 16019572778, v45, v45⟩,
  ⟨16020040915, 16020040917, v54, v54⟩,
  ⟨16020983181, 16020983183, v74, v74⟩,
  ⟨16021499497, 16021499499, v84, v84⟩,
  ⟨16022673407, 16022673409, v108, v108⟩,
  ⟨16023047777, 16023047779, v116, v116⟩,
  ⟨16024242078, 16024242080, v140, v140⟩,
  ⟨16025152328, 16025152330, v158, v158⟩,
  ⟨16026287430, 16026287432, v181, v181⟩]
def setOfPairs1 : List Pair := [
  ⟨16027270624, 16027270626, v201, v201⟩,
  ⟨16027644540, 16027644542, v209, v209⟩,
  ⟨16028730318, 16028730320, v231, v231⟩,
  ⟨16029192224, 16029192226, v241, v241⟩,
  ⟨16030272354, 16030272356, v263, v263⟩,
  ⟨16031201350, 16031201352, v281, v281⟩,
  ⟨16032044199, 16032044201, v299, v299⟩,
  ⟨16032798524, 16032798526, v314, v314⟩,
  ⟨16033295697, 16033295699, v324, v324⟩,
  ⟨16033927290, 16033927292, v337, v337⟩]
def setOfPairs2 : List Pair := [
  ⟨16035463056, 16035463058, v368, v368⟩,
  ⟨16036634454, 16036634456, v392, v392⟩,
  ⟨16037245287, 16037245289, v404, v404⟩,
  ⟨16037766788, 16037766790, v415, v415⟩,
  ⟨16039093769, 16039093771, v442, v442⟩,
  ⟨16039564604, 16039564606, v452, v452⟩,
  ⟨16040219256, 16040219258, v465, v465⟩,
  ⟨16040898344, 16040898346, v479, v479⟩,
  ⟨16041908969, 16041908971, v499, v499⟩,
  ⟨16042767291, 16042767293, v517, v517⟩]
def setOfPairs3 : List Pair := [
  ⟨16044176473, 16044176475, v545, v545⟩,
  ⟨16044361225, 16044361227, v549, v549⟩,
  ⟨16045588396, 16045588398, v574, v574⟩,
  ⟨16046476477, 16046476479, v592, v592⟩,
  ⟨16047071171, 16047071173, v604, v604⟩,
  ⟨16048122065, 16048122067, v626, v626⟩,
  ⟨16049121396, 16049121398, v646, v646⟩,
  ⟨16049919705, 16049919707, v662, v662⟩,
  ⟨16050190386, 16050190388, v668, v668⟩,
  ⟨16051185256, 16051185258, v688, v688⟩]
def setOfPairs4 : List Pair := [
  ⟨16052125711, 16052125713, v707, v707⟩,
  ⟨16052863206, 16052863208, v722, v722⟩,
  ⟨16053508874, 16053508876, v735, v735⟩,
  ⟨16055248635, 16055248637, v771, v771⟩,
  ⟨16055893018, 16055893020, v784, v784⟩,
  ⟨16056830210, 16056830212, v803, v803⟩,
  ⟨16057263457, 16057263459, v812, v812⟩,
  ⟨16058133767, 16058133769, v829, v829⟩,
  ⟨16058474466, 16058474468, v836, v836⟩,
  ⟨16060117094, 16060117096, v870, v870⟩]
def setOfPairs5 : List Pair := [
  ⟨16060663268, 16060663270, v881, v881⟩,
  ⟨16061197997, 16061197999, v892, v892⟩,
  ⟨16062348910, 16062348912, v915, v915⟩,
  ⟨16063005335, 16063005337, v929, v929⟩,
  ⟨16064223936, 16064223938, v953, v953⟩,
  ⟨16064908214, 16064908216, v967, v967⟩,
  ⟨16065834531, 16065834533, v986, v986⟩,
  ⟨16066907818, 16066907820, v1008, v1008⟩,
  ⟨16067467274, 16067467276, v1019, v1019⟩,
  ⟨16068445123, 16068445125, v1039, v1039⟩]
def setOfPairs6 : List Pair := [
  ⟨16069242865, 16069242867, v1055, v1055⟩,
  ⟨16069617686, 16069617688, v1063, v1063⟩,
  ⟨16070552850, 16070552852, v1082, v1082⟩,
  ⟨16071130101, 16071130103, v1094, v1094⟩,
  ⟨16072631390, 16072631392, v1124, v1124⟩,
  ⟨16073796481, 16073796483, v1148, v1148⟩,
  ⟨16074228296, 16074228298, v1157, v1157⟩,
  ⟨16075065762, 16075065764, v1174, v1174⟩,
  ⟨16076026837, 16076026839, v1193, v1193⟩,
  ⟨16076814100, 16076814102, v1209, v1209⟩]
def setOfPairs7 : List Pair := [
  ⟨16077543089, 16077543091, v1224, v1224⟩,
  ⟨16078174208, 16078174210, v1237, v1237⟩,
  ⟨16079294896, 16079294898, v1260, v1260⟩,
  ⟨16080298268, 16080298270, v1280, v1280⟩,
  ⟨16080770441, 16080770443, v1290, v1290⟩,
  ⟨16081402113, 16081402115, v1303, v1303⟩,
  ⟨16082459979, 16082459981, v1324, v1324⟩,
  ⟨16083589984, 16083589986, v1347, v1347⟩,
  ⟨16084668701, 16084668703, v1369, v1369⟩,
  ⟨16085547565, 16085547567, v1387, v1387⟩]
def setOfPairs8 : List Pair := [
  ⟨16086275406, 16086275408, v1402, v1402⟩,
  ⟨16086579868, 16086579870, v1408, v1408⟩,
  ⟨16087826002, 16087826004, v1433, v1433⟩,
  ⟨16088278462, 16088278464, v1443, v1443⟩,
  ⟨16089056171, 16089056173, v1459, v1459⟩,
  ⟨16090301993, 16090301995, v1484, v1484⟩,
  ⟨16090856655, 16090856657, v1495, v1495⟩,
  ⟨16091825935, 16091825937, v1515, v1515⟩,
  ⟨16093354291, 16093354293, v1546, v1546⟩,
  ⟨16093890596, 16093890598, v1557, v1557⟩]
def setOfPairs9 : List Pair := [
  ⟨16094127318, 16094127320, v1562, v1562⟩,
  ⟨16095173545, 16095173547, v1583, v1583⟩,
  ⟨16096353562, 16096353564, v1607, v1607⟩,
  ⟨16097268338, 16097268340, v1626, v1626⟩,
  ⟨16097897137, 16097897139, v1638, v1638⟩,
  ⟨16098464633, 16098464635, v1650, v1650⟩,
  ⟨16099235070, 16099235072, v1666, v1666⟩,
  ⟨16100073396, 16100073398, v1683, v1683⟩,
  ⟨16101067094, 16101067096, v1703, v1703⟩,
  ⟨16102203829, 16102203831, v1726, v1726⟩]
def setOfPairs10 : List Pair := [
  ⟨16103166405, 16103166407, v1746, v1746⟩,
  ⟨16104125848, 16104125850, v1765, v1765⟩,
  ⟨16104829816, 16104829818, v1779, v1779⟩,
  ⟨16105278490, 16105278492, v1789, v1789⟩,
  ⟨16106291655, 16106291657, v1809, v1809⟩,
  ⟨16107069198, 16107069200, v1825, v1825⟩,
  ⟨16107493360, 16107493362, v1834, v1834⟩,
  ⟨16108973300, 16108973302, v1864, v1864⟩,
  ⟨16109578804, 16109578806, v1876, v1876⟩,
  ⟨16110473096, 16110473098, v1894, v1894⟩]
def setOfPairs11 : List Pair := [
  ⟨16111400520, 16111400522, v1913, v1913⟩,
  ⟨16111967720, 16111967722, v1925, v1925⟩,
  ⟨16113561797, 16113561799, v1957, v1957⟩,
  ⟨16113802478, 16113802480, v1962, v1962⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111, 112, 112, 113, 113]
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

def raw : List (Nat × Nat) := [(16019062790,16019062792),
  (16019572776,16019572778),
  (16020040915,16020040917),
  (16020983181,16020983183),
  (16021499497,16021499499),
  (16022673407,16022673409),
  (16023047777,16023047779),
  (16024242078,16024242080),
  (16025152328,16025152330),
  (16026287430,16026287432),
  (16027270624,16027270626),
  (16027644540,16027644542),
  (16028730318,16028730320),
  (16029192224,16029192226),
  (16030272354,16030272356),
  (16031201350,16031201352),
  (16032044199,16032044201),
  (16032798524,16032798526),
  (16033295697,16033295699),
  (16033927290,16033927292),
  (16035463056,16035463058),
  (16036634454,16036634456),
  (16037245287,16037245289),
  (16037766788,16037766790),
  (16039093769,16039093771),
  (16039564604,16039564606),
  (16040219256,16040219258),
  (16040898344,16040898346),
  (16041908969,16041908971),
  (16042767291,16042767293),
  (16044176473,16044176475),
  (16044361225,16044361227),
  (16045588396,16045588398),
  (16046476477,16046476479),
  (16047071171,16047071173),
  (16048122065,16048122067),
  (16049121396,16049121398),
  (16049919705,16049919707),
  (16050190386,16050190388),
  (16051185256,16051185258),
  (16052125711,16052125713),
  (16052863206,16052863208),
  (16053508874,16053508876),
  (16055248635,16055248637),
  (16055893018,16055893020),
  (16056830210,16056830212),
  (16057263457,16057263459),
  (16058133767,16058133769),
  (16058474466,16058474468),
  (16060117094,16060117096),
  (16060663268,16060663270),
  (16061197997,16061197999),
  (16062348910,16062348912),
  (16063005335,16063005337),
  (16064223936,16064223938),
  (16064908214,16064908216),
  (16065834531,16065834533),
  (16066907818,16066907820),
  (16067467274,16067467276),
  (16068445123,16068445125),
  (16069242865,16069242867),
  (16069617686,16069617688),
  (16070552850,16070552852),
  (16071130101,16071130103),
  (16072631390,16072631392),
  (16073796481,16073796483),
  (16074228296,16074228298),
  (16075065762,16075065764),
  (16076026837,16076026839),
  (16076814100,16076814102),
  (16077543089,16077543091),
  (16078174208,16078174210),
  (16079294896,16079294898),
  (16080298268,16080298270),
  (16080770441,16080770443),
  (16081402113,16081402115),
  (16082459979,16082459981),
  (16083589984,16083589986),
  (16084668701,16084668703),
  (16085547565,16085547567),
  (16086275406,16086275408),
  (16086579868,16086579870),
  (16087826002,16087826004),
  (16088278462,16088278464),
  (16089056171,16089056173),
  (16090301993,16090301995),
  (16090856655,16090856657),
  (16091825935,16091825937),
  (16093354291,16093354293),
  (16093890596,16093890598),
  (16094127318,16094127320),
  (16095173545,16095173547),
  (16096353562,16096353564),
  (16097268338,16097268340),
  (16097897137,16097897139),
  (16098464633,16098464635),
  (16099235070,16099235072),
  (16100073396,16100073398),
  (16101067094,16101067096),
  (16102203829,16102203831),
  (16103166405,16103166407),
  (16104125848,16104125850),
  (16104829816,16104829818),
  (16105278490,16105278492),
  (16106291655,16106291657),
  (16107069198,16107069200),
  (16107493360,16107493362),
  (16108973300,16108973302),
  (16109578804,16109578806),
  (16110473096,16110473098),
  (16111400520,16111400522),
  (16111967720,16111967722),
  (16113561797,16113561799),
  (16113802478,16113802480)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G15276.ClosedWindow
