import Psi094.EM.G8376.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G8376.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G8376.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G8376 Generated.Psi094.EM.G8376.Core Generated.Psi094.EM.G8376.Phase3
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
open Generated.Psi094.EM.G8376.Stencil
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
  ⟨8783884226, 8783884228, v34, v34⟩,
  ⟨8784332074, 8784332076, v44, v44⟩,
  ⟨8785861017, 8785861019, v75, v75⟩,
  ⟨8786506521, 8786506523, v88, v88⟩,
  ⟨8787650127, 8787650129, v111, v111⟩,
  ⟨8788079965, 8788079967, v120, v120⟩,
  ⟨8788706947, 8788706949, v133, v133⟩,
  ⟨8790113517, 8790113519, v161, v161⟩,
  ⟨8790634859, 8790634861, v172, v172⟩,
  ⟨8791516265, 8791516267, v190, v190⟩]
def setOfPairs1 : List Pair := [
  ⟨8793380215, 8793380217, v228, v228⟩,
  ⟨8794109926, 8794109928, v242, v242⟩,
  ⟨8794658914, 8794658916, v254, v254⟩,
  ⟨8795665021, 8795665023, v274, v274⟩,
  ⟨8796121897, 8796121899, v283, v283⟩,
  ⟨8797327399, 8797327401, v308, v308⟩,
  ⟨8798646351, 8798646353, v335, v335⟩,
  ⟨8798963781, 8798963783, v341, v341⟩,
  ⟨8799862242, 8799862244, v359, v359⟩,
  ⟨8800964059, 8800964061, v382, v382⟩]
def setOfPairs2 : List Pair := [
  ⟨8801798058, 8801798060, v399, v399⟩,
  ⟨8803066213, 8803066215, v425, v425⟩,
  ⟨8804093848, 8804093850, v446, v446⟩,
  ⟨8804847295, 8804847297, v461, v461⟩,
  ⟨8805733145, 8805733147, v479, v479⟩,
  ⟨8806717944, 8806717946, v499, v499⟩,
  ⟨8807540485, 8807540487, v516, v516⟩,
  ⟨8807758723, 8807758725, v520, v520⟩,
  ⟨8808866805, 8808866807, v543, v543⟩,
  ⟨8810210261, 8810210263, v570, v570⟩]
def setOfPairs3 : List Pair := [
  ⟨8811485207, 8811485209, v596, v596⟩,
  ⟨8812038124, 8812038126, v607, v607⟩,
  ⟨8813007904, 8813007906, v627, v627⟩,
  ⟨8814020730, 8814020732, v648, v648⟩,
  ⟨8814926867, 8814926869, v666, v666⟩,
  ⟨8815467417, 8815467419, v677, v677⟩,
  ⟨8816774624, 8816774626, v704, v704⟩,
  ⟨8817400858, 8817400860, v716, v716⟩,
  ⟨8818631616, 8818631618, v741, v741⟩,
  ⟨8818907142, 8818907144, v747, v747⟩]
def setOfPairs4 : List Pair := [
  ⟨8819839476, 8819839478, v766, v766⟩,
  ⟨8821286257, 8821286259, v795, v795⟩,
  ⟨8822383946, 8822383948, v818, v818⟩,
  ⟨8823539971, 8823539973, v841, v841⟩,
  ⟨8824190139, 8824190141, v854, v854⟩,
  ⟨8824525426, 8824525428, v861, v861⟩,
  ⟨8825694458, 8825694460, v885, v885⟩,
  ⟨8826447752, 8826447754, v900, v900⟩,
  ⟨8827465617, 8827465619, v921, v921⟩,
  ⟨8828558097, 8828558099, v943, v943⟩]
def setOfPairs5 : List Pair := [
  ⟨8829015423, 8829015425, v953, v953⟩,
  ⟨8830591581, 8830591583, v985, v985⟩,
  ⟨8831503986, 8831503988, v1003, v1003⟩,
  ⟨8832407985, 8832407987, v1022, v1022⟩,
  ⟨8832563610, 8832563612, v1025, v1025⟩,
  ⟨8834515962, 8834515964, v1065, v1065⟩,
  ⟨8835133319, 8835133321, v1077, v1077⟩,
  ⟨8835602806, 8835602808, v1087, v1087⟩,
  ⟨8836647064, 8836647066, v1108, v1108⟩,
  ⟨8837418002, 8837418004, v1124, v1124⟩]
def setOfPairs6 : List Pair := [
  ⟨8838053709, 8838053711, v1136, v1136⟩,
  ⟨8839491333, 8839491335, v1166, v1166⟩,
  ⟨8840729854, 8840729856, v1191, v1191⟩,
  ⟨8841546023, 8841546025, v1208, v1208⟩,
  ⟨8842616198, 8842616200, v1229, v1229⟩,
  ⟨8842969066, 8842969068, v1236, v1236⟩,
  ⟨8844125584, 8844125586, v1260, v1260⟩,
  ⟨8844799520, 8844799522, v1274, v1274⟩,
  ⟨8845589358, 8845589360, v1290, v1290⟩,
  ⟨8846881768, 8846881770, v1316, v1316⟩]
def setOfPairs7 : List Pair := [
  ⟨8847769752, 8847769754, v1334, v1334⟩,
  ⟨8848494043, 8848494045, v1349, v1349⟩,
  ⟨8849226940, 8849226942, v1364, v1364⟩,
  ⟨8850634173, 8850634175, v1392, v1392⟩,
  ⟨8851743965, 8851743967, v1415, v1415⟩,
  ⟨8852437779, 8852437781, v1429, v1429⟩,
  ⟨8853320499, 8853320501, v1447, v1447⟩,
  ⟨8854028270, 8854028272, v1461, v1461⟩,
  ⟨8855244819, 8855244821, v1486, v1486⟩,
  ⟨8855584760, 8855584762, v1493, v1493⟩]
def setOfPairs8 : List Pair := [
  ⟨8856468297, 8856468299, v1511, v1511⟩,
  ⟨8857423196, 8857423198, v1531, v1531⟩,
  ⟨8859035029, 8859035031, v1563, v1563⟩,
  ⟨8859938736, 8859938738, v1582, v1582⟩,
  ⟨8860645930, 8860645932, v1596, v1596⟩,
  ⟨8861527363, 8861527365, v1614, v1614⟩,
  ⟨8862220790, 8862220792, v1628, v1628⟩,
  ⟨8863116728, 8863116730, v1646, v1646⟩,
  ⟨8864494302, 8864494304, v1674, v1674⟩,
  ⟨8865065827, 8865065829, v1686, v1686⟩]
def setOfPairs9 : List Pair := [
  ⟨8865845466, 8865845468, v1702, v1702⟩,
  ⟨8866425419, 8866425421, v1714, v1714⟩,
  ⟨8868076646, 8868076648, v1747, v1747⟩,
  ⟨8868420603, 8868420605, v1754, v1754⟩,
  ⟨8869986070, 8869986072, v1786, v1786⟩,
  ⟨8870761403, 8870761405, v1802, v1802⟩,
  ⟨8871911241, 8871911243, v1825, v1825⟩,
  ⟨8872591745, 8872591747, v1839, v1839⟩,
  ⟨8873123392, 8873123394, v1850, v1850⟩,
  ⟨8873728098, 8873728100, v1862, v1862⟩]
def setOfPairs10 : List Pair := [
  ⟨8875041881, 8875041883, v1889, v1889⟩,
  ⟨8876068482, 8876068484, v1910, v1910⟩,
  ⟨8876759460, 8876759462, v1924, v1924⟩,
  ⟨8878110891, 8878110893, v1951, v1951⟩,
  ⟨8878959498, 8878959500, v1969, v1969⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104]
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

def raw : List (Nat × Nat) := [(8783884226,8783884228),
  (8784332074,8784332076),
  (8785861017,8785861019),
  (8786506521,8786506523),
  (8787650127,8787650129),
  (8788079965,8788079967),
  (8788706947,8788706949),
  (8790113517,8790113519),
  (8790634859,8790634861),
  (8791516265,8791516267),
  (8793380215,8793380217),
  (8794109926,8794109928),
  (8794658914,8794658916),
  (8795665021,8795665023),
  (8796121897,8796121899),
  (8797327399,8797327401),
  (8798646351,8798646353),
  (8798963781,8798963783),
  (8799862242,8799862244),
  (8800964059,8800964061),
  (8801798058,8801798060),
  (8803066213,8803066215),
  (8804093848,8804093850),
  (8804847295,8804847297),
  (8805733145,8805733147),
  (8806717944,8806717946),
  (8807540485,8807540487),
  (8807758723,8807758725),
  (8808866805,8808866807),
  (8810210261,8810210263),
  (8811485207,8811485209),
  (8812038124,8812038126),
  (8813007904,8813007906),
  (8814020730,8814020732),
  (8814926867,8814926869),
  (8815467417,8815467419),
  (8816774624,8816774626),
  (8817400858,8817400860),
  (8818631616,8818631618),
  (8818907142,8818907144),
  (8819839476,8819839478),
  (8821286257,8821286259),
  (8822383946,8822383948),
  (8823539971,8823539973),
  (8824190139,8824190141),
  (8824525426,8824525428),
  (8825694458,8825694460),
  (8826447752,8826447754),
  (8827465617,8827465619),
  (8828558097,8828558099),
  (8829015423,8829015425),
  (8830591581,8830591583),
  (8831503986,8831503988),
  (8832407985,8832407987),
  (8832563610,8832563612),
  (8834515962,8834515964),
  (8835133319,8835133321),
  (8835602806,8835602808),
  (8836647064,8836647066),
  (8837418002,8837418004),
  (8838053709,8838053711),
  (8839491333,8839491335),
  (8840729854,8840729856),
  (8841546023,8841546025),
  (8842616198,8842616200),
  (8842969066,8842969068),
  (8844125584,8844125586),
  (8844799520,8844799522),
  (8845589358,8845589360),
  (8846881768,8846881770),
  (8847769752,8847769754),
  (8848494043,8848494045),
  (8849226940,8849226942),
  (8850634173,8850634175),
  (8851743965,8851743967),
  (8852437779,8852437781),
  (8853320499,8853320501),
  (8854028270,8854028272),
  (8855244819,8855244821),
  (8855584760,8855584762),
  (8856468297,8856468299),
  (8857423196,8857423198),
  (8859035029,8859035031),
  (8859938736,8859938738),
  (8860645930,8860645932),
  (8861527363,8861527365),
  (8862220790,8862220792),
  (8863116728,8863116730),
  (8864494302,8864494304),
  (8865065827,8865065829),
  (8865845466,8865845468),
  (8866425419,8866425421),
  (8868076646,8868076648),
  (8868420603,8868420605),
  (8869986070,8869986072),
  (8870761403,8870761405),
  (8871911241,8871911243),
  (8872591745,8872591747),
  (8873123392,8873123394),
  (8873728098,8873728100),
  (8875041881,8875041883),
  (8876068482,8876068484),
  (8876759460,8876759462),
  (8878110891,8878110893),
  (8878959498,8878959500)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G8376.ClosedWindow
