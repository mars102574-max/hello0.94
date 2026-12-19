import Psi094.EM.G9480.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G9480.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G9480.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G9480 Generated.Psi094.EM.G9480.Core Generated.Psi094.EM.G9480.Phase3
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


def anc := _root_.Psi094.Tail.anchor 7 11
open Generated.Psi094.EM.G9480.Stencil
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
  ⟨9940747179, 9940747181, v19, v19⟩,
  ⟨9941699926, 9941699928, v38, v38⟩,
  ⟨9942429637, 9942429639, v53, v53⟩,
  ⟨9944368483, 9944368485, v93, v93⟩,
  ⟨9944912151, 9944912153, v104, v104⟩,
  ⟨9945366279, 9945366281, v113, v113⟩,
  ⟨9946533835, 9946533837, v137, v137⟩,
  ⟨9946824303, 9946824305, v142, v142⟩,
  ⟨9948066804, 9948066806, v168, v168⟩,
  ⟨9949001510, 9949001512, v187, v187⟩]
def setOfPairs1 : List Pair := [
  ⟨9949836774, 9949836776, v204, v204⟩,
  ⟨9950510457, 9950510459, v217, v217⟩,
  ⟨9952073391, 9952073393, v249, v249⟩,
  ⟨9952687383, 9952687385, v262, v262⟩,
  ⟨9953670438, 9953670440, v282, v282⟩,
  ⟨9954273365, 9954273367, v294, v294⟩,
  ⟨9955682656, 9955682658, v323, v323⟩,
  ⟨9956393198, 9956393200, v337, v337⟩,
  ⟨9957130970, 9957130972, v352, v352⟩,
  ⟨9958141626, 9958141628, v373, v373⟩]
def setOfPairs2 : List Pair := [
  ⟨9958594122, 9958594124, v382, v382⟩,
  ⟨9959323474, 9959323476, v397, v397⟩,
  ⟨9960567312, 9960567314, v422, v422⟩,
  ⟨9962096239, 9962096241, v453, v453⟩,
  ⟨9962748397, 9962748399, v466, v466⟩,
  ⟨9963487907, 9963487909, v482, v482⟩,
  ⟨9964662290, 9964662292, v505, v505⟩,
  ⟨9965248045, 9965248047, v517, v517⟩,
  ⟨9965943146, 9965943148, v531, v531⟩,
  ⟨9966805141, 9966805143, v549, v549⟩]
def setOfPairs3 : List Pair := [
  ⟨9967882840, 9967882842, v571, v571⟩,
  ⟨9969046692, 9969046694, v595, v595⟩,
  ⟨9969820239, 9969820241, v610, v610⟩,
  ⟨9969996542, 9969996544, v614, v614⟩,
  ⟨9971716496, 9971716498, v649, v649⟩,
  ⟨9972603212, 9972603214, v667, v667⟩,
  ⟨9973584077, 9973584079, v687, v687⟩,
  ⟨9974453589, 9974453591, v705, v705⟩,
  ⟨9975455000, 9975455002, v725, v725⟩,
  ⟨9975663315, 9975663317, v729, v729⟩]
def setOfPairs4 : List Pair := [
  ⟨9977005942, 9977005944, v757, v757⟩,
  ⟨9977550167, 9977550169, v768, v768⟩,
  ⟨9978299391, 9978299393, v783, v783⟩,
  ⟨9979557840, 9979557842, v808, v808⟩,
  ⟨9980767331, 9980767333, v833, v833⟩,
  ⟨9981898949, 9981898951, v856, v856⟩,
  ⟨9982458769, 9982458771, v867, v867⟩,
  ⟨9983314512, 9983314514, v885, v885⟩,
  ⟨9983662423, 9983662425, v892, v892⟩,
  ⟨9985501253, 9985501255, v929, v929⟩]
def setOfPairs5 : List Pair := [
  ⟨9985896781, 9985896783, v937, v937⟩,
  ⟨9986818330, 9986818332, v956, v956⟩,
  ⟨9987344563, 9987344565, v967, v967⟩,
  ⟨9988564590, 9988564592, v992, v992⟩,
  ⟨9989288603, 9989288605, v1006, v1006⟩,
  ⟨9990497566, 9990497568, v1031, v1031⟩,
  ⟨9991495244, 9991495246, v1051, v1051⟩,
  ⟨9992689870, 9992689872, v1076, v1076⟩,
  ⟨9993354940, 9993354942, v1089, v1089⟩,
  ⟨9994132964, 9994132966, v1105, v1105⟩]
def setOfPairs6 : List Pair := [
  ⟨9994633814, 9994633816, v1115, v1115⟩,
  ⟨9995734062, 9995734064, v1138, v1138⟩,
  ⟨9996324553, 9996324555, v1150, v1150⟩,
  ⟨9997618155, 9997618157, v1176, v1176⟩,
  ⟨9998567755, 9998567757, v1195, v1195⟩,
  ⟨9999440807, 9999440809, v1213, v1213⟩,
  ⟨10000535263, 10000535265, v1235, v1235⟩,
  ⟨10001144783, 10001144785, v1248, v1248⟩,
  ⟨10002558139, 10002558141, v1276, v1276⟩,
  ⟨10002906211, 10002906213, v1283, v1283⟩]
def setOfPairs7 : List Pair := [
  ⟨10003830482, 10003830484, v1302, v1302⟩,
  ⟨10005163122, 10005163124, v1329, v1329⟩,
  ⟨10005541908, 10005541910, v1337, v1337⟩,
  ⟨10006730117, 10006730119, v1361, v1361⟩,
  ⟨10006904010, 10006904012, v1365, v1365⟩,
  ⟨10007958924, 10007958926, v1386, v1386⟩,
  ⟨10009861749, 10009861751, v1425, v1425⟩,
  ⟨10010598789, 10010598791, v1440, v1440⟩,
  ⟨10011228497, 10011228499, v1453, v1453⟩,
  ⟨10012016193, 10012016195, v1469, v1469⟩]
def setOfPairs8 : List Pair := [
  ⟨10012966946, 10012966948, v1488, v1488⟩,
  ⟨10013925782, 10013925784, v1508, v1508⟩,
  ⟨10014212683, 10014212685, v1514, v1514⟩,
  ⟨10015790658, 10015790660, v1546, v1546⟩,
  ⟨10016385649, 10016385651, v1558, v1558⟩,
  ⟨10017104754, 10017104756, v1572, v1572⟩,
  ⟨10018555146, 10018555148, v1602, v1602⟩,
  ⟨10019282459, 10019282461, v1617, v1617⟩,
  ⟨10019946382, 10019946384, v1630, v1630⟩,
  ⟨10021275906, 10021275908, v1657, v1657⟩]
def setOfPairs9 : List Pair := [
  ⟨10022146878, 10022146880, v1675, v1675⟩,
  ⟨10023105826, 10023105828, v1694, v1694⟩,
  ⟨10023860045, 10023860047, v1710, v1710⟩,
  ⟨10024020609, 10024020611, v1713, v1713⟩,
  ⟨10025229903, 10025229905, v1738, v1738⟩,
  ⟨10026302155, 10026302157, v1759, v1759⟩,
  ⟨10027107782, 10027107784, v1776, v1776⟩,
  ⟨10028337053, 10028337055, v1801, v1801⟩,
  ⟨10029568188, 10029568190, v1826, v1826⟩,
  ⟨10030383648, 10030383650, v1843, v1843⟩]
def setOfPairs10 : List Pair := [
  ⟨10030676415, 10030676417, v1848, v1848⟩,
  ⟨10031815471, 10031815473, v1872, v1872⟩,
  ⟨10032440324, 10032440326, v1884, v1884⟩,
  ⟨10033740000, 10033740002, v1911, v1911⟩,
  ⟨10034618127, 10034618129, v1929, v1929⟩,
  ⟨10035168991, 10035168993, v1940, v1940⟩,
  ⟨10036157701, 10036157703, v1960, v1960⟩,
  ⟨10036836295, 10036836297, v1974, v1974⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107]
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

def raw : List (Nat × Nat) := [(9940747179,9940747181),
  (9941699926,9941699928),
  (9942429637,9942429639),
  (9944368483,9944368485),
  (9944912151,9944912153),
  (9945366279,9945366281),
  (9946533835,9946533837),
  (9946824303,9946824305),
  (9948066804,9948066806),
  (9949001510,9949001512),
  (9949836774,9949836776),
  (9950510457,9950510459),
  (9952073391,9952073393),
  (9952687383,9952687385),
  (9953670438,9953670440),
  (9954273365,9954273367),
  (9955682656,9955682658),
  (9956393198,9956393200),
  (9957130970,9957130972),
  (9958141626,9958141628),
  (9958594122,9958594124),
  (9959323474,9959323476),
  (9960567312,9960567314),
  (9962096239,9962096241),
  (9962748397,9962748399),
  (9963487907,9963487909),
  (9964662290,9964662292),
  (9965248045,9965248047),
  (9965943146,9965943148),
  (9966805141,9966805143),
  (9967882840,9967882842),
  (9969046692,9969046694),
  (9969820239,9969820241),
  (9969996542,9969996544),
  (9971716496,9971716498),
  (9972603212,9972603214),
  (9973584077,9973584079),
  (9974453589,9974453591),
  (9975455000,9975455002),
  (9975663315,9975663317),
  (9977005942,9977005944),
  (9977550167,9977550169),
  (9978299391,9978299393),
  (9979557840,9979557842),
  (9980767331,9980767333),
  (9981898949,9981898951),
  (9982458769,9982458771),
  (9983314512,9983314514),
  (9983662423,9983662425),
  (9985501253,9985501255),
  (9985896781,9985896783),
  (9986818330,9986818332),
  (9987344563,9987344565),
  (9988564590,9988564592),
  (9989288603,9989288605),
  (9990497566,9990497568),
  (9991495244,9991495246),
  (9992689870,9992689872),
  (9993354940,9993354942),
  (9994132964,9994132966),
  (9994633814,9994633816),
  (9995734062,9995734064),
  (9996324553,9996324555),
  (9997618155,9997618157),
  (9998567755,9998567757),
  (9999440807,9999440809),
  (10000535263,10000535265),
  (10001144783,10001144785),
  (10002558139,10002558141),
  (10002906211,10002906213),
  (10003830482,10003830484),
  (10005163122,10005163124),
  (10005541908,10005541910),
  (10006730117,10006730119),
  (10006904010,10006904012),
  (10007958924,10007958926),
  (10009861749,10009861751),
  (10010598789,10010598791),
  (10011228497,10011228499),
  (10012016193,10012016195),
  (10012966946,10012966948),
  (10013925782,10013925784),
  (10014212683,10014212685),
  (10015790658,10015790660),
  (10016385649,10016385651),
  (10017104754,10017104756),
  (10018555146,10018555148),
  (10019282459,10019282461),
  (10019946382,10019946384),
  (10021275906,10021275908),
  (10022146878,10022146880),
  (10023105826,10023105828),
  (10023860045,10023860047),
  (10024020609,10024020611),
  (10025229903,10025229905),
  (10026302155,10026302157),
  (10027107782,10027107784),
  (10028337053,10028337055),
  (10029568188,10029568190),
  (10030383648,10030383650),
  (10030676415,10030676417),
  (10031815471,10031815473),
  (10032440324,10032440326),
  (10033740000,10033740002),
  (10034618127,10034618129),
  (10035168991,10035168993),
  (10036157701,10036157703),
  (10036836295,10036836297)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G9480.ClosedWindow
