import Psi094.EM.G15828.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G15828.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G15828.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G15828 Generated.Psi094.EM.G15828.Core Generated.Psi094.EM.G15828.Phase3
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


def anc := _root_.Psi094.Tail.anchor 18 5
open Generated.Psi094.EM.G15828.Stencil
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
  ⟨16597081631, 16597081633, v18, v18⟩,
  ⟨16597660438, 16597660440, v30, v30⟩,
  ⟨16598510655, 16598510657, v47, v47⟩,
  ⟨16599275520, 16599275522, v63, v63⟩,
  ⟨16600297131, 16600297133, v84, v84⟩,
  ⟨16601423260, 16601423262, v107, v107⟩,
  ⟨16601842565, 16601842567, v115, v115⟩,
  ⟨16602563423, 16602563425, v130, v130⟩,
  ⟨16602912145, 16602912147, v137, v137⟩,
  ⟨16604560398, 16604560400, v170, v170⟩]
def setOfPairs1 : List Pair := [
  ⟨16604873634, 16604873636, v177, v177⟩,
  ⟨16606370946, 16606370948, v207, v207⟩,
  ⟨16607106331, 16607106333, v222, v222⟩,
  ⟨16608268646, 16608268648, v246, v246⟩,
  ⟨16608567806, 16608567808, v252, v252⟩,
  ⟨16609626722, 16609626724, v274, v274⟩,
  ⟨16609998474, 16609998476, v281, v281⟩,
  ⟨16610755820, 16610755822, v297, v297⟩,
  ⟨16611989062, 16611989064, v322, v322⟩,
  ⟨16612946649, 16612946651, v341, v341⟩]
def setOfPairs2 : List Pair := [
  ⟨16613400973, 16613400975, v350, v350⟩,
  ⟨16614399993, 16614399995, v371, v371⟩,
  ⟨16615546860, 16615546862, v394, v394⟩,
  ⟨16616014687, 16616014689, v404, v404⟩,
  ⟨16617229654, 16617229656, v428, v428⟩,
  ⟨16618084452, 16618084454, v446, v446⟩,
  ⟨16618904027, 16618904029, v462, v462⟩,
  ⟨16619419764, 16619419766, v473, v473⟩,
  ⟨16620418610, 16620418612, v493, v493⟩,
  ⟨16621234105, 16621234107, v510, v510⟩]
def setOfPairs3 : List Pair := [
  ⟨16621946298, 16621946300, v524, v524⟩,
  ⟨16622348257, 16622348259, v532, v532⟩,
  ⟨16623381445, 16623381447, v553, v553⟩,
  ⟨16625095667, 16625095669, v588, v588⟩,
  ⟨16625932689, 16625932691, v605, v605⟩,
  ⟨16626212902, 16626212904, v611, v611⟩,
  ⟨16627089556, 16627089558, v629, v629⟩,
  ⟨16627995523, 16627995525, v647, v647⟩,
  ⟨16628639752, 16628639754, v660, v660⟩,
  ⟨16629911827, 16629911829, v686, v686⟩]
def setOfPairs4 : List Pair := [
  ⟨16630166191, 16630166193, v691, v691⟩,
  ⟨16631252254, 16631252256, v714, v714⟩,
  ⟨16632169935, 16632169937, v732, v732⟩,
  ⟨16632794751, 16632794753, v745, v745⟩,
  ⟨16633590567, 16633590569, v761, v761⟩,
  ⟨16635040373, 16635040375, v791, v791⟩,
  ⟨16635347449, 16635347451, v797, v797⟩,
  ⟨16636694833, 16636694835, v824, v824⟩,
  ⟨16637516036, 16637516038, v841, v841⟩,
  ⟨16638244304, 16638244306, v856, v856⟩]
def setOfPairs5 : List Pair := [
  ⟨16638763645, 16638763647, v866, v866⟩,
  ⟨16639511979, 16639511981, v882, v882⟩,
  ⟨16640193318, 16640193320, v895, v895⟩,
  ⟨16641201669, 16641201671, v916, v916⟩,
  ⟨16642276455, 16642276457, v938, v938⟩,
  ⟨16643126882, 16643126884, v955, v955⟩,
  ⟨16643922183, 16643922185, v971, v971⟩,
  ⟨16645086454, 16645086456, v995, v995⟩,
  ⟨16646079019, 16646079021, v1015, v1015⟩,
  ⟨16646260874, 16646260876, v1019, v1019⟩]
def setOfPairs6 : List Pair := [
  ⟨16646918783, 16646918785, v1032, v1032⟩,
  ⟨16648420069, 16648420071, v1063, v1063⟩,
  ⟨16649099239, 16649099241, v1077, v1077⟩,
  ⟨16649676587, 16649676589, v1088, v1088⟩,
  ⟨16650745883, 16650745885, v1110, v1110⟩,
  ⟨16651095081, 16651095083, v1117, v1117⟩,
  ⟨16651874710, 16651874712, v1133, v1133⟩,
  ⟨16653308775, 16653308777, v1162, v1162⟩,
  ⟨16654299896, 16654299898, v1182, v1182⟩,
  ⟨16655293086, 16655293088, v1203, v1203⟩]
def setOfPairs7 : List Pair := [
  ⟨16655862188, 16655862190, v1214, v1214⟩,
  ⟨16656439039, 16656439041, v1226, v1226⟩,
  ⟨16657563273, 16657563275, v1249, v1249⟩,
  ⟨16657906648, 16657906650, v1256, v1256⟩,
  ⟨16659115677, 16659115679, v1280, v1280⟩,
  ⟨16659555784, 16659555786, v1289, v1289⟩,
  ⟨16660509034, 16660509036, v1309, v1309⟩,
  ⟨16661732343, 16661732345, v1334, v1334⟩,
  ⟨16662608384, 16662608386, v1351, v1351⟩,
  ⟨16663370435, 16663370437, v1367, v1367⟩]
def setOfPairs8 : List Pair := [
  ⟨16663925384, 16663925386, v1378, v1378⟩,
  ⟨16665009505, 16665009507, v1400, v1400⟩,
  ⟨16666192940, 16666192942, v1424, v1424⟩,
  ⟨16666701290, 16666701292, v1435, v1435⟩,
  ⟨16667516779, 16667516781, v1451, v1451⟩,
  ⟨16668161061, 16668161063, v1464, v1464⟩,
  ⟨16669049974, 16669049976, v1483, v1483⟩,
  ⟨16669806177, 16669806179, v1498, v1498⟩,
  ⟨16670477069, 16670477071, v1512, v1512⟩,
  ⟨16671477300, 16671477302, v1532, v1532⟩]
def setOfPairs9 : List Pair := [
  ⟨16672912744, 16672912746, v1561, v1561⟩,
  ⟨16673737562, 16673737564, v1578, v1578⟩,
  ⟨16674353612, 16674353614, v1590, v1590⟩,
  ⟨16675066020, 16675066022, v1605, v1605⟩,
  ⟨16676073674, 16676073676, v1625, v1625⟩,
  ⟨16676375999, 16676376001, v1632, v1632⟩,
  ⟨16677239362, 16677239364, v1649, v1649⟩,
  ⟨16678770846, 16678770848, v1680, v1680⟩,
  ⟨16679240974, 16679240976, v1690, v1690⟩,
  ⟨16679765764, 16679765766, v1701, v1701⟩]
def setOfPairs10 : List Pair := [
  ⟨16680623006, 16680623008, v1718, v1718⟩,
  ⟨16681904313, 16681904315, v1744, v1744⟩,
  ⟨16682762968, 16682762970, v1762, v1762⟩,
  ⟨16683544374, 16683544376, v1777, v1777⟩,
  ⟨16684587889, 16684587891, v1799, v1799⟩,
  ⟨16685001707, 16685001709, v1807, v1807⟩,
  ⟨16686546799, 16686546801, v1838, v1838⟩,
  ⟨16686712875, 16686712877, v1842, v1842⟩,
  ⟨16687269773, 16687269775, v1853, v1853⟩,
  ⟨16688163076, 16688163078, v1871, v1871⟩]
def setOfPairs11 : List Pair := [
  ⟨16688949189, 16688949191, v1887, v1887⟩,
  ⟨16690270675, 16690270677, v1914, v1914⟩,
  ⟨16691106940, 16691106942, v1931, v1931⟩,
  ⟨16692303989, 16692303991, v1956, v1956⟩,
  ⟨16692789429, 16692789431, v1966, v1966⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111, 112, 112, 113, 113, 114, 114]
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

def raw : List (Nat × Nat) := [(16597081631,16597081633),
  (16597660438,16597660440),
  (16598510655,16598510657),
  (16599275520,16599275522),
  (16600297131,16600297133),
  (16601423260,16601423262),
  (16601842565,16601842567),
  (16602563423,16602563425),
  (16602912145,16602912147),
  (16604560398,16604560400),
  (16604873634,16604873636),
  (16606370946,16606370948),
  (16607106331,16607106333),
  (16608268646,16608268648),
  (16608567806,16608567808),
  (16609626722,16609626724),
  (16609998474,16609998476),
  (16610755820,16610755822),
  (16611989062,16611989064),
  (16612946649,16612946651),
  (16613400973,16613400975),
  (16614399993,16614399995),
  (16615546860,16615546862),
  (16616014687,16616014689),
  (16617229654,16617229656),
  (16618084452,16618084454),
  (16618904027,16618904029),
  (16619419764,16619419766),
  (16620418610,16620418612),
  (16621234105,16621234107),
  (16621946298,16621946300),
  (16622348257,16622348259),
  (16623381445,16623381447),
  (16625095667,16625095669),
  (16625932689,16625932691),
  (16626212902,16626212904),
  (16627089556,16627089558),
  (16627995523,16627995525),
  (16628639752,16628639754),
  (16629911827,16629911829),
  (16630166191,16630166193),
  (16631252254,16631252256),
  (16632169935,16632169937),
  (16632794751,16632794753),
  (16633590567,16633590569),
  (16635040373,16635040375),
  (16635347449,16635347451),
  (16636694833,16636694835),
  (16637516036,16637516038),
  (16638244304,16638244306),
  (16638763645,16638763647),
  (16639511979,16639511981),
  (16640193318,16640193320),
  (16641201669,16641201671),
  (16642276455,16642276457),
  (16643126882,16643126884),
  (16643922183,16643922185),
  (16645086454,16645086456),
  (16646079019,16646079021),
  (16646260874,16646260876),
  (16646918783,16646918785),
  (16648420069,16648420071),
  (16649099239,16649099241),
  (16649676587,16649676589),
  (16650745883,16650745885),
  (16651095081,16651095083),
  (16651874710,16651874712),
  (16653308775,16653308777),
  (16654299896,16654299898),
  (16655293086,16655293088),
  (16655862188,16655862190),
  (16656439039,16656439041),
  (16657563273,16657563275),
  (16657906648,16657906650),
  (16659115677,16659115679),
  (16659555784,16659555786),
  (16660509034,16660509036),
  (16661732343,16661732345),
  (16662608384,16662608386),
  (16663370435,16663370437),
  (16663925384,16663925386),
  (16665009505,16665009507),
  (16666192940,16666192942),
  (16666701290,16666701292),
  (16667516779,16667516781),
  (16668161061,16668161063),
  (16669049974,16669049976),
  (16669806177,16669806179),
  (16670477069,16670477071),
  (16671477300,16671477302),
  (16672912744,16672912746),
  (16673737562,16673737564),
  (16674353612,16674353614),
  (16675066020,16675066022),
  (16676073674,16676073676),
  (16676375999,16676376001),
  (16677239362,16677239364),
  (16678770846,16678770848),
  (16679240974,16679240976),
  (16679765764,16679765766),
  (16680623006,16680623008),
  (16681904313,16681904315),
  (16682762968,16682762970),
  (16683544374,16683544376),
  (16684587889,16684587891),
  (16685001707,16685001709),
  (16686546799,16686546801),
  (16686712875,16686712877),
  (16687269773,16687269775),
  (16688163076,16688163078),
  (16688949189,16688949191),
  (16690270675,16690270677),
  (16691106940,16691106942),
  (16692303989,16692303991),
  (16692789429,16692789431)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G15828.ClosedWindow
