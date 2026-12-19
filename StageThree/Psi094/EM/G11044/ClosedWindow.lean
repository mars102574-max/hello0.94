import Psi094.EM.G11044.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G11044.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G11044.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G11044 Generated.Psi094.EM.G11044.Core Generated.Psi094.EM.G11044.Phase3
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


def anc := _root_.Psi094.Tail.anchor 9 10
open Generated.Psi094.EM.G11044.Stencil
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
  ⟨11580815702, 11580815704, v21, v21⟩,
  ⟨11581752686, 11581752688, v40, v40⟩,
  ⟨11582415866, 11582415868, v53, v53⟩,
  ⟨11583234797, 11583234799, v70, v70⟩,
  ⟨11583751541, 11583751543, v81, v81⟩,
  ⟨11584729918, 11584729920, v100, v100⟩,
  ⟨11585516306, 11585516308, v116, v116⟩,
  ⟨11587201321, 11587201323, v151, v151⟩,
  ⟨11587916954, 11587916956, v165, v165⟩,
  ⟨11588564415, 11588564417, v178, v178⟩]
def setOfPairs1 : List Pair := [
  ⟨11589652774, 11589652776, v201, v201⟩,
  ⟨11590496040, 11590496042, v218, v218⟩,
  ⟨11591221418, 11591221420, v233, v233⟩,
  ⟨11591457149, 11591457151, v237, v237⟩,
  ⟨11593198203, 11593198205, v273, v273⟩,
  ⟨11593844284, 11593844286, v286, v286⟩,
  ⟨11594527284, 11594527286, v300, v300⟩,
  ⟨11595525784, 11595525786, v320, v320⟩,
  ⟨11596113403, 11596113405, v332, v332⟩,
  ⟨11597659315, 11597659317, v363, v363⟩]
def setOfPairs2 : List Pair := [
  ⟨11598577459, 11598577461, v382, v382⟩,
  ⟨11599177441, 11599177443, v394, v394⟩,
  ⟨11600288844, 11600288846, v417, v417⟩,
  ⟨11600835000, 11600835002, v428, v428⟩,
  ⟨11601795202, 11601795204, v448, v448⟩,
  ⟨11602274049, 11602274051, v457, v457⟩,
  ⟨11603375059, 11603375061, v480, v480⟩,
  ⟨11604086840, 11604086842, v494, v494⟩,
  ⟨11605224293, 11605224295, v517, v517⟩,
  ⟨11606747506, 11606747508, v548, v548⟩]
def setOfPairs3 : List Pair := [
  ⟨11607240318, 11607240320, v558, v558⟩,
  ⟨11607940910, 11607940912, v573, v573⟩,
  ⟨11608669573, 11608669575, v587, v587⟩,
  ⟨11609642588, 11609642590, v607, v607⟩,
  ⟨11610840836, 11610840838, v632, v632⟩,
  ⟨11611671238, 11611671240, v649, v649⟩,
  ⟨11612090038, 11612090040, v657, v657⟩,
  ⟨11612841039, 11612841041, v672, v672⟩,
  ⟨11614199945, 11614199947, v700, v700⟩,
  ⟨11614614481, 11614614483, v708, v708⟩]
def setOfPairs4 : List Pair := [
  ⟨11615964416, 11615964418, v736, v736⟩,
  ⟨11616952131, 11616952133, v756, v756⟩,
  ⟨11618292681, 11618292683, v783, v783⟩,
  ⟨11618520779, 11618520781, v788, v788⟩,
  ⟨11619359933, 11619359935, v805, v805⟩,
  ⟨11620122573, 11620122575, v820, v820⟩,
  ⟨11621115118, 11621115120, v841, v841⟩,
  ⟨11621515492, 11621515494, v849, v849⟩,
  ⟨11623181506, 11623181508, v883, v883⟩,
  ⟨11623585005, 11623585007, v891, v891⟩]
def setOfPairs5 : List Pair := [
  ⟨11624771321, 11624771323, v915, v915⟩,
  ⟨11625555905, 11625555907, v931, v931⟩,
  ⟨11626757908, 11626757910, v955, v955⟩,
  ⟨11627258210, 11627258212, v966, v966⟩,
  ⟨11628431502, 11628431504, v990, v990⟩,
  ⟨11629063298, 11629063300, v1002, v1002⟩,
  ⟨11629955510, 11629955512, v1021, v1021⟩,
  ⟨11631073648, 11631073650, v1043, v1043⟩,
  ⟨11631713582, 11631713584, v1056, v1056⟩,
  ⟨11632091681, 11632091683, v1064, v1064⟩]
def setOfPairs6 : List Pair := [
  ⟨11632903441, 11632903443, v1081, v1081⟩,
  ⟨11634851788, 11634851790, v1120, v1120⟩,
  ⟨11635496042, 11635496044, v1133, v1133⟩,
  ⟨11636395147, 11636395149, v1152, v1152⟩,
  ⟨11637244275, 11637244277, v1169, v1169⟩,
  ⟨11637699523, 11637699525, v1178, v1178⟩,
  ⟨11638880161, 11638880163, v1202, v1202⟩,
  ⟨11639470206, 11639470208, v1214, v1214⟩,
  ⟨11640414023, 11640414025, v1233, v1233⟩,
  ⟨11641385256, 11641385258, v1253, v1253⟩]
def setOfPairs7 : List Pair := [
  ⟨11642317247, 11642317249, v1272, v1272⟩,
  ⟨11642901625, 11642901627, v1284, v1284⟩,
  ⟨11644310063, 11644310065, v1313, v1313⟩,
  ⟨11644975324, 11644975326, v1326, v1326⟩,
  ⟨11645699367, 11645699369, v1341, v1341⟩,
  ⟨11647139696, 11647139698, v1370, v1370⟩,
  ⟨11647963815, 11647963817, v1387, v1387⟩,
  ⟨11648503481, 11648503483, v1398, v1398⟩,
  ⟨11649106208, 11649106210, v1410, v1410⟩,
  ⟨11649952656, 11649952658, v1427, v1427⟩]
def setOfPairs8 : List Pair := [
  ⟨11650904155, 11650904157, v1447, v1447⟩,
  ⟨11651868052, 11651868054, v1466, v1466⟩,
  ⟨11652696622, 11652696624, v1483, v1483⟩,
  ⟨11654144163, 11654144165, v1513, v1513⟩,
  ⟨11654875754, 11654875756, v1528, v1528⟩,
  ⟨11655868339, 11655868341, v1548, v1548⟩,
  ⟨11656374353, 11656374355, v1558, v1558⟩,
  ⟨11656925155, 11656925157, v1569, v1569⟩,
  ⟨11658280095, 11658280097, v1597, v1597⟩,
  ⟨11659072566, 11659072568, v1613, v1613⟩]
def setOfPairs9 : List Pair := [
  ⟨11660086107, 11660086109, v1634, v1634⟩,
  ⟨11660531960, 11660531962, v1643, v1643⟩,
  ⟨11661491285, 11661491287, v1662, v1662⟩,
  ⟨11662284675, 11662284677, v1678, v1678⟩,
  ⟨11663484743, 11663484745, v1703, v1703⟩,
  ⟨11664974683, 11664974685, v1733, v1733⟩,
  ⟨11665355332, 11665355334, v1741, v1741⟩,
  ⟨11665985970, 11665985972, v1754, v1754⟩,
  ⟨11667194538, 11667194540, v1778, v1778⟩,
  ⟨11668123126, 11668123128, v1797, v1797⟩]
def setOfPairs10 : List Pair := [
  ⟨11668207685, 11668207687, v1799, v1799⟩,
  ⟨11669471764, 11669471766, v1825, v1825⟩,
  ⟨11670037926, 11670037928, v1836, v1836⟩,
  ⟨11671504293, 11671504295, v1866, v1866⟩,
  ⟨11672787710, 11672787712, v1892, v1892⟩,
  ⟨11672955265, 11672955267, v1895, v1895⟩,
  ⟨11674005432, 11674005434, v1917, v1917⟩,
  ⟨11675056177, 11675056179, v1938, v1938⟩,
  ⟨11675904025, 11675904027, v1955, v1955⟩,
  ⟨11676644191, 11676644193, v1970, v1970⟩]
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

def raw : List (Nat × Nat) := [(11580815702,11580815704),
  (11581752686,11581752688),
  (11582415866,11582415868),
  (11583234797,11583234799),
  (11583751541,11583751543),
  (11584729918,11584729920),
  (11585516306,11585516308),
  (11587201321,11587201323),
  (11587916954,11587916956),
  (11588564415,11588564417),
  (11589652774,11589652776),
  (11590496040,11590496042),
  (11591221418,11591221420),
  (11591457149,11591457151),
  (11593198203,11593198205),
  (11593844284,11593844286),
  (11594527284,11594527286),
  (11595525784,11595525786),
  (11596113403,11596113405),
  (11597659315,11597659317),
  (11598577459,11598577461),
  (11599177441,11599177443),
  (11600288844,11600288846),
  (11600835000,11600835002),
  (11601795202,11601795204),
  (11602274049,11602274051),
  (11603375059,11603375061),
  (11604086840,11604086842),
  (11605224293,11605224295),
  (11606747506,11606747508),
  (11607240318,11607240320),
  (11607940910,11607940912),
  (11608669573,11608669575),
  (11609642588,11609642590),
  (11610840836,11610840838),
  (11611671238,11611671240),
  (11612090038,11612090040),
  (11612841039,11612841041),
  (11614199945,11614199947),
  (11614614481,11614614483),
  (11615964416,11615964418),
  (11616952131,11616952133),
  (11618292681,11618292683),
  (11618520779,11618520781),
  (11619359933,11619359935),
  (11620122573,11620122575),
  (11621115118,11621115120),
  (11621515492,11621515494),
  (11623181506,11623181508),
  (11623585005,11623585007),
  (11624771321,11624771323),
  (11625555905,11625555907),
  (11626757908,11626757910),
  (11627258210,11627258212),
  (11628431502,11628431504),
  (11629063298,11629063300),
  (11629955510,11629955512),
  (11631073648,11631073650),
  (11631713582,11631713584),
  (11632091681,11632091683),
  (11632903441,11632903443),
  (11634851788,11634851790),
  (11635496042,11635496044),
  (11636395147,11636395149),
  (11637244275,11637244277),
  (11637699523,11637699525),
  (11638880161,11638880163),
  (11639470206,11639470208),
  (11640414023,11640414025),
  (11641385256,11641385258),
  (11642317247,11642317249),
  (11642901625,11642901627),
  (11644310063,11644310065),
  (11644975324,11644975326),
  (11645699367,11645699369),
  (11647139696,11647139698),
  (11647963815,11647963817),
  (11648503481,11648503483),
  (11649106208,11649106210),
  (11649952656,11649952658),
  (11650904155,11650904157),
  (11651868052,11651868054),
  (11652696622,11652696624),
  (11654144163,11654144165),
  (11654875754,11654875756),
  (11655868339,11655868341),
  (11656374353,11656374355),
  (11656925155,11656925157),
  (11658280095,11658280097),
  (11659072566,11659072568),
  (11660086107,11660086109),
  (11660531960,11660531962),
  (11661491285,11661491287),
  (11662284675,11662284677),
  (11663484743,11663484745),
  (11664974683,11664974685),
  (11665355332,11665355334),
  (11665985970,11665985972),
  (11667194538,11667194540),
  (11668123126,11668123128),
  (11668207685,11668207687),
  (11669471764,11669471766),
  (11670037926,11670037928),
  (11671504293,11671504295),
  (11672787710,11672787712),
  (11672955265,11672955267),
  (11674005432,11674005434),
  (11675056177,11675056179),
  (11675904025,11675904027),
  (11676644191,11676644193)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G11044.ClosedWindow
