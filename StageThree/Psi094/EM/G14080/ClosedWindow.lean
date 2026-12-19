import Psi094.EM.G14080.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G14080.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G14080.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G14080 Generated.Psi094.EM.G14080.Core Generated.Psi094.EM.G14080.Phase3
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


def anc := _root_.Psi094.Tail.anchor 24 1
open Generated.Psi094.EM.G14080.Stencil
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
  ⟨14764487704, 14764487706, v25, v25⟩,
  ⟨14765729738, 14765729740, v50, v50⟩,
  ⟨14766711548, 14766711550, v70, v70⟩,
  ⟨14767114269, 14767114271, v78, v78⟩,
  ⟨14767727255, 14767727257, v91, v91⟩,
  ⟨14768599786, 14768599788, v108, v108⟩,
  ⟨14769341537, 14769341539, v124, v124⟩,
  ⟨14770595299, 14770595301, v149, v149⟩,
  ⟨14771809310, 14771809312, v174, v174⟩,
  ⟨14772628228, 14772628230, v190, v190⟩]
def setOfPairs1 : List Pair := [
  ⟨14773235117, 14773235119, v203, v203⟩,
  ⟨14774191049, 14774191051, v222, v222⟩,
  ⟨14774791268, 14774791270, v234, v234⟩,
  ⟨14775646431, 14775646433, v252, v252⟩,
  ⟨14776411137, 14776411139, v267, v267⟩,
  ⟨14777399545, 14777399547, v287, v287⟩,
  ⟨14778210719, 14778210721, v304, v304⟩,
  ⟨14779083892, 14779083894, v322, v322⟩,
  ⟨14779945622, 14779945624, v339, v339⟩,
  ⟨14780841725, 14780841727, v357, v357⟩]
def setOfPairs2 : List Pair := [
  ⟨14781446363, 14781446365, v370, v370⟩,
  ⟨14783220651, 14783220653, v406, v406⟩,
  ⟨14783576535, 14783576537, v413, v413⟩,
  ⟨14784298792, 14784298794, v428, v428⟩,
  ⟨14785055726, 14785055728, v443, v443⟩,
  ⟨14785913473, 14785913475, v461, v461⟩,
  ⟨14786821775, 14786821777, v479, v479⟩,
  ⟨14787259696, 14787259698, v488, v488⟩,
  ⟨14788320385, 14788320387, v510, v510⟩,
  ⟨14789152379, 14789152381, v527, v527⟩]
def setOfPairs3 : List Pair := [
  ⟨14790781043, 14790781045, v560, v560⟩,
  ⟨14791486153, 14791486155, v574, v574⟩,
  ⟨14791753913, 14791753915, v580, v580⟩,
  ⟨14792951376, 14792951378, v604, v604⟩,
  ⟨14793548902, 14793548904, v616, v616⟩,
  ⟨14794375918, 14794375920, v633, v633⟩,
  ⟨14795562652, 14795562654, v657, v657⟩,
  ⟨14796302714, 14796302716, v672, v672⟩,
  ⟨14797041717, 14797041719, v687, v687⟩,
  ⟨14797482553, 14797482555, v696, v696⟩]
def setOfPairs4 : List Pair := [
  ⟨14798453168, 14798453170, v716, v716⟩,
  ⟨14799814468, 14799814470, v743, v743⟩,
  ⟨14800577531, 14800577533, v759, v759⟩,
  ⟨14801585159, 14801585161, v780, v780⟩,
  ⟨14802452391, 14802452393, v797, v797⟩,
  ⟨14803133681, 14803133683, v811, v811⟩,
  ⟨14804343937, 14804343939, v836, v836⟩,
  ⟨14804472265, 14804472267, v838, v838⟩,
  ⟨14805008386, 14805008388, v849, v849⟩,
  ⟨14806271522, 14806271524, v875, v875⟩]
def setOfPairs5 : List Pair := [
  ⟨14807487127, 14807487129, v900, v900⟩,
  ⟨14808018456, 14808018458, v910, v910⟩,
  ⟨14809112567, 14809112569, v933, v933⟩,
  ⟨14809948963, 14809948965, v950, v950⟩,
  ⟨14811018362, 14811018364, v971, v971⟩,
  ⟨14811488255, 14811488257, v981, v981⟩,
  ⟨14812469042, 14812469044, v1001, v1001⟩,
  ⟨14813492502, 14813492504, v1022, v1022⟩,
  ⟨14814344671, 14814344673, v1039, v1039⟩,
  ⟨14814647140, 14814647142, v1045, v1045⟩]
def setOfPairs6 : List Pair := [
  ⟨14816017477, 14816017479, v1073, v1073⟩,
  ⟨14816451955, 14816451957, v1082, v1082⟩,
  ⟨14817046276, 14817046278, v1094, v1094⟩,
  ⟨14818246136, 14818246138, v1118, v1118⟩,
  ⟨14819778481, 14819778483, v1150, v1150⟩,
  ⟨14820543658, 14820543660, v1165, v1165⟩,
  ⟨14821134561, 14821134563, v1177, v1177⟩,
  ⟨14821853188, 14821853190, v1192, v1192⟩,
  ⟨14822350828, 14822350830, v1202, v1202⟩,
  ⟨14823606306, 14823606308, v1228, v1228⟩]
def setOfPairs7 : List Pair := [
  ⟨14824316182, 14824316184, v1242, v1242⟩,
  ⟨14825258197, 14825258199, v1261, v1261⟩,
  ⟨14825658120, 14825658122, v1269, v1269⟩,
  ⟨14827180122, 14827180124, v1300, v1300⟩,
  ⟨14827634187, 14827634189, v1309, v1309⟩,
  ⟨14828746569, 14828746571, v1332, v1332⟩,
  ⟨14829646213, 14829646215, v1350, v1350⟩,
  ⟨14830245791, 14830245793, v1363, v1363⟩,
  ⟨14831652469, 14831652471, v1391, v1391⟩,
  ⟨14832232889, 14832232891, v1403, v1403⟩]
def setOfPairs8 : List Pair := [
  ⟨14832966613, 14832966615, v1418, v1418⟩,
  ⟨14833631518, 14833631520, v1432, v1432⟩,
  ⟨14834428960, 14834428962, v1448, v1448⟩,
  ⟨14835163560, 14835163562, v1463, v1463⟩,
  ⟨14835922348, 14835922350, v1478, v1478⟩,
  ⟨14837638387, 14837638389, v1513, v1513⟩,
  ⟨14838057991, 14838057993, v1522, v1522⟩,
  ⟨14839023103, 14839023105, v1541, v1541⟩,
  ⟨14840131167, 14840131169, v1564, v1564⟩,
  ⟨14840630441, 14840630443, v1574, v1574⟩]
def setOfPairs9 : List Pair := [
  ⟨14841502305, 14841502307, v1592, v1592⟩,
  ⟨14841896594, 14841896596, v1600, v1600⟩,
  ⟨14843198200, 14843198202, v1626, v1626⟩,
  ⟨14844235589, 14844235591, v1647, v1647⟩,
  ⟨14844807884, 14844807886, v1659, v1659⟩,
  ⟨14845498608, 14845498610, v1673, v1673⟩,
  ⟨14846174338, 14846174340, v1687, v1687⟩,
  ⟨14847468348, 14847468350, v1713, v1713⟩,
  ⟨14848635387, 14848635389, v1737, v1737⟩,
  ⟨14849346842, 14849346844, v1751, v1751⟩]
def setOfPairs10 : List Pair := [
  ⟨14850162507, 14850162509, v1768, v1768⟩,
  ⟨14851020966, 14851020968, v1785, v1785⟩,
  ⟨14851638417, 14851638419, v1798, v1798⟩,
  ⟨14852531988, 14852531990, v1816, v1816⟩,
  ⟨14853059694, 14853059696, v1827, v1827⟩,
  ⟨14854080639, 14854080641, v1848, v1848⟩,
  ⟨14854842203, 14854842205, v1863, v1863⟩,
  ⟨14855967053, 14855967055, v1886, v1886⟩,
  ⟨14857236410, 14857236412, v1912, v1912⟩,
  ⟨14857959797, 14857959799, v1926, v1926⟩]
def setOfPairs11 : List Pair := [
  ⟨14858474594, 14858474596, v1937, v1937⟩,
  ⟨14859076218, 14859076220, v1949, v1949⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111]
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

def raw : List (Nat × Nat) := [(14764487704,14764487706),
  (14765729738,14765729740),
  (14766711548,14766711550),
  (14767114269,14767114271),
  (14767727255,14767727257),
  (14768599786,14768599788),
  (14769341537,14769341539),
  (14770595299,14770595301),
  (14771809310,14771809312),
  (14772628228,14772628230),
  (14773235117,14773235119),
  (14774191049,14774191051),
  (14774791268,14774791270),
  (14775646431,14775646433),
  (14776411137,14776411139),
  (14777399545,14777399547),
  (14778210719,14778210721),
  (14779083892,14779083894),
  (14779945622,14779945624),
  (14780841725,14780841727),
  (14781446363,14781446365),
  (14783220651,14783220653),
  (14783576535,14783576537),
  (14784298792,14784298794),
  (14785055726,14785055728),
  (14785913473,14785913475),
  (14786821775,14786821777),
  (14787259696,14787259698),
  (14788320385,14788320387),
  (14789152379,14789152381),
  (14790781043,14790781045),
  (14791486153,14791486155),
  (14791753913,14791753915),
  (14792951376,14792951378),
  (14793548902,14793548904),
  (14794375918,14794375920),
  (14795562652,14795562654),
  (14796302714,14796302716),
  (14797041717,14797041719),
  (14797482553,14797482555),
  (14798453168,14798453170),
  (14799814468,14799814470),
  (14800577531,14800577533),
  (14801585159,14801585161),
  (14802452391,14802452393),
  (14803133681,14803133683),
  (14804343937,14804343939),
  (14804472265,14804472267),
  (14805008386,14805008388),
  (14806271522,14806271524),
  (14807487127,14807487129),
  (14808018456,14808018458),
  (14809112567,14809112569),
  (14809948963,14809948965),
  (14811018362,14811018364),
  (14811488255,14811488257),
  (14812469042,14812469044),
  (14813492502,14813492504),
  (14814344671,14814344673),
  (14814647140,14814647142),
  (14816017477,14816017479),
  (14816451955,14816451957),
  (14817046276,14817046278),
  (14818246136,14818246138),
  (14819778481,14819778483),
  (14820543658,14820543660),
  (14821134561,14821134563),
  (14821853188,14821853190),
  (14822350828,14822350830),
  (14823606306,14823606308),
  (14824316182,14824316184),
  (14825258197,14825258199),
  (14825658120,14825658122),
  (14827180122,14827180124),
  (14827634187,14827634189),
  (14828746569,14828746571),
  (14829646213,14829646215),
  (14830245791,14830245793),
  (14831652469,14831652471),
  (14832232889,14832232891),
  (14832966613,14832966615),
  (14833631518,14833631520),
  (14834428960,14834428962),
  (14835163560,14835163562),
  (14835922348,14835922350),
  (14837638387,14837638389),
  (14838057991,14838057993),
  (14839023103,14839023105),
  (14840131167,14840131169),
  (14840630441,14840630443),
  (14841502305,14841502307),
  (14841896594,14841896596),
  (14843198200,14843198202),
  (14844235589,14844235591),
  (14844807884,14844807886),
  (14845498608,14845498610),
  (14846174338,14846174340),
  (14847468348,14847468350),
  (14848635387,14848635389),
  (14849346842,14849346844),
  (14850162507,14850162509),
  (14851020966,14851020968),
  (14851638417,14851638419),
  (14852531988,14852531990),
  (14853059694,14853059696),
  (14854080639,14854080641),
  (14854842203,14854842205),
  (14855967053,14855967055),
  (14857236410,14857236412),
  (14857959797,14857959799),
  (14858474594,14858474596),
  (14859076218,14859076220)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G14080.ClosedWindow
