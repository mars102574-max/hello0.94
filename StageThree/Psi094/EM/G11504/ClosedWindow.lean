import Psi094.EM.G11504.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G11504.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G11504.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G11504 Generated.Psi094.EM.G11504.Core Generated.Psi094.EM.G11504.Phase3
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


def anc := _root_.Psi094.Tail.anchor 25 0
open Generated.Psi094.EM.G11504.Stencil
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
  ⟨12063297071, 12063297073, v24, v24⟩,
  ⟨12064425074, 12064425076, v47, v47⟩,
  ⟨12065281016, 12065281018, v64, v64⟩,
  ⟨12065951004, 12065951006, v78, v78⟩,
  ⟨12066776750, 12066776752, v94, v94⟩,
  ⟨12068018743, 12068018745, v120, v120⟩,
  ⟨12068716276, 12068716278, v134, v134⟩,
  ⟨12069033808, 12069033810, v140, v140⟩,
  ⟨12070172636, 12070172638, v163, v163⟩,
  ⟨12070911062, 12070911064, v178, v178⟩]
def setOfPairs1 : List Pair := [
  ⟨12072419226, 12072419228, v209, v209⟩,
  ⟨12073483092, 12073483094, v231, v231⟩,
  ⟨12074199174, 12074199176, v245, v245⟩,
  ⟨12074913136, 12074913138, v260, v260⟩,
  ⟨12075307186, 12075307188, v268, v268⟩,
  ⟨12076698400, 12076698402, v296, v296⟩,
  ⟨12076991404, 12076991406, v302, v302⟩,
  ⟨12078339934, 12078339936, v330, v330⟩,
  ⟨12079136666, 12079136668, v346, v346⟩,
  ⟨12079581951, 12079581953, v355, v355⟩]
def setOfPairs2 : List Pair := [
  ⟨12081256231, 12081256233, v389, v389⟩,
  ⟨12082015390, 12082015392, v404, v404⟩,
  ⟨12082457535, 12082457537, v413, v413⟩,
  ⟨12083489028, 12083489030, v434, v434⟩,
  ⟨12084833210, 12084833212, v462, v462⟩,
  ⟨12085463242, 12085463244, v475, v475⟩,
  ⟨12086385558, 12086385560, v493, v493⟩,
  ⟨12086621502, 12086621504, v498, v498⟩,
  ⟨12087761281, 12087761283, v521, v521⟩,
  ⟨12088531246, 12088531248, v537, v537⟩]
def setOfPairs3 : List Pair := [
  ⟨12089308155, 12089308157, v553, v553⟩,
  ⟨12090859764, 12090859766, v584, v584⟩,
  ⟨12091652853, 12091652855, v600, v600⟩,
  ⟨12092556081, 12092556083, v619, v619⟩,
  ⟨12093410009, 12093410011, v636, v636⟩,
  ⟨12093972279, 12093972281, v648, v648⟩,
  ⟨12094920716, 12094920718, v667, v667⟩,
  ⟨12095579977, 12095579979, v680, v680⟩,
  ⟨12096591878, 12096591880, v701, v701⟩,
  ⟨12097830284, 12097830286, v726, v726⟩]
def setOfPairs4 : List Pair := [
  ⟨12098229065, 12098229067, v734, v734⟩,
  ⟨12099278774, 12099278776, v756, v756⟩,
  ⟨12099700038, 12099700040, v764, v764⟩,
  ⟨12101463752, 12101463754, v800, v800⟩,
  ⟨12102279870, 12102279872, v817, v817⟩,
  ⟨12102834950, 12102834952, v828, v828⟩,
  ⟨12103955548, 12103955550, v851, v851⟩,
  ⟨12104573713, 12104573715, v863, v863⟩,
  ⟨12105399349, 12105399351, v880, v880⟩,
  ⟨12106310663, 12106310665, v899, v899⟩]
def setOfPairs5 : List Pair := [
  ⟨12106777237, 12106777239, v908, v908⟩,
  ⟨12107658430, 12107658432, v926, v926⟩,
  ⟨12109176551, 12109176553, v957, v957⟩,
  ⟨12110152795, 12110152797, v977, v977⟩,
  ⟨12110781032, 12110781034, v990, v990⟩,
  ⟨12111884977, 12111884979, v1012, v1012⟩,
  ⟨12112378450, 12112378452, v1022, v1022⟩,
  ⟨12113085545, 12113085547, v1037, v1037⟩,
  ⟨12114641248, 12114641250, v1068, v1068⟩,
  ⟨12115060947, 12115060949, v1077, v1077⟩]
def setOfPairs6 : List Pair := [
  ⟨12115951290, 12115951292, v1095, v1095⟩,
  ⟨12116472830, 12116472832, v1105, v1105⟩,
  ⟨12117612014, 12117612016, v1129, v1129⟩,
  ⟨12118414444, 12118414446, v1145, v1145⟩,
  ⟨12119469626, 12119469628, v1166, v1166⟩,
  ⟨12120543295, 12120543297, v1188, v1188⟩,
  ⟨12121654068, 12121654070, v1211, v1211⟩,
  ⟨12122469671, 12122469673, v1227, v1227⟩,
  ⟨12123033722, 12123033724, v1239, v1239⟩,
  ⟨12123628813, 12123628815, v1251, v1251⟩]
def setOfPairs7 : List Pair := [
  ⟨12124364796, 12124364798, v1266, v1266⟩,
  ⟨12125568463, 12125568465, v1290, v1290⟩,
  ⟨12126458913, 12126458915, v1309, v1309⟩,
  ⟨12127198907, 12127198909, v1324, v1324⟩,
  ⟨12128251451, 12128251453, v1345, v1345⟩,
  ⟨12129289163, 12129289165, v1366, v1366⟩,
  ⟨12130177134, 12130177136, v1384, v1384⟩,
  ⟨12130830604, 12130830606, v1398, v1398⟩,
  ⟨12131874204, 12131874206, v1419, v1419⟩,
  ⟨12132772541, 12132772543, v1437, v1437⟩]
def setOfPairs8 : List Pair := [
  ⟨12133463582, 12133463584, v1451, v1451⟩,
  ⟨12134513090, 12134513092, v1472, v1472⟩,
  ⟨12135285651, 12135285653, v1488, v1488⟩,
  ⟨12135729756, 12135729758, v1497, v1497⟩,
  ⟨12136459569, 12136459571, v1512, v1512⟩,
  ⟨12137825792, 12137825794, v1540, v1540⟩,
  ⟨12139531306, 12139531308, v1575, v1575⟩,
  ⟨12139950808, 12139950810, v1583, v1583⟩,
  ⟨12140217006, 12140217008, v1589, v1589⟩,
  ⟨12141515974, 12141515976, v1615, v1615⟩]
def setOfPairs9 : List Pair := [
  ⟨12142347288, 12142347290, v1632, v1632⟩,
  ⟨12143100340, 12143100342, v1647, v1647⟩,
  ⟨12143663789, 12143663791, v1659, v1659⟩,
  ⟨12144865144, 12144865146, v1683, v1683⟩,
  ⟨12145825681, 12145825683, v1703, v1703⟩,
  ⟨12146474808, 12146474810, v1716, v1716⟩,
  ⟨12147458134, 12147458136, v1736, v1736⟩,
  ⟨12148589454, 12148589456, v1759, v1759⟩,
  ⟨12149077203, 12149077205, v1769, v1769⟩,
  ⟨12150673636, 12150673638, v1801, v1801⟩]
def setOfPairs10 : List Pair := [
  ⟨12151147911, 12151147913, v1811, v1811⟩,
  ⟨12151982186, 12151982188, v1828, v1828⟩,
  ⟨12152807345, 12152807347, v1845, v1845⟩,
  ⟨12153563258, 12153563260, v1860, v1860⟩,
  ⟨12153977671, 12153977673, v1868, v1868⟩,
  ⟨12155328784, 12155328786, v1896, v1896⟩,
  ⟨12156163764, 12156163766, v1913, v1913⟩,
  ⟨12157139603, 12157139605, v1933, v1933⟩,
  ⟨12158525921, 12158525923, v1961, v1961⟩,
  ⟨12159205122, 12159205124, v1975, v1975⟩]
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

def raw : List (Nat × Nat) := [(12063297071,12063297073),
  (12064425074,12064425076),
  (12065281016,12065281018),
  (12065951004,12065951006),
  (12066776750,12066776752),
  (12068018743,12068018745),
  (12068716276,12068716278),
  (12069033808,12069033810),
  (12070172636,12070172638),
  (12070911062,12070911064),
  (12072419226,12072419228),
  (12073483092,12073483094),
  (12074199174,12074199176),
  (12074913136,12074913138),
  (12075307186,12075307188),
  (12076698400,12076698402),
  (12076991404,12076991406),
  (12078339934,12078339936),
  (12079136666,12079136668),
  (12079581951,12079581953),
  (12081256231,12081256233),
  (12082015390,12082015392),
  (12082457535,12082457537),
  (12083489028,12083489030),
  (12084833210,12084833212),
  (12085463242,12085463244),
  (12086385558,12086385560),
  (12086621502,12086621504),
  (12087761281,12087761283),
  (12088531246,12088531248),
  (12089308155,12089308157),
  (12090859764,12090859766),
  (12091652853,12091652855),
  (12092556081,12092556083),
  (12093410009,12093410011),
  (12093972279,12093972281),
  (12094920716,12094920718),
  (12095579977,12095579979),
  (12096591878,12096591880),
  (12097830284,12097830286),
  (12098229065,12098229067),
  (12099278774,12099278776),
  (12099700038,12099700040),
  (12101463752,12101463754),
  (12102279870,12102279872),
  (12102834950,12102834952),
  (12103955548,12103955550),
  (12104573713,12104573715),
  (12105399349,12105399351),
  (12106310663,12106310665),
  (12106777237,12106777239),
  (12107658430,12107658432),
  (12109176551,12109176553),
  (12110152795,12110152797),
  (12110781032,12110781034),
  (12111884977,12111884979),
  (12112378450,12112378452),
  (12113085545,12113085547),
  (12114641248,12114641250),
  (12115060947,12115060949),
  (12115951290,12115951292),
  (12116472830,12116472832),
  (12117612014,12117612016),
  (12118414444,12118414446),
  (12119469626,12119469628),
  (12120543295,12120543297),
  (12121654068,12121654070),
  (12122469671,12122469673),
  (12123033722,12123033724),
  (12123628813,12123628815),
  (12124364796,12124364798),
  (12125568463,12125568465),
  (12126458913,12126458915),
  (12127198907,12127198909),
  (12128251451,12128251453),
  (12129289163,12129289165),
  (12130177134,12130177136),
  (12130830604,12130830606),
  (12131874204,12131874206),
  (12132772541,12132772543),
  (12133463582,12133463584),
  (12134513090,12134513092),
  (12135285651,12135285653),
  (12135729756,12135729758),
  (12136459569,12136459571),
  (12137825792,12137825794),
  (12139531306,12139531308),
  (12139950808,12139950810),
  (12140217006,12140217008),
  (12141515974,12141515976),
  (12142347288,12142347290),
  (12143100340,12143100342),
  (12143663789,12143663791),
  (12144865144,12144865146),
  (12145825681,12145825683),
  (12146474808,12146474810),
  (12147458134,12147458136),
  (12148589454,12148589456),
  (12149077203,12149077205),
  (12150673636,12150673638),
  (12151147911,12151147913),
  (12151982186,12151982188),
  (12152807345,12152807347),
  (12153563258,12153563260),
  (12153977671,12153977673),
  (12155328784,12155328786),
  (12156163764,12156163766),
  (12157139603,12157139605),
  (12158525921,12158525923),
  (12159205122,12159205124)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G11504.ClosedWindow
