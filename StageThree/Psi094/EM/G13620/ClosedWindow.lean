import Psi094.EM.G13620.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G13620.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G13620.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G13620 Generated.Psi094.EM.G13620.Core Generated.Psi094.EM.G13620.Phase3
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


def anc := _root_.Psi094.Tail.anchor 16 6
open Generated.Psi094.EM.G13620.Stencil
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
  ⟨14281840624, 14281840626, v19, v19⟩,
  ⟨14282805850, 14282805852, v38, v38⟩,
  ⟨14283355828, 14283355830, v49, v49⟩,
  ⟨14284033013, 14284033015, v63, v63⟩,
  ⟨14285459776, 14285459778, v92, v92⟩,
  ⟨14286172230, 14286172232, v107, v107⟩,
  ⟨14287505721, 14287505723, v134, v134⟩,
  ⟨14288205992, 14288205994, v148, v148⟩,
  ⟨14288845473, 14288845475, v161, v161⟩,
  ⟨14289470534, 14289470536, v174, v174⟩]
def setOfPairs1 : List Pair := [
  ⟨14290331096, 14290331098, v191, v191⟩,
  ⟨14291514878, 14291514880, v215, v215⟩,
  ⟨14292472406, 14292472408, v235, v235⟩,
  ⟨14293010568, 14293010570, v246, v246⟩,
  ⟨14293544146, 14293544148, v257, v257⟩,
  ⟨14294413244, 14294413246, v274, v274⟩,
  ⟨14295724903, 14295724905, v301, v301⟩,
  ⟨14296646198, 14296646200, v320, v320⟩,
  ⟨14297601379, 14297601381, v339, v339⟩,
  ⟨14298357561, 14298357563, v355, v355⟩]
def setOfPairs2 : List Pair := [
  ⟨14299471274, 14299471276, v377, v377⟩,
  ⟨14300172413, 14300172415, v392, v392⟩,
  ⟨14300349981, 14300349983, v395, v395⟩,
  ⟨14301567243, 14301567245, v420, v420⟩,
  ⟨14302095784, 14302095786, v431, v431⟩,
  ⟨14303359798, 14303359800, v456, v456⟩,
  ⟨14304117183, 14304117185, v472, v472⟩,
  ⟨14305378764, 14305378766, v498, v498⟩,
  ⟨14305967751, 14305967753, v509, v509⟩,
  ⟨14306781583, 14306781585, v526, v526⟩]
def setOfPairs3 : List Pair := [
  ⟨14307816373, 14307816375, v547, v547⟩,
  ⟨14308513558, 14308513560, v561, v561⟩,
  ⟨14309667473, 14309667475, v585, v585⟩,
  ⟨14310166633, 14310166635, v595, v595⟩,
  ⟨14311006997, 14311006999, v612, v612⟩,
  ⟨14311804153, 14311804155, v628, v628⟩,
  ⟨14312939303, 14312939305, v651, v651⟩,
  ⟨14313177196, 14313177198, v656, v656⟩,
  ⟨14314023295, 14314023297, v673, v673⟩,
  ⟨14316035235, 14316035237, v714, v714⟩]
def setOfPairs4 : List Pair := [
  ⟨14316707995, 14316707997, v728, v728⟩,
  ⟨14317007250, 14317007252, v734, v734⟩,
  ⟨14318004692, 14318004694, v754, v754⟩,
  ⟨14318924227, 14318924229, v773, v773⟩,
  ⟨14319275751, 14319275753, v780, v780⟩,
  ⟨14320535941, 14320535943, v806, v806⟩,
  ⟨14321389716, 14321389718, v823, v823⟩,
  ⟨14321944422, 14321944424, v835, v835⟩,
  ⟨14323127914, 14323127916, v859, v859⟩,
  ⟨14323810401, 14323810403, v873, v873⟩]
def setOfPairs5 : List Pair := [
  ⟨14324968690, 14324968692, v896, v896⟩,
  ⟨14325715667, 14325715669, v911, v911⟩,
  ⟨14326628565, 14326628567, v930, v930⟩,
  ⟨14327420095, 14327420097, v946, v946⟩,
  ⟨14328556298, 14328556300, v969, v969⟩,
  ⟨14329310647, 14329310649, v984, v984⟩,
  ⟨14329819528, 14329819530, v995, v995⟩,
  ⟨14330590379, 14330590381, v1010, v1010⟩,
  ⟨14331059108, 14331059110, v1020, v1020⟩,
  ⟨14332469121, 14332469123, v1049, v1049⟩]
def setOfPairs6 : List Pair := [
  ⟨14333392540, 14333392542, v1067, v1067⟩,
  ⟨14334639155, 14334639157, v1093, v1093⟩,
  ⟨14335065163, 14335065165, v1101, v1101⟩,
  ⟨14336301344, 14336301346, v1127, v1127⟩,
  ⟨14336968521, 14336968523, v1140, v1140⟩,
  ⟨14337494774, 14337494776, v1151, v1151⟩,
  ⟨14338257628, 14338257630, v1166, v1166⟩,
  ⟨14339465225, 14339465227, v1191, v1191⟩,
  ⟨14340272390, 14340272392, v1207, v1207⟩,
  ⟨14341125631, 14341125633, v1225, v1225⟩]
def setOfPairs7 : List Pair := [
  ⟨14341717921, 14341717923, v1237, v1237⟩,
  ⟨14342448194, 14342448196, v1252, v1252⟩,
  ⟨14343820761, 14343820763, v1280, v1280⟩,
  ⟨14344482019, 14344482021, v1293, v1293⟩,
  ⟨14345959114, 14345959116, v1323, v1323⟩,
  ⟨14346596415, 14346596417, v1336, v1336⟩,
  ⟨14346862947, 14346862949, v1342, v1342⟩,
  ⟨14347905565, 14347905567, v1363, v1363⟩,
  ⟨14348799735, 14348799737, v1381, v1381⟩,
  ⟨14349508894, 14349508896, v1395, v1395⟩]
def setOfPairs8 : List Pair := [
  ⟨14350217286, 14350217288, v1410, v1410⟩,
  ⟨14351071905, 14351071907, v1427, v1427⟩,
  ⟨14352311446, 14352311448, v1452, v1452⟩,
  ⟨14353503689, 14353503691, v1477, v1477⟩,
  ⟨14354272035, 14354272037, v1492, v1492⟩,
  ⟨14354675726, 14354675728, v1500, v1500⟩,
  ⟨14355416178, 14355416180, v1516, v1516⟩,
  ⟨14356774129, 14356774131, v1543, v1543⟩,
  ⟨14357657077, 14357657079, v1561, v1561⟩,
  ⟨14358066292, 14358066294, v1569, v1569⟩]
def setOfPairs9 : List Pair := [
  ⟨14359025627, 14359025629, v1589, v1589⟩,
  ⟨14359920995, 14359920997, v1607, v1607⟩,
  ⟨14360443933, 14360443935, v1618, v1618⟩,
  ⟨14361362050, 14361362052, v1636, v1636⟩,
  ⟨14362652926, 14362652928, v1663, v1663⟩,
  ⟨14363582337, 14363582339, v1682, v1682⟩,
  ⟨14364650318, 14364650320, v1703, v1703⟩,
  ⟨14365248604, 14365248606, v1716, v1716⟩,
  ⟨14366089206, 14366089208, v1733, v1733⟩,
  ⟨14366684698, 14366684700, v1745, v1745⟩]
def setOfPairs10 : List Pair := [
  ⟨14367657652, 14367657654, v1765, v1765⟩,
  ⟨14367919085, 14367919087, v1770, v1770⟩,
  ⟨14369522188, 14369522190, v1803, v1803⟩,
  ⟨14370311781, 14370311783, v1819, v1819⟩,
  ⟨14370951751, 14370951753, v1832, v1832⟩,
  ⟨14371754904, 14371754906, v1848, v1848⟩,
  ⟨14373222820, 14373222822, v1878, v1878⟩,
  ⟨14373629510, 14373629512, v1886, v1886⟩,
  ⟨14374768711, 14374768713, v1909, v1909⟩,
  ⟨14375211663, 14375211665, v1918, v1918⟩]
def setOfPairs11 : List Pair := [
  ⟨14376522053, 14376522055, v1945, v1945⟩,
  ⟨14377150430, 14377150432, v1958, v1958⟩,
  ⟨14377979085, 14377979087, v1975, v1975⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111, 112, 112]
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

def raw : List (Nat × Nat) := [(14281840624,14281840626),
  (14282805850,14282805852),
  (14283355828,14283355830),
  (14284033013,14284033015),
  (14285459776,14285459778),
  (14286172230,14286172232),
  (14287505721,14287505723),
  (14288205992,14288205994),
  (14288845473,14288845475),
  (14289470534,14289470536),
  (14290331096,14290331098),
  (14291514878,14291514880),
  (14292472406,14292472408),
  (14293010568,14293010570),
  (14293544146,14293544148),
  (14294413244,14294413246),
  (14295724903,14295724905),
  (14296646198,14296646200),
  (14297601379,14297601381),
  (14298357561,14298357563),
  (14299471274,14299471276),
  (14300172413,14300172415),
  (14300349981,14300349983),
  (14301567243,14301567245),
  (14302095784,14302095786),
  (14303359798,14303359800),
  (14304117183,14304117185),
  (14305378764,14305378766),
  (14305967751,14305967753),
  (14306781583,14306781585),
  (14307816373,14307816375),
  (14308513558,14308513560),
  (14309667473,14309667475),
  (14310166633,14310166635),
  (14311006997,14311006999),
  (14311804153,14311804155),
  (14312939303,14312939305),
  (14313177196,14313177198),
  (14314023295,14314023297),
  (14316035235,14316035237),
  (14316707995,14316707997),
  (14317007250,14317007252),
  (14318004692,14318004694),
  (14318924227,14318924229),
  (14319275751,14319275753),
  (14320535941,14320535943),
  (14321389716,14321389718),
  (14321944422,14321944424),
  (14323127914,14323127916),
  (14323810401,14323810403),
  (14324968690,14324968692),
  (14325715667,14325715669),
  (14326628565,14326628567),
  (14327420095,14327420097),
  (14328556298,14328556300),
  (14329310647,14329310649),
  (14329819528,14329819530),
  (14330590379,14330590381),
  (14331059108,14331059110),
  (14332469121,14332469123),
  (14333392540,14333392542),
  (14334639155,14334639157),
  (14335065163,14335065165),
  (14336301344,14336301346),
  (14336968521,14336968523),
  (14337494774,14337494776),
  (14338257628,14338257630),
  (14339465225,14339465227),
  (14340272390,14340272392),
  (14341125631,14341125633),
  (14341717921,14341717923),
  (14342448194,14342448196),
  (14343820761,14343820763),
  (14344482019,14344482021),
  (14345959114,14345959116),
  (14346596415,14346596417),
  (14346862947,14346862949),
  (14347905565,14347905567),
  (14348799735,14348799737),
  (14349508894,14349508896),
  (14350217286,14350217288),
  (14351071905,14351071907),
  (14352311446,14352311448),
  (14353503689,14353503691),
  (14354272035,14354272037),
  (14354675726,14354675728),
  (14355416178,14355416180),
  (14356774129,14356774131),
  (14357657077,14357657079),
  (14358066292,14358066294),
  (14359025627,14359025629),
  (14359920995,14359920997),
  (14360443933,14360443935),
  (14361362050,14361362052),
  (14362652926,14362652928),
  (14363582337,14363582339),
  (14364650318,14364650320),
  (14365248604,14365248606),
  (14366089206,14366089208),
  (14366684698,14366684700),
  (14367657652,14367657654),
  (14367919085,14367919087),
  (14369522188,14369522190),
  (14370311781,14370311783),
  (14370951751,14370951753),
  (14371754904,14371754906),
  (14373222820,14373222822),
  (14373629510,14373629512),
  (14374768711,14374768713),
  (14375211663,14375211665),
  (14376522053,14376522055),
  (14377150430,14377150432),
  (14377979085,14377979087)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G13620.ClosedWindow
