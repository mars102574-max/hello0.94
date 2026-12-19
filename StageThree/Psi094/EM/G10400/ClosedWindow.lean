import Psi094.EM.G10400.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G10400.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G10400.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G10400 Generated.Psi094.EM.G10400.Core Generated.Psi094.EM.G10400.Phase3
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


def anc := _root_.Psi094.Tail.anchor 12 8
open Generated.Psi094.EM.G10400.Stencil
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
  ⟨10906507060, 10906507062, v41, v41⟩,
  ⟨10906714041, 10906714043, v45, v45⟩,
  ⟨10907497160, 10907497162, v61, v61⟩,
  ⟨10908354881, 10908354883, v78, v78⟩,
  ⟨10909796509, 10909796511, v108, v108⟩,
  ⟨10910307201, 10910307203, v118, v118⟩,
  ⟨10911325653, 10911325655, v139, v139⟩,
  ⟨10912123797, 10912123799, v155, v155⟩,
  ⟨10913181467, 10913181469, v176, v176⟩,
  ⟨10914246846, 10914246848, v198, v198⟩]
def setOfPairs1 : List Pair := [
  ⟨10915112741, 10915112743, v216, v216⟩,
  ⟨10915899745, 10915899747, v232, v232⟩,
  ⟨10916891467, 10916891469, v252, v252⟩,
  ⟨10917362534, 10917362536, v261, v261⟩,
  ⟨10918309210, 10918309212, v281, v281⟩,
  ⟨10919012162, 10919012164, v295, v295⟩,
  ⟨10920062763, 10920062765, v316, v316⟩,
  ⟨10920878599, 10920878601, v333, v333⟩,
  ⟨10922610686, 10922610688, v368, v368⟩,
  ⟨10923354627, 10923354629, v383, v383⟩]
def setOfPairs2 : List Pair := [
  ⟨10923652402, 10923652404, v389, v389⟩,
  ⟨10924756468, 10924756470, v412, v412⟩,
  ⟨10925247499, 10925247501, v422, v422⟩,
  ⟨10926496218, 10926496220, v447, v447⟩,
  ⟨10927665332, 10927665334, v471, v471⟩,
  ⟨10928115393, 10928115395, v480, v480⟩,
  ⟨10928688393, 10928688395, v492, v492⟩,
  ⟨10929862070, 10929862072, v516, v516⟩,
  ⟨10931108851, 10931108853, v541, v541⟩,
  ⟨10931538160, 10931538162, v550, v550⟩]
def setOfPairs3 : List Pair := [
  ⟨10933034509, 10933034511, v580, v580⟩,
  ⟨10933845671, 10933845673, v597, v597⟩,
  ⟨10934611234, 10934611236, v612, v612⟩,
  ⟨10935478290, 10935478292, v630, v630⟩,
  ⟨10936143960, 10936143962, v644, v644⟩,
  ⟨10936802692, 10936802694, v657, v657⟩,
  ⟨10937651842, 10937651844, v674, v674⟩,
  ⟨10938721232, 10938721234, v696, v696⟩,
  ⟨10940024788, 10940024790, v723, v723⟩,
  ⟨10940743202, 10940743204, v737, v737⟩]
def setOfPairs4 : List Pair := [
  ⟨10941737685, 10941737687, v757, v757⟩,
  ⟨10942469266, 10942469268, v772, v772⟩,
  ⟨10943480692, 10943480694, v793, v793⟩,
  ⟨10944377288, 10944377290, v811, v811⟩,
  ⟨10944925063, 10944925065, v822, v822⟩,
  ⟨10946047390, 10946047392, v845, v845⟩,
  ⟨10947043947, 10947043949, v865, v865⟩,
  ⟨10947674731, 10947674733, v878, v878⟩,
  ⟨10948342904, 10948342906, v892, v892⟩,
  ⟨10949015440, 10949015442, v905, v905⟩]
def setOfPairs5 : List Pair := [
  ⟨10950818642, 10950818644, v942, v942⟩,
  ⟨10951862433, 10951862435, v963, v963⟩,
  ⟨10952248891, 10952248893, v971, v971⟩,
  ⟨10953380890, 10953380892, v994, v994⟩,
  ⟨10953939246, 10953939248, v1006, v1006⟩,
  ⟨10954626627, 10954626629, v1020, v1020⟩,
  ⟨10955910056, 10955910058, v1046, v1046⟩,
  ⟨10956239387, 10956239389, v1052, v1052⟩,
  ⟨10957571526, 10957571528, v1080, v1080⟩,
  ⟨10958328578, 10958328580, v1095, v1095⟩]
def setOfPairs6 : List Pair := [
  ⟨10959291177, 10959291179, v1115, v1115⟩,
  ⟨10960602034, 10960602036, v1141, v1141⟩,
  ⟨10961292208, 10961292210, v1155, v1155⟩,
  ⟨10961565111, 10961565113, v1161, v1161⟩,
  ⟨10963271797, 10963271799, v1196, v1196⟩,
  ⟨10964069496, 10964069498, v1212, v1212⟩,
  ⟨10964792351, 10964792353, v1226, v1226⟩,
  ⟨10965201678, 10965201680, v1235, v1235⟩,
  ⟨10966105113, 10966105115, v1253, v1253⟩,
  ⟨10967205055, 10967205057, v1276, v1276⟩]
def setOfPairs7 : List Pair := [
  ⟨10967851594, 10967851596, v1289, v1289⟩,
  ⟨10969480474, 10969480476, v1322, v1322⟩,
  ⟨10970012128, 10970012130, v1333, v1333⟩,
  ⟨10971476851, 10971476853, v1362, v1362⟩,
  ⟨10971866037, 10971866039, v1370, v1370⟩,
  ⟨10972466781, 10972466783, v1383, v1383⟩,
  ⟨10973362510, 10973362512, v1401, v1401⟩,
  ⟨10974355730, 10974355732, v1421, v1421⟩,
  ⟨10975344185, 10975344187, v1441, v1441⟩,
  ⟨10976123277, 10976123279, v1457, v1457⟩]
def setOfPairs8 : List Pair := [
  ⟨10977238287, 10977238289, v1480, v1480⟩,
  ⟨10977546982, 10977546984, v1486, v1486⟩,
  ⟨10978830979, 10978830981, v1512, v1512⟩,
  ⟨10979907868, 10979907870, v1534, v1534⟩,
  ⟨10981121559, 10981121561, v1559, v1559⟩,
  ⟨10981629188, 10981629190, v1569, v1569⟩,
  ⟨10982432300, 10982432302, v1585, v1585⟩,
  ⟨10983331063, 10983331065, v1604, v1604⟩,
  ⟨10984278273, 10984278275, v1623, v1623⟩,
  ⟨10984896175, 10984896177, v1635, v1635⟩]
def setOfPairs9 : List Pair := [
  ⟨10985469974, 10985469976, v1647, v1647⟩,
  ⟨10986540024, 10986540026, v1669, v1669⟩,
  ⟨10988232325, 10988232327, v1703, v1703⟩,
  ⟨10988918834, 10988918836, v1717, v1717⟩,
  ⟨10989560499, 10989560501, v1730, v1730⟩,
  ⟨10990395991, 10990395993, v1747, v1747⟩,
  ⟨10991359039, 10991359041, v1767, v1767⟩,
  ⟨10992227349, 10992227351, v1785, v1785⟩,
  ⟨10993026112, 10993026114, v1801, v1801⟩,
  ⟨10994244650, 10994244652, v1826, v1826⟩]
def setOfPairs10 : List Pair := [
  ⟨10994586837, 10994586839, v1833, v1833⟩,
  ⟨10995481319, 10995481321, v1851, v1851⟩,
  ⟨10996450028, 10996450030, v1871, v1871⟩,
  ⟨10997426376, 10997426378, v1890, v1890⟩,
  ⟨10998518456, 10998518458, v1913, v1913⟩,
  ⟨10999633287, 10999633289, v1935, v1935⟩,
  ⟨11000621081, 11000621083, v1955, v1955⟩,
  ⟨11001079290, 11001079292, v1965, v1965⟩]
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

def raw : List (Nat × Nat) := [(10906507060,10906507062),
  (10906714041,10906714043),
  (10907497160,10907497162),
  (10908354881,10908354883),
  (10909796509,10909796511),
  (10910307201,10910307203),
  (10911325653,10911325655),
  (10912123797,10912123799),
  (10913181467,10913181469),
  (10914246846,10914246848),
  (10915112741,10915112743),
  (10915899745,10915899747),
  (10916891467,10916891469),
  (10917362534,10917362536),
  (10918309210,10918309212),
  (10919012162,10919012164),
  (10920062763,10920062765),
  (10920878599,10920878601),
  (10922610686,10922610688),
  (10923354627,10923354629),
  (10923652402,10923652404),
  (10924756468,10924756470),
  (10925247499,10925247501),
  (10926496218,10926496220),
  (10927665332,10927665334),
  (10928115393,10928115395),
  (10928688393,10928688395),
  (10929862070,10929862072),
  (10931108851,10931108853),
  (10931538160,10931538162),
  (10933034509,10933034511),
  (10933845671,10933845673),
  (10934611234,10934611236),
  (10935478290,10935478292),
  (10936143960,10936143962),
  (10936802692,10936802694),
  (10937651842,10937651844),
  (10938721232,10938721234),
  (10940024788,10940024790),
  (10940743202,10940743204),
  (10941737685,10941737687),
  (10942469266,10942469268),
  (10943480692,10943480694),
  (10944377288,10944377290),
  (10944925063,10944925065),
  (10946047390,10946047392),
  (10947043947,10947043949),
  (10947674731,10947674733),
  (10948342904,10948342906),
  (10949015440,10949015442),
  (10950818642,10950818644),
  (10951862433,10951862435),
  (10952248891,10952248893),
  (10953380890,10953380892),
  (10953939246,10953939248),
  (10954626627,10954626629),
  (10955910056,10955910058),
  (10956239387,10956239389),
  (10957571526,10957571528),
  (10958328578,10958328580),
  (10959291177,10959291179),
  (10960602034,10960602036),
  (10961292208,10961292210),
  (10961565111,10961565113),
  (10963271797,10963271799),
  (10964069496,10964069498),
  (10964792351,10964792353),
  (10965201678,10965201680),
  (10966105113,10966105115),
  (10967205055,10967205057),
  (10967851594,10967851596),
  (10969480474,10969480476),
  (10970012128,10970012130),
  (10971476851,10971476853),
  (10971866037,10971866039),
  (10972466781,10972466783),
  (10973362510,10973362512),
  (10974355730,10974355732),
  (10975344185,10975344187),
  (10976123277,10976123279),
  (10977238287,10977238289),
  (10977546982,10977546984),
  (10978830979,10978830981),
  (10979907868,10979907870),
  (10981121559,10981121561),
  (10981629188,10981629190),
  (10982432300,10982432302),
  (10983331063,10983331065),
  (10984278273,10984278275),
  (10984896175,10984896177),
  (10985469974,10985469976),
  (10986540024,10986540026),
  (10988232325,10988232327),
  (10988918834,10988918836),
  (10989560499,10989560501),
  (10990395991,10990395993),
  (10991359039,10991359041),
  (10992227349,10992227351),
  (10993026112,10993026114),
  (10994244650,10994244652),
  (10994586837,10994586839),
  (10995481319,10995481321),
  (10996450028,10996450030),
  (10997426376,10997426378),
  (10998518456,10998518458),
  (10999633287,10999633289),
  (11000621081,11000621083),
  (11001079290,11001079292)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G10400.ClosedWindow
