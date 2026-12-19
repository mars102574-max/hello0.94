import Psi094.EM.G15920.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G15920.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G15920.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G15920 Generated.Psi094.EM.G15920.Core Generated.Psi094.EM.G15920.Phase3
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
open Generated.Psi094.EM.G15920.Stencil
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
  ⟨16693433208, 16693433210, v16, v16⟩,
  ⟨16694416441, 16694416443, v36, v36⟩,
  ⟨16695266039, 16695266041, v53, v53⟩,
  ⟨16696011131, 16696011133, v68, v68⟩,
  ⟨16696970868, 16696970870, v88, v88⟩,
  ⟨16697633469, 16697633471, v101, v101⟩,
  ⟨16698344215, 16698344217, v116, v116⟩,
  ⟨16699482810, 16699482812, v139, v139⟩,
  ⟨16699950702, 16699950704, v149, v149⟩,
  ⟨16700907731, 16700907733, v168, v168⟩]
def setOfPairs1 : List Pair := [
  ⟨16702443759, 16702443761, v199, v199⟩,
  ⟨16703085874, 16703085876, v212, v212⟩,
  ⟨16704084199, 16704084201, v233, v233⟩,
  ⟨16704260050, 16704260052, v236, v236⟩,
  ⟨16704993337, 16704993339, v251, v251⟩,
  ⟨16706181060, 16706181062, v275, v275⟩,
  ⟨16706810129, 16706810131, v288, v288⟩,
  ⟨16707567858, 16707567860, v304, v304⟩,
  ⟨16708525681, 16708525683, v323, v323⟩,
  ⟨16709580362, 16709580364, v344, v344⟩]
def setOfPairs2 : List Pair := [
  ⟨16710456160, 16710456162, v362, v362⟩,
  ⟨16711582096, 16711582098, v385, v385⟩,
  ⟨16711931322, 16711931324, v392, v392⟩,
  ⟨16712796962, 16712796964, v410, v410⟩,
  ⟨16713769881, 16713769883, v430, v430⟩,
  ⟨16714689084, 16714689086, v448, v448⟩,
  ⟨16715626423, 16715626425, v467, v467⟩,
  ⟨16716102813, 16716102815, v477, v477⟩,
  ⟨16716879186, 16716879188, v493, v493⟩,
  ⟨16717695333, 16717695335, v510, v510⟩]
def setOfPairs3 : List Pair := [
  ⟨16718125774, 16718125776, v518, v518⟩,
  ⟨16720051890, 16720051892, v557, v557⟩,
  ⟨16720769197, 16720769199, v572, v572⟩,
  ⟨16721151101, 16721151103, v580, v580⟩,
  ⟨16722491707, 16722491709, v607, v607⟩,
  ⟨16723138624, 16723138626, v620, v620⟩,
  ⟨16723671064, 16723671066, v631, v631⟩,
  ⟨16724468300, 16724468302, v647, v647⟩,
  ⟨16725191810, 16725191812, v662, v662⟩,
  ⟨16726199693, 16726199695, v683, v683⟩]
def setOfPairs4 : List Pair := [
  ⟨16727432161, 16727432163, v708, v708⟩,
  ⟨16727768190, 16727768192, v714, v714⟩,
  ⟨16728725955, 16728725957, v734, v734⟩,
  ⟨16729641702, 16729641704, v753, v753⟩,
  ⟨16730842091, 16730842093, v777, v777⟩,
  ⟨16731255720, 16731255722, v785, v785⟩,
  ⟨16732529403, 16732529405, v811, v811⟩,
  ⟨16733269465, 16733269467, v826, v826⟩,
  ⟨16733824719, 16733824721, v838, v838⟩,
  ⟨16734561150, 16734561152, v853, v853⟩]
def setOfPairs5 : List Pair := [
  ⟨16735424251, 16735424253, v870, v870⟩,
  ⟨16736254360, 16736254362, v887, v887⟩,
  ⟨16736871779, 16736871781, v900, v900⟩,
  ⟨16737835124, 16737835126, v919, v919⟩,
  ⟨16739451796, 16739451798, v952, v952⟩,
  ⟨16740075551, 16740075553, v965, v965⟩,
  ⟨16740775948, 16740775950, v979, v979⟩,
  ⟨16741544760, 16741544762, v995, v995⟩,
  ⟨16741859242, 16741859244, v1001, v1001⟩,
  ⟨16743180487, 16743180489, v1028, v1028⟩]
def setOfPairs6 : List Pair := [
  ⟨16744083355, 16744083357, v1046, v1046⟩,
  ⟨16744936471, 16744936473, v1064, v1064⟩,
  ⟨16745310128, 16745310130, v1071, v1071⟩,
  ⟨16746311289, 16746311291, v1092, v1092⟩,
  ⟨16747180201, 16747180203, v1109, v1109⟩,
  ⟨16748247014, 16748247016, v1131, v1131⟩,
  ⟨16748886948, 16748886950, v1144, v1144⟩,
  ⟨16750172126, 16750172128, v1170, v1170⟩,
  ⟨16750990065, 16750990067, v1187, v1187⟩,
  ⟨16751665311, 16751665313, v1201, v1201⟩]
def setOfPairs7 : List Pair := [
  ⟨16752363982, 16752363984, v1215, v1215⟩,
  ⟨16753391024, 16753391026, v1236, v1236⟩,
  ⟨16753810005, 16753810007, v1244, v1244⟩,
  ⟨16754243218, 16754243220, v1253, v1253⟩,
  ⟨16755752118, 16755752120, v1284, v1284⟩,
  ⟨16756465492, 16756465494, v1298, v1298⟩,
  ⟨16757668991, 16757668993, v1323, v1323⟩,
  ⟨16758362156, 16758362158, v1337, v1337⟩,
  ⟨16759052681, 16759052683, v1351, v1351⟩,
  ⟨16760166195, 16760166197, v1374, v1374⟩]
def setOfPairs8 : List Pair := [
  ⟨16760901462, 16760901464, v1389, v1389⟩,
  ⟨16761467971, 16761467973, v1400, v1400⟩,
  ⟨16762390898, 16762390900, v1419, v1419⟩,
  ⟨16763368939, 16763368941, v1439, v1439⟩,
  ⟨16764412896, 16764412898, v1460, v1460⟩,
  ⟨16764744093, 16764744095, v1467, v1467⟩,
  ⟨16765226536, 16765226538, v1477, v1477⟩,
  ⟨16766436468, 16766436470, v1501, v1501⟩,
  ⟨16767575793, 16767575795, v1524, v1524⟩,
  ⟨16769080089, 16769080091, v1555, v1555⟩]
def setOfPairs9 : List Pair := [
  ⟨16769194091, 16769194093, v1557, v1557⟩,
  ⟨16770076123, 16770076125, v1575, v1575⟩,
  ⟨16770874101, 16770874103, v1591, v1591⟩,
  ⟨16771695691, 16771695693, v1608, v1608⟩,
  ⟨16772300844, 16772300846, v1621, v1621⟩,
  ⟨16773131513, 16773131515, v1637, v1637⟩,
  ⟨16774444435, 16774444437, v1664, v1664⟩,
  ⟨16774632433, 16774632435, v1668, v1668⟩,
  ⟨16775800759, 16775800761, v1692, v1692⟩,
  ⟨16777145174, 16777145176, v1719, v1719⟩]
def setOfPairs10 : List Pair := [
  ⟨16777541723, 16777541725, v1727, v1727⟩,
  ⟨16778505943, 16778505945, v1747, v1747⟩,
  ⟨16778976502, 16778976504, v1756, v1756⟩,
  ⟨16780617191, 16780617193, v1790, v1790⟩,
  ⟨16781127179, 16781127181, v1800, v1800⟩,
  ⟨16781711463, 16781711465, v1812, v1812⟩,
  ⟨16782438867, 16782438869, v1827, v1827⟩,
  ⟨16783135970, 16783135972, v1841, v1841⟩,
  ⟨16784131465, 16784131467, v1861, v1861⟩,
  ⟨16784837480, 16784837482, v1876, v1876⟩]
def setOfPairs11 : List Pair := [
  ⟨16785986172, 16785986174, v1899, v1899⟩,
  ⟨16787180769, 16787180771, v1923, v1923⟩,
  ⟨16787870055, 16787870057, v1937, v1937⟩,
  ⟨16788984330, 16788984332, v1960, v1960⟩,
  ⟨16789083795, 16789083797, v1962, v1962⟩]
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

def raw : List (Nat × Nat) := [(16693433208,16693433210),
  (16694416441,16694416443),
  (16695266039,16695266041),
  (16696011131,16696011133),
  (16696970868,16696970870),
  (16697633469,16697633471),
  (16698344215,16698344217),
  (16699482810,16699482812),
  (16699950702,16699950704),
  (16700907731,16700907733),
  (16702443759,16702443761),
  (16703085874,16703085876),
  (16704084199,16704084201),
  (16704260050,16704260052),
  (16704993337,16704993339),
  (16706181060,16706181062),
  (16706810129,16706810131),
  (16707567858,16707567860),
  (16708525681,16708525683),
  (16709580362,16709580364),
  (16710456160,16710456162),
  (16711582096,16711582098),
  (16711931322,16711931324),
  (16712796962,16712796964),
  (16713769881,16713769883),
  (16714689084,16714689086),
  (16715626423,16715626425),
  (16716102813,16716102815),
  (16716879186,16716879188),
  (16717695333,16717695335),
  (16718125774,16718125776),
  (16720051890,16720051892),
  (16720769197,16720769199),
  (16721151101,16721151103),
  (16722491707,16722491709),
  (16723138624,16723138626),
  (16723671064,16723671066),
  (16724468300,16724468302),
  (16725191810,16725191812),
  (16726199693,16726199695),
  (16727432161,16727432163),
  (16727768190,16727768192),
  (16728725955,16728725957),
  (16729641702,16729641704),
  (16730842091,16730842093),
  (16731255720,16731255722),
  (16732529403,16732529405),
  (16733269465,16733269467),
  (16733824719,16733824721),
  (16734561150,16734561152),
  (16735424251,16735424253),
  (16736254360,16736254362),
  (16736871779,16736871781),
  (16737835124,16737835126),
  (16739451796,16739451798),
  (16740075551,16740075553),
  (16740775948,16740775950),
  (16741544760,16741544762),
  (16741859242,16741859244),
  (16743180487,16743180489),
  (16744083355,16744083357),
  (16744936471,16744936473),
  (16745310128,16745310130),
  (16746311289,16746311291),
  (16747180201,16747180203),
  (16748247014,16748247016),
  (16748886948,16748886950),
  (16750172126,16750172128),
  (16750990065,16750990067),
  (16751665311,16751665313),
  (16752363982,16752363984),
  (16753391024,16753391026),
  (16753810005,16753810007),
  (16754243218,16754243220),
  (16755752118,16755752120),
  (16756465492,16756465494),
  (16757668991,16757668993),
  (16758362156,16758362158),
  (16759052681,16759052683),
  (16760166195,16760166197),
  (16760901462,16760901464),
  (16761467971,16761467973),
  (16762390898,16762390900),
  (16763368939,16763368941),
  (16764412896,16764412898),
  (16764744093,16764744095),
  (16765226536,16765226538),
  (16766436468,16766436470),
  (16767575793,16767575795),
  (16769080089,16769080091),
  (16769194091,16769194093),
  (16770076123,16770076125),
  (16770874101,16770874103),
  (16771695691,16771695693),
  (16772300844,16772300846),
  (16773131513,16773131515),
  (16774444435,16774444437),
  (16774632433,16774632435),
  (16775800759,16775800761),
  (16777145174,16777145176),
  (16777541723,16777541725),
  (16778505943,16778505945),
  (16778976502,16778976504),
  (16780617191,16780617193),
  (16781127179,16781127181),
  (16781711463,16781711465),
  (16782438867,16782438869),
  (16783135970,16783135972),
  (16784131465,16784131467),
  (16784837480,16784837482),
  (16785986172,16785986174),
  (16787180769,16787180771),
  (16787870055,16787870057),
  (16788984330,16788984332),
  (16789083795,16789083797)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G15920.ClosedWindow
