import Psi094.EM.G15736.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G15736.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G15736.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G15736 Generated.Psi094.EM.G15736.Core Generated.Psi094.EM.G15736.Phase3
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
open Generated.Psi094.EM.G15736.Stencil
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
  ⟨16500591496, 16500591498, v18, v18⟩,
  ⟨16501998343, 16501998345, v47, v47⟩,
  ⟨16502683912, 16502683914, v60, v60⟩,
  ⟨16503527604, 16503527606, v78, v78⟩,
  ⟨16504326803, 16504326805, v94, v94⟩,
  ⟨16505119377, 16505119379, v110, v110⟩,
  ⟨16506216371, 16506216373, v132, v132⟩,
  ⟨16506825204, 16506825206, v145, v145⟩,
  ⟨16507360135, 16507360137, v156, v156⟩,
  ⟨16508034439, 16508034441, v169, v169⟩]
def setOfPairs1 : List Pair := [
  ⟨16508846107, 16508846109, v186, v186⟩,
  ⟨16510412652, 16510412654, v218, v218⟩,
  ⟨16511383139, 16511383141, v237, v237⟩,
  ⟨16512062336, 16512062338, v251, v251⟩,
  ⟨16512581734, 16512581736, v262, v262⟩,
  ⟨16513740953, 16513740955, v285, v285⟩,
  ⟨16514540017, 16514540019, v302, v302⟩,
  ⟨16514705575, 16514705577, v305, v305⟩,
  ⟨16516170959, 16516170961, v335, v335⟩,
  ⟨16516872087, 16516872089, v349, v349⟩]
def setOfPairs2 : List Pair := [
  ⟨16517534602, 16517534604, v363, v363⟩,
  ⟨16518490785, 16518490787, v382, v382⟩,
  ⟨16519249894, 16519249896, v397, v397⟩,
  ⟨16520468280, 16520468282, v422, v422⟩,
  ⟨16520759468, 16520759470, v428, v428⟩,
  ⟨16522362704, 16522362706, v461, v461⟩,
  ⟨16523152881, 16523152883, v477, v477⟩,
  ⟨16523716813, 16523716815, v488, v488⟩,
  ⟨16524468606, 16524468608, v504, v504⟩,
  ⟨16525234628, 16525234630, v519, v519⟩]
def setOfPairs3 : List Pair := [
  ⟨16525666076, 16525666078, v528, v528⟩,
  ⟨16526959874, 16526959876, v554, v554⟩,
  ⟨16527860085, 16527860087, v573, v573⟩,
  ⟨16528140386, 16528140388, v578, v578⟩,
  ⟨16529909455, 16529909457, v614, v614⟩,
  ⟨16530688661, 16530688663, v630, v630⟩,
  ⟨16531277336, 16531277338, v642, v642⟩,
  ⟨16532026527, 16532026529, v657, v657⟩,
  ⟨16532767521, 16532767523, v673, v673⟩,
  ⟨16533666355, 16533666357, v691, v691⟩]
def setOfPairs4 : List Pair := [
  ⟨16534802867, 16534802869, v714, v714⟩,
  ⟨16535447883, 16535447885, v727, v727⟩,
  ⟨16536099198, 16536099200, v740, v740⟩,
  ⟨16536966023, 16536966025, v758, v758⟩,
  ⟨16537462988, 16537462990, v768, v768⟩,
  ⟨16538611996, 16538611998, v791, v791⟩,
  ⟨16539884538, 16539884540, v817, v817⟩,
  ⟨16540869481, 16540869483, v837, v837⟩,
  ⟨16541481519, 16541481521, v850, v850⟩,
  ⟨16542035173, 16542035175, v861, v861⟩]
def setOfPairs5 : List Pair := [
  ⟨16543274076, 16543274078, v886, v886⟩,
  ⟨16543784187, 16543784189, v897, v897⟩,
  ⟨16544451391, 16544451393, v910, v910⟩,
  ⟨16545019939, 16545019941, v922, v922⟩,
  ⟨16546244558, 16546244560, v947, v947⟩,
  ⟨16547349979, 16547349981, v969, v969⟩,
  ⟨16548119969, 16548119971, v985, v985⟩,
  ⟨16548710291, 16548710293, v997, v997⟩,
  ⟨16549905362, 16549905364, v1021, v1021⟩,
  ⟨16550569702, 16550569704, v1035, v1035⟩]
def setOfPairs6 : List Pair := [
  ⟨16551519816, 16551519818, v1054, v1054⟩,
  ⟨16552394299, 16552394301, v1072, v1072⟩,
  ⟨16553193909, 16553193911, v1088, v1088⟩,
  ⟨16553805524, 16553805526, v1101, v1101⟩,
  ⟨16554754690, 16554754692, v1120, v1120⟩,
  ⟨16555483528, 16555483530, v1135, v1135⟩,
  ⟨16556022812, 16556022814, v1146, v1146⟩,
  ⟨16556947066, 16556947068, v1164, v1164⟩,
  ⟨16558379093, 16558379095, v1194, v1194⟩,
  ⟨16559175392, 16559175394, v1210, v1210⟩]
def setOfPairs7 : List Pair := [
  ⟨16560325922, 16560325924, v1233, v1233⟩,
  ⟨16560899708, 16560899710, v1245, v1245⟩,
  ⟨16561284422, 16561284424, v1253, v1253⟩,
  ⟨16561993821, 16561993823, v1267, v1267⟩,
  ⟨16563169675, 16563169677, v1291, v1291⟩,
  ⟨16564101524, 16564101526, v1310, v1310⟩,
  ⟨16564790574, 16564790576, v1324, v1324⟩,
  ⟨16565583695, 16565583697, v1340, v1340⟩,
  ⟨16566201102, 16566201104, v1353, v1353⟩,
  ⟨16567518556, 16567518558, v1380, v1380⟩]
def setOfPairs8 : List Pair := [
  ⟨16568392062, 16568392064, v1397, v1397⟩,
  ⟨16569059999, 16569060001, v1411, v1411⟩,
  ⟨16569857241, 16569857243, v1427, v1427⟩,
  ⟨16571269539, 16571269541, v1456, v1456⟩,
  ⟨16571819168, 16571819170, v1467, v1467⟩,
  ⟨16572226755, 16572226757, v1475, v1475⟩,
  ⟨16573166995, 16573166997, v1494, v1494⟩,
  ⟨16573903113, 16573903115, v1509, v1509⟩,
  ⟨16574585387, 16574585389, v1523, v1523⟩,
  ⟨16575473403, 16575473405, v1541, v1541⟩]
def setOfPairs9 : List Pair := [
  ⟨16577130107, 16577130109, v1575, v1575⟩,
  ⟨16577430456, 16577430458, v1581, v1581⟩,
  ⟨16578682792, 16578682794, v1607, v1607⟩,
  ⟨16579114649, 16579114651, v1615, v1615⟩,
  ⟨16580060830, 16580060832, v1635, v1635⟩,
  ⟨16580895367, 16580895369, v1652, v1652⟩,
  ⟨16581648108, 16581648110, v1667, v1667⟩,
  ⟨16582308392, 16582308394, v1680, v1680⟩,
  ⟨16583582841, 16583582843, v1706, v1706⟩,
  ⟨16584052011, 16584052013, v1716, v1716⟩]
def setOfPairs10 : List Pair := [
  ⟨16585075457, 16585075459, v1737, v1737⟩,
  ⟨16585477820, 16585477822, v1745, v1745⟩,
  ⟨16586427105, 16586427107, v1764, v1764⟩,
  ⟨16588162276, 16588162278, v1800, v1800⟩,
  ⟨16588686761, 16588686763, v1810, v1810⟩,
  ⟨16589347554, 16589347556, v1824, v1824⟩,
  ⟨16590182708, 16590182710, v1841, v1841⟩,
  ⟨16590951735, 16590951737, v1856, v1856⟩,
  ⟨16591643244, 16591643246, v1870, v1870⟩,
  ⟨16592635043, 16592635045, v1891, v1891⟩]
def setOfPairs11 : List Pair := [
  ⟨16592913360, 16592913362, v1896, v1896⟩,
  ⟨16594460477, 16594460479, v1928, v1928⟩,
  ⟨16594805773, 16594805775, v1935, v1935⟩,
  ⟨16596312417, 16596312419, v1965, v1965⟩]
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

def raw : List (Nat × Nat) := [(16500591496,16500591498),
  (16501998343,16501998345),
  (16502683912,16502683914),
  (16503527604,16503527606),
  (16504326803,16504326805),
  (16505119377,16505119379),
  (16506216371,16506216373),
  (16506825204,16506825206),
  (16507360135,16507360137),
  (16508034439,16508034441),
  (16508846107,16508846109),
  (16510412652,16510412654),
  (16511383139,16511383141),
  (16512062336,16512062338),
  (16512581734,16512581736),
  (16513740953,16513740955),
  (16514540017,16514540019),
  (16514705575,16514705577),
  (16516170959,16516170961),
  (16516872087,16516872089),
  (16517534602,16517534604),
  (16518490785,16518490787),
  (16519249894,16519249896),
  (16520468280,16520468282),
  (16520759468,16520759470),
  (16522362704,16522362706),
  (16523152881,16523152883),
  (16523716813,16523716815),
  (16524468606,16524468608),
  (16525234628,16525234630),
  (16525666076,16525666078),
  (16526959874,16526959876),
  (16527860085,16527860087),
  (16528140386,16528140388),
  (16529909455,16529909457),
  (16530688661,16530688663),
  (16531277336,16531277338),
  (16532026527,16532026529),
  (16532767521,16532767523),
  (16533666355,16533666357),
  (16534802867,16534802869),
  (16535447883,16535447885),
  (16536099198,16536099200),
  (16536966023,16536966025),
  (16537462988,16537462990),
  (16538611996,16538611998),
  (16539884538,16539884540),
  (16540869481,16540869483),
  (16541481519,16541481521),
  (16542035173,16542035175),
  (16543274076,16543274078),
  (16543784187,16543784189),
  (16544451391,16544451393),
  (16545019939,16545019941),
  (16546244558,16546244560),
  (16547349979,16547349981),
  (16548119969,16548119971),
  (16548710291,16548710293),
  (16549905362,16549905364),
  (16550569702,16550569704),
  (16551519816,16551519818),
  (16552394299,16552394301),
  (16553193909,16553193911),
  (16553805524,16553805526),
  (16554754690,16554754692),
  (16555483528,16555483530),
  (16556022812,16556022814),
  (16556947066,16556947068),
  (16558379093,16558379095),
  (16559175392,16559175394),
  (16560325922,16560325924),
  (16560899708,16560899710),
  (16561284422,16561284424),
  (16561993821,16561993823),
  (16563169675,16563169677),
  (16564101524,16564101526),
  (16564790574,16564790576),
  (16565583695,16565583697),
  (16566201102,16566201104),
  (16567518556,16567518558),
  (16568392062,16568392064),
  (16569059999,16569060001),
  (16569857241,16569857243),
  (16571269539,16571269541),
  (16571819168,16571819170),
  (16572226755,16572226757),
  (16573166995,16573166997),
  (16573903113,16573903115),
  (16574585387,16574585389),
  (16575473403,16575473405),
  (16577130107,16577130109),
  (16577430456,16577430458),
  (16578682792,16578682794),
  (16579114649,16579114651),
  (16580060830,16580060832),
  (16580895367,16580895369),
  (16581648108,16581648110),
  (16582308392,16582308394),
  (16583582841,16583582843),
  (16584052011,16584052013),
  (16585075457,16585075459),
  (16585477820,16585477822),
  (16586427105,16586427107),
  (16588162276,16588162278),
  (16588686761,16588686763),
  (16589347554,16589347556),
  (16590182708,16590182710),
  (16590951735,16590951737),
  (16591643244,16591643246),
  (16592635043,16592635045),
  (16592913360,16592913362),
  (16594460477,16594460479),
  (16594805773,16594805775),
  (16596312417,16596312419)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G15736.ClosedWindow
