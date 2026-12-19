import Psi094.EM.G15092.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G15092.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G15092.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G15092 Generated.Psi094.EM.G15092.Core Generated.Psi094.EM.G15092.Phase3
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


def anc := _root_.Psi094.Tail.anchor 2 15
open Generated.Psi094.EM.G15092.Stencil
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
  ⟨15825278053, 15825278055, v17, v17⟩,
  ⟨15827070356, 15827070358, v54, v54⟩,
  ⟨15827526136, 15827526138, v63, v63⟩,
  ⟨15828139466, 15828139468, v75, v75⟩,
  ⟨15829406656, 15829406658, v101, v101⟩,
  ⟨15829611775, 15829611777, v105, v105⟩,
  ⟨15830573626, 15830573628, v125, v125⟩,
  ⟨15831373194, 15831373196, v141, v141⟩,
  ⟨15832323878, 15832323880, v161, v161⟩,
  ⟨15833143927, 15833143929, v177, v177⟩]
def setOfPairs1 : List Pair := [
  ⟨15833889795, 15833889797, v192, v192⟩,
  ⟨15834837853, 15834837855, v212, v212⟩,
  ⟨15835950570, 15835950572, v234, v234⟩,
  ⟨15836671233, 15836671235, v249, v249⟩,
  ⟨15837244510, 15837244512, v261, v261⟩,
  ⟨15838569372, 15838569374, v288, v288⟩,
  ⟨15839631096, 15839631098, v309, v309⟩,
  ⟨15839969885, 15839969887, v316, v316⟩,
  ⟨15840812323, 15840812325, v333, v333⟩,
  ⟨15841377429, 15841377431, v345, v345⟩]
def setOfPairs2 : List Pair := [
  ⟨15842204195, 15842204197, v362, v362⟩,
  ⟨15843329327, 15843329329, v385, v385⟩,
  ⟨15843941143, 15843941145, v397, v397⟩,
  ⟨15845055463, 15845055465, v420, v420⟩,
  ⟨15846597881, 15846597883, v451, v451⟩,
  ⟨15846801443, 15846801445, v455, v455⟩,
  ⟨15847691365, 15847691367, v473, v473⟩,
  ⟨15848372122, 15848372124, v487, v487⟩,
  ⟨15849253471, 15849253473, v505, v505⟩,
  ⟨15849926155, 15849926157, v519, v519⟩]
def setOfPairs3 : List Pair := [
  ⟨15851211099, 15851211101, v545, v545⟩,
  ⟨15851793043, 15851793045, v557, v557⟩,
  ⟨15852673763, 15852673765, v575, v575⟩,
  ⟨15853085410, 15853085412, v583, v583⟩,
  ⟨15854249532, 15854249534, v607, v607⟩,
  ⟨15855194580, 15855194582, v626, v626⟩,
  ⟨15856563295, 15856563297, v654, v654⟩,
  ⟨15857129707, 15857129709, v665, v665⟩,
  ⟨15857804450, 15857804452, v679, v679⟩,
  ⟨15858550133, 15858550135, v694, v694⟩]
def setOfPairs4 : List Pair := [
  ⟨15859705968, 15859705970, v718, v718⟩,
  ⟨15860304102, 15860304104, v730, v730⟩,
  ⟨15860650039, 15860650041, v737, v737⟩,
  ⟨15861502203, 15861502205, v754, v754⟩,
  ⟨15862988655, 15862988657, v784, v784⟩,
  ⟨15863691466, 15863691468, v799, v799⟩,
  ⟨15865000082, 15865000084, v825, v825⟩,
  ⟨15865283312, 15865283314, v831, v831⟩,
  ⟨15866105438, 15866105440, v848, v848⟩,
  ⟨15867479349, 15867479351, v876, v876⟩]
def setOfPairs5 : List Pair := [
  ⟨15867642944, 15867642946, v879, v879⟩,
  ⟨15868963370, 15868963372, v906, v906⟩,
  ⟨15869605363, 15869605365, v919, v919⟩,
  ⟨15870387711, 15870387713, v935, v935⟩,
  ⟨15871102666, 15871102668, v950, v950⟩,
  ⟨15871945871, 15871945873, v967, v967⟩,
  ⟨15872641872, 15872641874, v981, v981⟩,
  ⟨15873917518, 15873917520, v1007, v1007⟩,
  ⟨15874863403, 15874863405, v1026, v1026⟩,
  ⟨15875964321, 15875964323, v1048, v1048⟩]
def setOfPairs6 : List Pair := [
  ⟨15876840363, 15876840365, v1066, v1066⟩,
  ⟨15877066058, 15877066060, v1071, v1071⟩,
  ⟨15877918432, 15877918434, v1088, v1088⟩,
  ⟨15878559484, 15878559486, v1101, v1101⟩,
  ⟨15879707293, 15879707295, v1125, v1125⟩,
  ⟨15880700308, 15880700310, v1145, v1145⟩,
  ⟨15881294448, 15881294450, v1157, v1157⟩,
  ⟨15882029850, 15882029852, v1172, v1172⟩,
  ⟨15883267321, 15883267323, v1197, v1197⟩,
  ⟨15884265277, 15884265279, v1217, v1217⟩]
def setOfPairs7 : List Pair := [
  ⟨15884877133, 15884877135, v1230, v1230⟩,
  ⟨15885586298, 15885586300, v1244, v1244⟩,
  ⟨15886605823, 15886605825, v1265, v1265⟩,
  ⟨15887875882, 15887875884, v1291, v1291⟩,
  ⟨15888214216, 15888214218, v1298, v1298⟩,
  ⟨15888726719, 15888726721, v1308, v1308⟩,
  ⟨15889896713, 15889896715, v1332, v1332⟩,
  ⟨15890531095, 15890531097, v1345, v1345⟩,
  ⟨15890924722, 15890924724, v1353, v1353⟩,
  ⟨15892822866, 15892822868, v1391, v1391⟩]
def setOfPairs8 : List Pair := [
  ⟨15893611689, 15893611691, v1408, v1408⟩,
  ⟨15894357186, 15894357188, v1423, v1423⟩,
  ⟨15894970423, 15894970425, v1435, v1435⟩,
  ⟨15895972091, 15895972093, v1456, v1456⟩,
  ⟨15896638841, 15896638843, v1469, v1469⟩,
  ⟨15897394085, 15897394087, v1484, v1484⟩,
  ⟨15898390513, 15898390515, v1505, v1505⟩,
  ⟨15898896954, 15898896956, v1515, v1515⟩,
  ⟨15900194088, 15900194090, v1541, v1541⟩,
  ⟨15900934570, 15900934572, v1557, v1557⟩]
def setOfPairs9 : List Pair := [
  ⟨15901502795, 15901502797, v1568, v1568⟩,
  ⟨15902359985, 15902359987, v1586, v1586⟩,
  ⟨15903716551, 15903716553, v1613, v1613⟩,
  ⟨15904606333, 15904606335, v1631, v1631⟩,
  ⟨15905329747, 15905329749, v1646, v1646⟩,
  ⟨15906172850, 15906172852, v1663, v1663⟩,
  ⟨15906669039, 15906669041, v1673, v1673⟩,
  ⟨15907756611, 15907756613, v1695, v1695⟩,
  ⟨15908111138, 15908111140, v1703, v1703⟩,
  ⟨15909303396, 15909303398, v1727, v1727⟩]
def setOfPairs10 : List Pair := [
  ⟨15909758399, 15909758401, v1736, v1736⟩,
  ⟨15911183622, 15911183624, v1765, v1765⟩,
  ⟨15912040167, 15912040169, v1782, v1782⟩,
  ⟨15913148331, 15913148333, v1805, v1805⟩,
  ⟨15913708462, 15913708464, v1816, v1816⟩,
  ⟨15914515924, 15914515926, v1833, v1833⟩,
  ⟨15914955630, 15914955632, v1842, v1842⟩,
  ⟨15916139005, 15916139007, v1866, v1866⟩,
  ⟨15917300872, 15917300874, v1889, v1889⟩,
  ⟨15917839521, 15917839523, v1900, v1900⟩]
def setOfPairs11 : List Pair := [
  ⟨15918643633, 15918643635, v1917, v1917⟩,
  ⟨15918890347, 15918890349, v1922, v1922⟩,
  ⟨15920182877, 15920182879, v1948, v1948⟩,
  ⟨15921411579, 15921411581, v1973, v1973⟩]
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

def raw : List (Nat × Nat) := [(15825278053,15825278055),
  (15827070356,15827070358),
  (15827526136,15827526138),
  (15828139466,15828139468),
  (15829406656,15829406658),
  (15829611775,15829611777),
  (15830573626,15830573628),
  (15831373194,15831373196),
  (15832323878,15832323880),
  (15833143927,15833143929),
  (15833889795,15833889797),
  (15834837853,15834837855),
  (15835950570,15835950572),
  (15836671233,15836671235),
  (15837244510,15837244512),
  (15838569372,15838569374),
  (15839631096,15839631098),
  (15839969885,15839969887),
  (15840812323,15840812325),
  (15841377429,15841377431),
  (15842204195,15842204197),
  (15843329327,15843329329),
  (15843941143,15843941145),
  (15845055463,15845055465),
  (15846597881,15846597883),
  (15846801443,15846801445),
  (15847691365,15847691367),
  (15848372122,15848372124),
  (15849253471,15849253473),
  (15849926155,15849926157),
  (15851211099,15851211101),
  (15851793043,15851793045),
  (15852673763,15852673765),
  (15853085410,15853085412),
  (15854249532,15854249534),
  (15855194580,15855194582),
  (15856563295,15856563297),
  (15857129707,15857129709),
  (15857804450,15857804452),
  (15858550133,15858550135),
  (15859705968,15859705970),
  (15860304102,15860304104),
  (15860650039,15860650041),
  (15861502203,15861502205),
  (15862988655,15862988657),
  (15863691466,15863691468),
  (15865000082,15865000084),
  (15865283312,15865283314),
  (15866105438,15866105440),
  (15867479349,15867479351),
  (15867642944,15867642946),
  (15868963370,15868963372),
  (15869605363,15869605365),
  (15870387711,15870387713),
  (15871102666,15871102668),
  (15871945871,15871945873),
  (15872641872,15872641874),
  (15873917518,15873917520),
  (15874863403,15874863405),
  (15875964321,15875964323),
  (15876840363,15876840365),
  (15877066058,15877066060),
  (15877918432,15877918434),
  (15878559484,15878559486),
  (15879707293,15879707295),
  (15880700308,15880700310),
  (15881294448,15881294450),
  (15882029850,15882029852),
  (15883267321,15883267323),
  (15884265277,15884265279),
  (15884877133,15884877135),
  (15885586298,15885586300),
  (15886605823,15886605825),
  (15887875882,15887875884),
  (15888214216,15888214218),
  (15888726719,15888726721),
  (15889896713,15889896715),
  (15890531095,15890531097),
  (15890924722,15890924724),
  (15892822866,15892822868),
  (15893611689,15893611691),
  (15894357186,15894357188),
  (15894970423,15894970425),
  (15895972091,15895972093),
  (15896638841,15896638843),
  (15897394085,15897394087),
  (15898390513,15898390515),
  (15898896954,15898896956),
  (15900194088,15900194090),
  (15900934570,15900934572),
  (15901502795,15901502797),
  (15902359985,15902359987),
  (15903716551,15903716553),
  (15904606333,15904606335),
  (15905329747,15905329749),
  (15906172850,15906172852),
  (15906669039,15906669041),
  (15907756611,15907756613),
  (15908111138,15908111140),
  (15909303396,15909303398),
  (15909758399,15909758401),
  (15911183622,15911183624),
  (15912040167,15912040169),
  (15913148331,15913148333),
  (15913708462,15913708464),
  (15914515924,15914515926),
  (15914955630,15914955632),
  (15916139005,15916139007),
  (15917300872,15917300874),
  (15917839521,15917839523),
  (15918643633,15918643635),
  (15918890347,15918890349),
  (15920182877,15920182879),
  (15921411579,15921411581)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G15092.ClosedWindow
