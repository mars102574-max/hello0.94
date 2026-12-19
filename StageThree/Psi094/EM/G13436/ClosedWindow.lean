import Psi094.EM.G13436.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G13436.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G13436.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G13436 Generated.Psi094.EM.G13436.Core Generated.Psi094.EM.G13436.Phase3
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


def anc := _root_.Psi094.Tail.anchor 8 11
open Generated.Psi094.EM.G13436.Stencil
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
  ⟨14088923445, 14088923447, v19, v19⟩,
  ⟨14089744759, 14089744761, v36, v36⟩,
  ⟨14090640233, 14090640235, v54, v54⟩,
  ⟨14091088332, 14091088334, v63, v63⟩,
  ⟨14092120585, 14092120587, v84, v84⟩,
  ⟨14093020429, 14093020431, v102, v102⟩,
  ⟨14093599665, 14093599667, v114, v114⟩,
  ⟨14094782115, 14094782117, v138, v138⟩,
  ⟨14095900455, 14095900457, v161, v161⟩,
  ⟨14096383315, 14096383317, v171, v171⟩]
def setOfPairs1 : List Pair := [
  ⟨14097412566, 14097412568, v192, v192⟩,
  ⟨14098114193, 14098114195, v206, v206⟩,
  ⟨14099597975, 14099597977, v236, v236⟩,
  ⟨14100204947, 14100204949, v249, v249⟩,
  ⟨14100593478, 14100593480, v256, v256⟩,
  ⟨14101630256, 14101630258, v278, v278⟩,
  ⟨14102470058, 14102470060, v295, v295⟩,
  ⟨14103059893, 14103059895, v307, v307⟩,
  ⟨14104038120, 14104038122, v327, v327⟩,
  ⟨14104743770, 14104743772, v341, v341⟩]
def setOfPairs2 : List Pair := [
  ⟨14106392817, 14106392819, v374, v374⟩,
  ⟨14107163779, 14107163781, v390, v390⟩,
  ⟨14107843856, 14107843858, v404, v404⟩,
  ⟨14108592972, 14108592974, v419, v419⟩,
  ⟨14109342358, 14109342360, v434, v434⟩,
  ⟨14110070491, 14110070493, v449, v449⟩,
  ⟨14110965038, 14110965040, v467, v467⟩,
  ⟨14112231601, 14112231603, v493, v493⟩,
  ⟨14112785810, 14112785812, v505, v505⟩,
  ⟨14113565117, 14113565119, v520, v520⟩]
def setOfPairs3 : List Pair := [
  ⟨14113981894, 14113981896, v529, v529⟩,
  ⟨14115853721, 14115853723, v567, v567⟩,
  ⟨14116113905, 14116113907, v572, v572⟩,
  ⟨14117451715, 14117451717, v599, v599⟩,
  ⟨14118051395, 14118051397, v612, v612⟩,
  ⟨14119035868, 14119035870, v632, v632⟩,
  ⟨14119882111, 14119882113, v649, v649⟩,
  ⟨14120548898, 14120548900, v662, v662⟩,
  ⟨14121303711, 14121303713, v678, v678⟩,
  ⟨14121486239, 14121486241, v682, v682⟩]
def setOfPairs4 : List Pair := [
  ⟨14123262546, 14123262548, v718, v718⟩,
  ⟨14123925435, 14123925437, v731, v731⟩,
  ⟨14125071970, 14125071972, v754, v754⟩,
  ⟨14125985483, 14125985485, v773, v773⟩,
  ⟨14126607566, 14126607568, v786, v786⟩,
  ⟨14127438205, 14127438207, v803, v803⟩,
  ⟨14128260654, 14128260656, v819, v819⟩,
  ⟨14129343262, 14129343264, v841, v841⟩,
  ⟨14129924076, 14129924078, v853, v853⟩,
  ⟨14130858088, 14130858090, v872, v872⟩]
def setOfPairs5 : List Pair := [
  ⟨14131649732, 14131649734, v888, v888⟩,
  ⟨14132342306, 14132342308, v902, v902⟩,
  ⟨14133336310, 14133336312, v923, v923⟩,
  ⟨14133946416, 14133946418, v935, v935⟩,
  ⟨14135498504, 14135498506, v967, v967⟩,
  ⟨14136540117, 14136540119, v988, v988⟩,
  ⟨14137263260, 14137263262, v1003, v1003⟩,
  ⟨14137585142, 14137585144, v1009, v1009⟩,
  ⟨14138378183, 14138378185, v1025, v1025⟩,
  ⟨14139359186, 14139359188, v1045, v1045⟩]
def setOfPairs6 : List Pair := [
  ⟨14140311839, 14140311841, v1065, v1065⟩,
  ⟨14140906853, 14140906855, v1077, v1077⟩,
  ⟨14141934458, 14141934460, v1098, v1098⟩,
  ⟨14142744759, 14142744761, v1114, v1114⟩,
  ⟨14144107881, 14144107883, v1142, v1142⟩,
  ⟨14144639363, 14144639365, v1153, v1153⟩,
  ⟨14145474198, 14145474200, v1170, v1170⟩,
  ⟨14146432270, 14146432272, v1189, v1189⟩,
  ⟨14147118914, 14147118916, v1203, v1203⟩,
  ⟨14148457823, 14148457825, v1230, v1230⟩]
def setOfPairs7 : List Pair := [
  ⟨14149008944, 14149008946, v1241, v1241⟩,
  ⟨14149471455, 14149471457, v1251, v1251⟩,
  ⟨14150674299, 14150674301, v1275, v1275⟩,
  ⟨14150939648, 14150939650, v1281, v1281⟩,
  ⟨14151917834, 14151917836, v1301, v1301⟩,
  ⟨14153654608, 14153654610, v1336, v1336⟩,
  ⟨14154384626, 14154384628, v1351, v1351⟩,
  ⟨14154793281, 14154793283, v1359, v1359⟩,
  ⟨14156183264, 14156183266, v1387, v1387⟩,
  ⟨14156698371, 14156698373, v1398, v1398⟩]
def setOfPairs8 : List Pair := [
  ⟨14157496818, 14157496820, v1414, v1414⟩,
  ⟨14157946848, 14157946850, v1423, v1423⟩,
  ⟨14159059796, 14159059798, v1446, v1446⟩,
  ⟨14160254808, 14160254810, v1470, v1470⟩,
  ⟨14160823807, 14160823809, v1482, v1482⟩,
  ⟨14161681445, 14161681447, v1499, v1499⟩,
  ⟨14162446272, 14162446274, v1515, v1515⟩,
  ⟨14163479925, 14163479927, v1536, v1536⟩,
  ⟨14164858805, 14164858807, v1564, v1564⟩,
  ⟨14165143900, 14165143902, v1570, v1570⟩]
def setOfPairs9 : List Pair := [
  ⟨14166306886, 14166306888, v1593, v1593⟩,
  ⟨14167308487, 14167308489, v1614, v1614⟩,
  ⟨14167512396, 14167512398, v1618, v1618⟩,
  ⟨14168436014, 14168436016, v1637, v1637⟩,
  ⟨14169507667, 14169507669, v1659, v1659⟩,
  ⟨14169969805, 14169969807, v1668, v1668⟩,
  ⟨14170911673, 14170911675, v1687, v1687⟩,
  ⟨14172279606, 14172279608, v1715, v1715⟩,
  ⟨14173463789, 14173463791, v1739, v1739⟩,
  ⟨14174048998, 14174049000, v1751, v1751⟩]
def setOfPairs10 : List Pair := [
  ⟨14174593174, 14174593176, v1762, v1762⟩,
  ⟨14175327613, 14175327615, v1777, v1777⟩,
  ⟨14176312684, 14176312686, v1797, v1797⟩,
  ⟨14177519962, 14177519964, v1822, v1822⟩,
  ⟨14178155213, 14178155215, v1834, v1834⟩,
  ⟨14178725040, 14178725042, v1846, v1846⟩,
  ⟨14179555390, 14179555392, v1863, v1863⟩,
  ⟨14180539947, 14180539949, v1883, v1883⟩,
  ⟨14181492606, 14181492608, v1902, v1902⟩,
  ⟨14182309425, 14182309427, v1919, v1919⟩]
def setOfPairs11 : List Pair := [
  ⟨14183532061, 14183532063, v1944, v1944⟩,
  ⟨14184576947, 14184576949, v1965, v1965⟩,
  ⟨14185030316, 14185030318, v1974, v1974⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111, 112, 112]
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
private theorem signsPart11 : setOfPairs11.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signs : data.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by
  simp only [data,List.all_append,signsPart0,signsPart1,signsPart2,signsPart3,signsPart4,signsPart5,signsPart6,signsPart7,signsPart8,signsPart9,signsPart10,signsPart11,Bool.true_and]

def raw : List (Nat × Nat) := [(14088923445,14088923447),
  (14089744759,14089744761),
  (14090640233,14090640235),
  (14091088332,14091088334),
  (14092120585,14092120587),
  (14093020429,14093020431),
  (14093599665,14093599667),
  (14094782115,14094782117),
  (14095900455,14095900457),
  (14096383315,14096383317),
  (14097412566,14097412568),
  (14098114193,14098114195),
  (14099597975,14099597977),
  (14100204947,14100204949),
  (14100593478,14100593480),
  (14101630256,14101630258),
  (14102470058,14102470060),
  (14103059893,14103059895),
  (14104038120,14104038122),
  (14104743770,14104743772),
  (14106392817,14106392819),
  (14107163779,14107163781),
  (14107843856,14107843858),
  (14108592972,14108592974),
  (14109342358,14109342360),
  (14110070491,14110070493),
  (14110965038,14110965040),
  (14112231601,14112231603),
  (14112785810,14112785812),
  (14113565117,14113565119),
  (14113981894,14113981896),
  (14115853721,14115853723),
  (14116113905,14116113907),
  (14117451715,14117451717),
  (14118051395,14118051397),
  (14119035868,14119035870),
  (14119882111,14119882113),
  (14120548898,14120548900),
  (14121303711,14121303713),
  (14121486239,14121486241),
  (14123262546,14123262548),
  (14123925435,14123925437),
  (14125071970,14125071972),
  (14125985483,14125985485),
  (14126607566,14126607568),
  (14127438205,14127438207),
  (14128260654,14128260656),
  (14129343262,14129343264),
  (14129924076,14129924078),
  (14130858088,14130858090),
  (14131649732,14131649734),
  (14132342306,14132342308),
  (14133336310,14133336312),
  (14133946416,14133946418),
  (14135498504,14135498506),
  (14136540117,14136540119),
  (14137263260,14137263262),
  (14137585142,14137585144),
  (14138378183,14138378185),
  (14139359186,14139359188),
  (14140311839,14140311841),
  (14140906853,14140906855),
  (14141934458,14141934460),
  (14142744759,14142744761),
  (14144107881,14144107883),
  (14144639363,14144639365),
  (14145474198,14145474200),
  (14146432270,14146432272),
  (14147118914,14147118916),
  (14148457823,14148457825),
  (14149008944,14149008946),
  (14149471455,14149471457),
  (14150674299,14150674301),
  (14150939648,14150939650),
  (14151917834,14151917836),
  (14153654608,14153654610),
  (14154384626,14154384628),
  (14154793281,14154793283),
  (14156183264,14156183266),
  (14156698371,14156698373),
  (14157496818,14157496820),
  (14157946848,14157946850),
  (14159059796,14159059798),
  (14160254808,14160254810),
  (14160823807,14160823809),
  (14161681445,14161681447),
  (14162446272,14162446274),
  (14163479925,14163479927),
  (14164858805,14164858807),
  (14165143900,14165143902),
  (14166306886,14166306888),
  (14167308487,14167308489),
  (14167512396,14167512398),
  (14168436014,14168436016),
  (14169507667,14169507669),
  (14169969805,14169969807),
  (14170911673,14170911675),
  (14172279606,14172279608),
  (14173463789,14173463791),
  (14174048998,14174049000),
  (14174593174,14174593176),
  (14175327613,14175327615),
  (14176312684,14176312686),
  (14177519962,14177519964),
  (14178155213,14178155215),
  (14178725040,14178725042),
  (14179555390,14179555392),
  (14180539947,14180539949),
  (14181492606,14181492608),
  (14182309425,14182309427),
  (14183532061,14183532063),
  (14184576947,14184576949),
  (14185030316,14185030318)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G13436.ClosedWindow
