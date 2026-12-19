import Psi094.EM.G13988.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G13988.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G13988.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G13988 Generated.Psi094.EM.G13988.Core Generated.Psi094.EM.G13988.Phase3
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
open Generated.Psi094.EM.G13988.Stencil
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
  ⟨14668254060, 14668254062, v30, v30⟩,
  ⟨14669103518, 14669103520, v47, v47⟩,
  ⟨14670118196, 14670118198, v67, v67⟩,
  ⟨14670529579, 14670529581, v76, v76⟩,
  ⟨14671561253, 14671561255, v97, v97⟩,
  ⟨14672318225, 14672318227, v112, v112⟩,
  ⟨14673110939, 14673110941, v128, v128⟩,
  ⟨14673459644, 14673459646, v135, v135⟩,
  ⟨14674707155, 14674707157, v161, v161⟩,
  ⟨14676129998, 14676130000, v190, v190⟩]
def setOfPairs1 : List Pair := [
  ⟨14676751681, 14676751683, v202, v202⟩,
  ⟨14677977167, 14677977169, v227, v227⟩,
  ⟨14678238867, 14678238869, v233, v233⟩,
  ⟨14679121967, 14679121969, v251, v251⟩,
  ⟨14679784279, 14679784281, v264, v264⟩,
  ⟨14681352411, 14681352413, v296, v296⟩,
  ⟨14681688504, 14681688506, v303, v303⟩,
  ⟨14682387336, 14682387338, v317, v317⟩,
  ⟨14683316910, 14683316912, v336, v336⟩,
  ⟨14684063290, 14684063292, v351, v351⟩]
def setOfPairs2 : List Pair := [
  ⟨14685116669, 14685116671, v373, v373⟩,
  ⟨14686123893, 14686123895, v393, v393⟩,
  ⟨14686845821, 14686845823, v408, v408⟩,
  ⟨14688310945, 14688310947, v438, v438⟩,
  ⟨14688888874, 14688888876, v449, v449⟩,
  ⟨14689353096, 14689353098, v459, v459⟩,
  ⟨14690383509, 14690383511, v480, v480⟩,
  ⟨14690693651, 14690693653, v486, v486⟩,
  ⟨14691756369, 14691756371, v508, v508⟩,
  ⟨14693012299, 14693012301, v533, v533⟩]
def setOfPairs3 : List Pair := [
  ⟨14693354973, 14693354975, v540, v540⟩,
  ⟨14694761025, 14694761027, v569, v569⟩,
  ⟨14695541286, 14695541288, v585, v585⟩,
  ⟨14696366959, 14696366961, v602, v602⟩,
  ⟨14697308374, 14697308376, v621, v621⟩,
  ⟨14697951751, 14697951753, v634, v634⟩,
  ⟨14698984834, 14698984836, v655, v655⟩,
  ⟨14699617738, 14699617740, v668, v668⟩,
  ⟨14700708669, 14700708671, v690, v690⟩,
  ⟨14701475994, 14701475996, v705, v705⟩]
def setOfPairs4 : List Pair := [
  ⟨14701994684, 14701994686, v716, v716⟩,
  ⟨14702835514, 14702835516, v733, v733⟩,
  ⟨14703432148, 14703432150, v745, v745⟩,
  ⟨14705230491, 14705230493, v782, v782⟩,
  ⟨14706317659, 14706317661, v804, v804⟩,
  ⟨14706645211, 14706645213, v811, v811⟩,
  ⟨14707129215, 14707129217, v820, v820⟩,
  ⟨14708504552, 14708504554, v848, v848⟩,
  ⟨14709188940, 14709188942, v862, v862⟩,
  ⟨14709556544, 14709556546, v870, v870⟩]
def setOfPairs5 : List Pair := [
  ⟨14710615285, 14710615287, v891, v891⟩,
  ⟨14711773369, 14711773371, v915, v915⟩,
  ⟨14712257671, 14712257673, v925, v925⟩,
  ⟨14713429604, 14713429606, v949, v949⟩,
  ⟨14714332144, 14714332146, v967, v967⟩,
  ⟨14715014284, 14715014286, v981, v981⟩,
  ⟨14715996015, 14715996017, v1001, v1001⟩,
  ⟨14716970764, 14716970766, v1021, v1021⟩,
  ⟨14717941813, 14717941815, v1040, v1040⟩,
  ⟨14718592872, 14718592874, v1054, v1054⟩]
def setOfPairs6 : List Pair := [
  ⟨14719424944, 14719424946, v1071, v1071⟩,
  ⟨14719929341, 14719929343, v1081, v1081⟩,
  ⟨14720598478, 14720598480, v1095, v1095⟩,
  ⟨14721922637, 14721922639, v1121, v1121⟩,
  ⟨14722489255, 14722489257, v1133, v1133⟩,
  ⟨14723754261, 14723754263, v1159, v1159⟩,
  ⟨14724779739, 14724779741, v1180, v1180⟩,
  ⟨14725863349, 14725863351, v1202, v1202⟩,
  ⟨14726162987, 14726162989, v1208, v1208⟩,
  ⟨14726915854, 14726915856, v1223, v1223⟩]
def setOfPairs7 : List Pair := [
  ⟨14727640543, 14727640545, v1238, v1238⟩,
  ⟨14728706608, 14728706610, v1259, v1259⟩,
  ⟨14729917630, 14729917632, v1284, v1284⟩,
  ⟨14730353852, 14730353854, v1293, v1293⟩,
  ⟨14731022370, 14731022372, v1307, v1307⟩,
  ⟨14731922035, 14731922037, v1325, v1325⟩,
  ⟨14732968083, 14732968085, v1346, v1346⟩,
  ⟨14734004358, 14734004360, v1367, v1367⟩,
  ⟨14734961982, 14734961984, v1387, v1387⟩,
  ⟨14735882420, 14735882422, v1405, v1405⟩]
def setOfPairs8 : List Pair := [
  ⟨14736525920, 14736525922, v1419, v1419⟩,
  ⟨14737478713, 14737478715, v1438, v1438⟩,
  ⟨14737887613, 14737887615, v1446, v1446⟩,
  ⟨14739109361, 14739109363, v1471, v1471⟩,
  ⟨14739576618, 14739576620, v1481, v1481⟩,
  ⟨14740054962, 14740054964, v1490, v1490⟩,
  ⟨14741775898, 14741775900, v1525, v1525⟩,
  ⟨14742682782, 14742682784, v1544, v1544⟩,
  ⟨14743415887, 14743415889, v1559, v1559⟩,
  ⟨14744175568, 14744175570, v1574, v1574⟩]
def setOfPairs9 : List Pair := [
  ⟨14744939137, 14744939139, v1590, v1590⟩,
  ⟨14745874462, 14745874464, v1609, v1609⟩,
  ⟨14746969214, 14746969216, v1631, v1631⟩,
  ⟨14747458746, 14747458748, v1641, v1641⟩,
  ⟨14748236376, 14748236378, v1657, v1657⟩,
  ⟨14749306944, 14749306946, v1679, v1679⟩,
  ⟨14749991085, 14749991087, v1693, v1693⟩,
  ⟨14750681890, 14750681892, v1707, v1707⟩,
  ⟨14751387588, 14751387590, v1721, v1721⟩,
  ⟨14753174600, 14753174602, v1757, v1757⟩]
def setOfPairs10 : List Pair := [
  ⟨14753605682, 14753605684, v1766, v1766⟩,
  ⟨14754788469, 14754788471, v1790, v1790⟩,
  ⟨14755413371, 14755413373, v1803, v1803⟩,
  ⟨14756170316, 14756170318, v1818, v1818⟩,
  ⟨14756437672, 14756437674, v1824, v1824⟩,
  ⟨14757831517, 14757831519, v1852, v1852⟩,
  ⟨14758314389, 14758314391, v1862, v1862⟩,
  ⟨14759695607, 14759695609, v1890, v1890⟩,
  ⟨14760165531, 14760165533, v1900, v1900⟩,
  ⟨14760979277, 14760979279, v1916, v1916⟩]
def setOfPairs11 : List Pair := [
  ⟨14762414391, 14762414393, v1945, v1945⟩,
  ⟨14763117689, 14763117691, v1960, v1960⟩,
  ⟨14763728794, 14763728796, v1972, v1972⟩]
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

def raw : List (Nat × Nat) := [(14668254060,14668254062),
  (14669103518,14669103520),
  (14670118196,14670118198),
  (14670529579,14670529581),
  (14671561253,14671561255),
  (14672318225,14672318227),
  (14673110939,14673110941),
  (14673459644,14673459646),
  (14674707155,14674707157),
  (14676129998,14676130000),
  (14676751681,14676751683),
  (14677977167,14677977169),
  (14678238867,14678238869),
  (14679121967,14679121969),
  (14679784279,14679784281),
  (14681352411,14681352413),
  (14681688504,14681688506),
  (14682387336,14682387338),
  (14683316910,14683316912),
  (14684063290,14684063292),
  (14685116669,14685116671),
  (14686123893,14686123895),
  (14686845821,14686845823),
  (14688310945,14688310947),
  (14688888874,14688888876),
  (14689353096,14689353098),
  (14690383509,14690383511),
  (14690693651,14690693653),
  (14691756369,14691756371),
  (14693012299,14693012301),
  (14693354973,14693354975),
  (14694761025,14694761027),
  (14695541286,14695541288),
  (14696366959,14696366961),
  (14697308374,14697308376),
  (14697951751,14697951753),
  (14698984834,14698984836),
  (14699617738,14699617740),
  (14700708669,14700708671),
  (14701475994,14701475996),
  (14701994684,14701994686),
  (14702835514,14702835516),
  (14703432148,14703432150),
  (14705230491,14705230493),
  (14706317659,14706317661),
  (14706645211,14706645213),
  (14707129215,14707129217),
  (14708504552,14708504554),
  (14709188940,14709188942),
  (14709556544,14709556546),
  (14710615285,14710615287),
  (14711773369,14711773371),
  (14712257671,14712257673),
  (14713429604,14713429606),
  (14714332144,14714332146),
  (14715014284,14715014286),
  (14715996015,14715996017),
  (14716970764,14716970766),
  (14717941813,14717941815),
  (14718592872,14718592874),
  (14719424944,14719424946),
  (14719929341,14719929343),
  (14720598478,14720598480),
  (14721922637,14721922639),
  (14722489255,14722489257),
  (14723754261,14723754263),
  (14724779739,14724779741),
  (14725863349,14725863351),
  (14726162987,14726162989),
  (14726915854,14726915856),
  (14727640543,14727640545),
  (14728706608,14728706610),
  (14729917630,14729917632),
  (14730353852,14730353854),
  (14731022370,14731022372),
  (14731922035,14731922037),
  (14732968083,14732968085),
  (14734004358,14734004360),
  (14734961982,14734961984),
  (14735882420,14735882422),
  (14736525920,14736525922),
  (14737478713,14737478715),
  (14737887613,14737887615),
  (14739109361,14739109363),
  (14739576618,14739576620),
  (14740054962,14740054964),
  (14741775898,14741775900),
  (14742682782,14742682784),
  (14743415887,14743415889),
  (14744175568,14744175570),
  (14744939137,14744939139),
  (14745874462,14745874464),
  (14746969214,14746969216),
  (14747458746,14747458748),
  (14748236376,14748236378),
  (14749306944,14749306946),
  (14749991085,14749991087),
  (14750681890,14750681892),
  (14751387588,14751387590),
  (14753174600,14753174602),
  (14753605682,14753605684),
  (14754788469,14754788471),
  (14755413371,14755413373),
  (14756170316,14756170318),
  (14756437672,14756437674),
  (14757831517,14757831519),
  (14758314389,14758314391),
  (14759695607,14759695609),
  (14760165531,14760165533),
  (14760979277,14760979279),
  (14762414391,14762414393),
  (14763117689,14763117691),
  (14763728794,14763728796)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G13988.ClosedWindow
