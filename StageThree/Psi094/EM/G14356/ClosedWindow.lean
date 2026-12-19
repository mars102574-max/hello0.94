import Psi094.EM.G14356.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G14356.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G14356.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G14356 Generated.Psi094.EM.G14356.Core Generated.Psi094.EM.G14356.Phase3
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


def anc := _root_.Psi094.Tail.anchor 5 13
open Generated.Psi094.EM.G14356.Stencil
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
  ⟨15053757193, 15053757195, v22, v22⟩,
  ⟨15054582224, 15054582226, v39, v39⟩,
  ⟨15055191259, 15055191261, v51, v51⟩,
  ⟨15056159515, 15056159517, v71, v71⟩,
  ⟨15057619557, 15057619559, v101, v101⟩,
  ⟨15058148569, 15058148571, v111, v111⟩,
  ⟨15058757366, 15058757368, v124, v124⟩,
  ⟨15059994118, 15059994120, v149, v149⟩,
  ⟨15060874189, 15060874191, v167, v167⟩,
  ⟨15061360466, 15061360468, v177, v177⟩]
def setOfPairs1 : List Pair := [
  ⟨15062114074, 15062114076, v192, v192⟩,
  ⟨15062858664, 15062858666, v207, v207⟩,
  ⟨15063495416, 15063495418, v220, v220⟩,
  ⟨15064798903, 15064798905, v247, v247⟩,
  ⟨15066105752, 15066105754, v273, v273⟩,
  ⟨15066739366, 15066739368, v286, v286⟩,
  ⟨15067434113, 15067434115, v300, v300⟩,
  ⟨15068527938, 15068527940, v322, v322⟩,
  ⟨15068916930, 15068916932, v330, v330⟩,
  ⟨15069820716, 15069820718, v349, v349⟩]
def setOfPairs2 : List Pair := [
  ⟨15071071531, 15071071533, v374, v374⟩,
  ⟨15071600482, 15071600484, v385, v385⟩,
  ⟨15072206923, 15072206925, v397, v397⟩,
  ⟨15073336849, 15073336851, v420, v420⟩,
  ⟨15074167840, 15074167842, v437, v437⟩,
  ⟨15074798786, 15074798788, v450, v450⟩,
  ⟨15075789823, 15075789825, v470, v470⟩,
  ⟨15077278914, 15077278916, v501, v501⟩,
  ⟨15077874153, 15077874155, v513, v513⟩,
  ⟨15078840273, 15078840275, v532, v532⟩]
def setOfPairs3 : List Pair := [
  ⟨15079206651, 15079206653, v540, v540⟩,
  ⟨15079860374, 15079860376, v553, v553⟩,
  ⟨15080947606, 15080947608, v575, v575⟩,
  ⟨15081754259, 15081754261, v592, v592⟩,
  ⟨15082475514, 15082475516, v606, v606⟩,
  ⟨15083437729, 15083437731, v626, v626⟩,
  ⟨15084543031, 15084543033, v648, v648⟩,
  ⟨15085564193, 15085564195, v669, v669⟩,
  ⟨15086401217, 15086401219, v686, v686⟩,
  ⟨15086770110, 15086770112, v694, v694⟩]
def setOfPairs4 : List Pair := [
  ⟨15088002910, 15088002912, v719, v719⟩,
  ⟨15088566514, 15088566516, v730, v730⟩,
  ⟨15089759493, 15089759495, v754, v754⟩,
  ⟨15090460808, 15090460810, v769, v769⟩,
  ⟨15091309316, 15091309318, v786, v786⟩,
  ⟨15091772606, 15091772608, v795, v795⟩,
  ⟨15092382380, 15092382382, v808, v808⟩,
  ⟨15093691082, 15093691084, v834, v834⟩,
  ⟨15095055264, 15095055266, v862, v862⟩,
  ⟨15095793557, 15095793559, v877, v877⟩]
def setOfPairs5 : List Pair := [
  ⟨15096413445, 15096413447, v890, v890⟩,
  ⟨15097327487, 15097327489, v908, v908⟩,
  ⟨15098432534, 15098432536, v931, v931⟩,
  ⟨15098583802, 15098583804, v934, v934⟩,
  ⟨15099697218, 15099697220, v957, v957⟩,
  ⟨15100062400, 15100062402, v964, v964⟩,
  ⟨15101765493, 15101765495, v999, v999⟩,
  ⟨15102380143, 15102380145, v1011, v1011⟩,
  ⟨15102733372, 15102733374, v1018, v1018⟩,
  ⟨15104383417, 15104383419, v1052, v1052⟩]
def setOfPairs6 : List Pair := [
  ⟨15104714246, 15104714248, v1059, v1059⟩,
  ⟨15105731059, 15105731061, v1079, v1079⟩,
  ⟨15106978289, 15106978291, v1105, v1105⟩,
  ⟨15107526890, 15107526892, v1116, v1116⟩,
  ⟨15108266486, 15108266488, v1131, v1131⟩,
  ⟨15109227244, 15109227246, v1151, v1151⟩,
  ⟨15109702855, 15109702857, v1160, v1160⟩,
  ⟨15110633050, 15110633052, v1179, v1179⟩,
  ⟨15111436640, 15111436642, v1195, v1195⟩,
  ⟨15112217282, 15112217284, v1211, v1211⟩]
def setOfPairs7 : List Pair := [
  ⟨15113567867, 15113567869, v1239, v1239⟩,
  ⟨15114775814, 15114775816, v1263, v1263⟩,
  ⟨15115494246, 15115494248, v1278, v1278⟩,
  ⟨15115834595, 15115834597, v1285, v1285⟩,
  ⟨15116477948, 15116477950, v1298, v1298⟩,
  ⟨15117599771, 15117599773, v1321, v1321⟩,
  ⟨15118571553, 15118571555, v1341, v1341⟩,
  ⟨15119485194, 15119485196, v1359, v1359⟩,
  ⟨15119938544, 15119938546, v1368, v1368⟩,
  ⟨15120945384, 15120945386, v1389, v1389⟩]
def setOfPairs8 : List Pair := [
  ⟨15121582375, 15121582377, v1402, v1402⟩,
  ⟨15123084079, 15123084081, v1432, v1432⟩,
  ⟨15123314960, 15123314962, v1437, v1437⟩,
  ⟨15124748308, 15124748310, v1466, v1466⟩,
  ⟨15125521880, 15125521882, v1482, v1482⟩,
  ⟨15126368223, 15126368225, v1499, v1499⟩,
  ⟨15127166080, 15127166082, v1515, v1515⟩,
  ⟨15127743989, 15127743991, v1527, v1527⟩,
  ⟨15128518445, 15128518447, v1543, v1543⟩,
  ⟨15129239401, 15129239403, v1558, v1558⟩]
def setOfPairs9 : List Pair := [
  ⟨15130017351, 15130017353, v1573, v1573⟩,
  ⟨15131392269, 15131392271, v1601, v1601⟩,
  ⟨15132492401, 15132492403, v1624, v1624⟩,
  ⟨15132866408, 15132866410, v1631, v1631⟩,
  ⟨15133882489, 15133882491, v1652, v1652⟩,
  ⟨15134989942, 15134989944, v1675, v1675⟩,
  ⟨15135483636, 15135483638, v1685, v1685⟩,
  ⟨15136246281, 15136246283, v1700, v1700⟩,
  ⟨15137226832, 15137226834, v1720, v1720⟩,
  ⟨15138184716, 15138184718, v1740, v1740⟩]
def setOfPairs10 : List Pair := [
  ⟨15138847737, 15138847739, v1753, v1753⟩,
  ⟨15139804304, 15139804306, v1773, v1773⟩,
  ⟨15140217747, 15140217749, v1781, v1781⟩,
  ⟨15140996877, 15140996879, v1797, v1797⟩,
  ⟨15142876855, 15142876857, v1835, v1835⟩,
  ⟨15143350754, 15143350756, v1845, v1845⟩,
  ⟨15144337869, 15144337871, v1865, v1865⟩,
  ⟨15144952684, 15144952686, v1877, v1877⟩,
  ⟨15145792115, 15145792117, v1894, v1894⟩,
  ⟨15146493799, 15146493801, v1909, v1909⟩]
def setOfPairs11 : List Pair := [
  ⟨15147058076, 15147058078, v1920, v1920⟩,
  ⟨15148413816, 15148413818, v1948, v1948⟩,
  ⟨15148892647, 15148892649, v1958, v1958⟩,
  ⟨15149744789, 15149744791, v1975, v1975⟩]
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

def raw : List (Nat × Nat) := [(15053757193,15053757195),
  (15054582224,15054582226),
  (15055191259,15055191261),
  (15056159515,15056159517),
  (15057619557,15057619559),
  (15058148569,15058148571),
  (15058757366,15058757368),
  (15059994118,15059994120),
  (15060874189,15060874191),
  (15061360466,15061360468),
  (15062114074,15062114076),
  (15062858664,15062858666),
  (15063495416,15063495418),
  (15064798903,15064798905),
  (15066105752,15066105754),
  (15066739366,15066739368),
  (15067434113,15067434115),
  (15068527938,15068527940),
  (15068916930,15068916932),
  (15069820716,15069820718),
  (15071071531,15071071533),
  (15071600482,15071600484),
  (15072206923,15072206925),
  (15073336849,15073336851),
  (15074167840,15074167842),
  (15074798786,15074798788),
  (15075789823,15075789825),
  (15077278914,15077278916),
  (15077874153,15077874155),
  (15078840273,15078840275),
  (15079206651,15079206653),
  (15079860374,15079860376),
  (15080947606,15080947608),
  (15081754259,15081754261),
  (15082475514,15082475516),
  (15083437729,15083437731),
  (15084543031,15084543033),
  (15085564193,15085564195),
  (15086401217,15086401219),
  (15086770110,15086770112),
  (15088002910,15088002912),
  (15088566514,15088566516),
  (15089759493,15089759495),
  (15090460808,15090460810),
  (15091309316,15091309318),
  (15091772606,15091772608),
  (15092382380,15092382382),
  (15093691082,15093691084),
  (15095055264,15095055266),
  (15095793557,15095793559),
  (15096413445,15096413447),
  (15097327487,15097327489),
  (15098432534,15098432536),
  (15098583802,15098583804),
  (15099697218,15099697220),
  (15100062400,15100062402),
  (15101765493,15101765495),
  (15102380143,15102380145),
  (15102733372,15102733374),
  (15104383417,15104383419),
  (15104714246,15104714248),
  (15105731059,15105731061),
  (15106978289,15106978291),
  (15107526890,15107526892),
  (15108266486,15108266488),
  (15109227244,15109227246),
  (15109702855,15109702857),
  (15110633050,15110633052),
  (15111436640,15111436642),
  (15112217282,15112217284),
  (15113567867,15113567869),
  (15114775814,15114775816),
  (15115494246,15115494248),
  (15115834595,15115834597),
  (15116477948,15116477950),
  (15117599771,15117599773),
  (15118571553,15118571555),
  (15119485194,15119485196),
  (15119938544,15119938546),
  (15120945384,15120945386),
  (15121582375,15121582377),
  (15123084079,15123084081),
  (15123314960,15123314962),
  (15124748308,15124748310),
  (15125521880,15125521882),
  (15126368223,15126368225),
  (15127166080,15127166082),
  (15127743989,15127743991),
  (15128518445,15128518447),
  (15129239401,15129239403),
  (15130017351,15130017353),
  (15131392269,15131392271),
  (15132492401,15132492403),
  (15132866408,15132866410),
  (15133882489,15133882491),
  (15134989942,15134989944),
  (15135483636,15135483638),
  (15136246281,15136246283),
  (15137226832,15137226834),
  (15138184716,15138184718),
  (15138847737,15138847739),
  (15139804304,15139804306),
  (15140217747,15140217749),
  (15140996877,15140996879),
  (15142876855,15142876857),
  (15143350754,15143350756),
  (15144337869,15144337871),
  (15144952684,15144952686),
  (15145792115,15145792117),
  (15146493799,15146493801),
  (15147058076,15147058078),
  (15148413816,15148413818),
  (15148892647,15148892649),
  (15149744789,15149744791)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G14356.ClosedWindow
