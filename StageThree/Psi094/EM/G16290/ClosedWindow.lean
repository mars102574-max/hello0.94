import Psi094.EM.G16290.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G16290.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G16290.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G16290 Generated.Psi094.EM.G16290.Core Generated.Psi094.EM.G16290.Phase3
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


def anc := _root_.Psi094.Tail.anchor 26 0
open Generated.Psi094.EM.G16290.Stencil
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
  ⟨17081617736, 17081617738, v20, v20⟩,
  ⟨17082512229, 17082512231, v38, v38⟩,
  ⟨17083058654, 17083058656, v50, v50⟩,
  ⟨17083848643, 17083848645, v66, v66⟩,
  ⟨17084548027, 17084548029, v80, v80⟩,
  ⟨17085762236, 17085762238, v105, v105⟩,
  ⟨17086044977, 17086044979, v110, v110⟩,
  ⟨17087369854, 17087369856, v137, v137⟩,
  ⟨17088020636, 17088020638, v151, v151⟩,
  ⟨17088623832, 17088623834, v163, v163⟩]
def setOfPairs1 : List Pair := [
  ⟨17089443721, 17089443723, v179, v179⟩,
  ⟨17090346462, 17090346464, v198, v198⟩,
  ⟨17091814537, 17091814539, v228, v228⟩,
  ⟨17092618082, 17092618084, v244, v244⟩,
  ⟨17093449409, 17093449411, v261, v261⟩,
  ⟨17093621973, 17093621975, v264, v264⟩,
  ⟨17094711426, 17094711428, v287, v287⟩,
  ⟨17095728079, 17095728081, v307, v307⟩,
  ⟨17096143224, 17096143226, v316, v316⟩,
  ⟨17096991900, 17096991902, v333, v333⟩]
def setOfPairs2 : List Pair := [
  ⟨17097773776, 17097773778, v349, v349⟩,
  ⟨17099059744, 17099059746, v375, v375⟩,
  ⟨17100051681, 17100051683, v395, v395⟩,
  ⟨17100735561, 17100735563, v409, v409⟩,
  ⟨17101399147, 17101399149, v423, v423⟩,
  ⟨17102464322, 17102464324, v444, v444⟩,
  ⟨17102941456, 17102941458, v454, v454⟩,
  ⟨17104214332, 17104214334, v480, v480⟩,
  ⟨17105052283, 17105052285, v497, v497⟩,
  ⟨17105508477, 17105508479, v506, v506⟩]
def setOfPairs3 : List Pair := [
  ⟨17106245599, 17106245601, v521, v521⟩,
  ⟨17107191412, 17107191414, v541, v541⟩,
  ⟨17107691278, 17107691280, v551, v551⟩,
  ⟨17108994714, 17108994716, v577, v577⟩,
  ⟨17110034935, 17110034937, v598, v598⟩,
  ⟨17110966601, 17110966603, v617, v617⟩,
  ⟨17111633578, 17111633580, v631, v631⟩,
  ⟨17112792145, 17112792147, v654, v654⟩,
  ⟨17113239024, 17113239026, v664, v664⟩,
  ⟨17113671688, 17113671690, v672, v672⟩]
def setOfPairs4 : List Pair := [
  ⟨17114383322, 17114383324, v687, v687⟩,
  ⟨17116020262, 17116020264, v720, v720⟩,
  ⟨17116386708, 17116386710, v728, v728⟩,
  ⟨17117214831, 17117214833, v744, v744⟩,
  ⟨17118139232, 17118139234, v763, v763⟩,
  ⟨17118984331, 17118984333, v780, v780⟩,
  ⟨17120093075, 17120093077, v803, v803⟩,
  ⟨17120956975, 17120956977, v821, v821⟩,
  ⟨17121440400, 17121440402, v830, v830⟩,
  ⟨17122741273, 17122741275, v857, v857⟩]
def setOfPairs5 : List Pair := [
  ⟨17123276211, 17123276213, v868, v868⟩,
  ⟨17124149513, 17124149515, v886, v886⟩,
  ⟨17124699334, 17124699336, v897, v897⟩,
  ⟨17125617497, 17125617499, v915, v915⟩,
  ⟨17126263791, 17126263793, v929, v929⟩,
  ⟨17126966076, 17126966078, v943, v943⟩,
  ⟨17128621696, 17128621698, v977, v977⟩,
  ⟨17129681579, 17129681581, v998, v998⟩,
  ⟨17130102318, 17130102320, v1007, v1007⟩,
  ⟨17130533160, 17130533162, v1015, v1015⟩]
def setOfPairs6 : List Pair := [
  ⟨17131715944, 17131715946, v1039, v1039⟩,
  ⟨17132380887, 17132380889, v1053, v1053⟩,
  ⟨17133298880, 17133298882, v1072, v1072⟩,
  ⟨17134265969, 17134265971, v1091, v1091⟩,
  ⟨17134629674, 17134629676, v1099, v1099⟩,
  ⟨17135737693, 17135737695, v1121, v1121⟩,
  ⟨17136707565, 17136707567, v1141, v1141⟩,
  ⟨17137216476, 17137216478, v1151, v1151⟩,
  ⟨17138288291, 17138288293, v1173, v1173⟩,
  ⟨17139195609, 17139195611, v1192, v1192⟩]
def setOfPairs7 : List Pair := [
  ⟨17140481675, 17140481677, v1218, v1218⟩,
  ⟨17141217208, 17141217210, v1233, v1233⟩,
  ⟨17141477582, 17141477584, v1238, v1238⟩,
  ⟨17142793633, 17142793635, v1265, v1265⟩,
  ⟨17142936487, 17142936489, v1268, v1268⟩,
  ⟨17144069859, 17144069861, v1291, v1291⟩,
  ⟨17144548497, 17144548499, v1301, v1301⟩,
  ⟨17145951501, 17145951503, v1329, v1329⟩,
  ⟨17146668677, 17146668679, v1344, v1344⟩,
  ⟨17147541583, 17147541585, v1361, v1361⟩]
def setOfPairs8 : List Pair := [
  ⟨17148775087, 17148775089, v1387, v1387⟩,
  ⟨17149382227, 17149382229, v1399, v1399⟩,
  ⟨17149980086, 17149980088, v1411, v1411⟩,
  ⟨17150836798, 17150836800, v1429, v1429⟩,
  ⟨17151613917, 17151613919, v1444, v1444⟩,
  ⟨17152707859, 17152707861, v1467, v1467⟩,
  ⟨17153751900, 17153751902, v1488, v1488⟩,
  ⟨17154001357, 17154001359, v1493, v1493⟩,
  ⟨17154731817, 17154731819, v1508, v1508⟩,
  ⟨17155368828, 17155368830, v1521, v1521⟩]
def setOfPairs9 : List Pair := [
  ⟨17156941432, 17156941434, v1553, v1553⟩,
  ⟨17157781860, 17157781862, v1570, v1570⟩,
  ⟨17158707349, 17158707351, v1589, v1589⟩,
  ⟨17159481415, 17159481417, v1604, v1604⟩,
  ⟨17160307564, 17160307566, v1621, v1621⟩,
  ⟨17160786895, 17160786897, v1631, v1631⟩,
  ⟨17161825581, 17161825583, v1652, v1652⟩,
  ⟨17162370154, 17162370156, v1663, v1663⟩,
  ⟨17163128578, 17163128580, v1679, v1679⟩,
  ⟨17164263220, 17164263222, v1702, v1702⟩]
def setOfPairs10 : List Pair := [
  ⟨17165117601, 17165117603, v1719, v1719⟩,
  ⟨17165939164, 17165939166, v1736, v1736⟩,
  ⟨17167103294, 17167103296, v1759, v1759⟩,
  ⟨17167683832, 17167683834, v1771, v1771⟩,
  ⟨17168175955, 17168175957, v1781, v1781⟩,
  ⟨17169719104, 17169719106, v1813, v1813⟩,
  ⟨17170489490, 17170489492, v1828, v1828⟩,
  ⟨17170832210, 17170832212, v1835, v1835⟩,
  ⟨17171901952, 17171901954, v1857, v1857⟩,
  ⟨17172300916, 17172300918, v1865, v1865⟩]
def setOfPairs11 : List Pair := [
  ⟨17173488540, 17173488542, v1889, v1889⟩,
  ⟨17174319667, 17174319669, v1906, v1906⟩,
  ⟨17174483348, 17174483350, v1910, v1910⟩,
  ⟨17176328033, 17176328035, v1947, v1947⟩,
  ⟨17177258284, 17177258286, v1966, v1966⟩,
  ⟨17178053785, 17178053787, v1982, v1982⟩,
  ⟨17178516054, 17178516056, v1992, v1992⟩,
  ⟨17179407868, 17179407870, v2010, v2010⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111, 112, 112, 113, 113, 114, 114, 115, 115, 116, 116, 117, 117]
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

def raw : List (Nat × Nat) := [(17081617736,17081617738),
  (17082512229,17082512231),
  (17083058654,17083058656),
  (17083848643,17083848645),
  (17084548027,17084548029),
  (17085762236,17085762238),
  (17086044977,17086044979),
  (17087369854,17087369856),
  (17088020636,17088020638),
  (17088623832,17088623834),
  (17089443721,17089443723),
  (17090346462,17090346464),
  (17091814537,17091814539),
  (17092618082,17092618084),
  (17093449409,17093449411),
  (17093621973,17093621975),
  (17094711426,17094711428),
  (17095728079,17095728081),
  (17096143224,17096143226),
  (17096991900,17096991902),
  (17097773776,17097773778),
  (17099059744,17099059746),
  (17100051681,17100051683),
  (17100735561,17100735563),
  (17101399147,17101399149),
  (17102464322,17102464324),
  (17102941456,17102941458),
  (17104214332,17104214334),
  (17105052283,17105052285),
  (17105508477,17105508479),
  (17106245599,17106245601),
  (17107191412,17107191414),
  (17107691278,17107691280),
  (17108994714,17108994716),
  (17110034935,17110034937),
  (17110966601,17110966603),
  (17111633578,17111633580),
  (17112792145,17112792147),
  (17113239024,17113239026),
  (17113671688,17113671690),
  (17114383322,17114383324),
  (17116020262,17116020264),
  (17116386708,17116386710),
  (17117214831,17117214833),
  (17118139232,17118139234),
  (17118984331,17118984333),
  (17120093075,17120093077),
  (17120956975,17120956977),
  (17121440400,17121440402),
  (17122741273,17122741275),
  (17123276211,17123276213),
  (17124149513,17124149515),
  (17124699334,17124699336),
  (17125617497,17125617499),
  (17126263791,17126263793),
  (17126966076,17126966078),
  (17128621696,17128621698),
  (17129681579,17129681581),
  (17130102318,17130102320),
  (17130533160,17130533162),
  (17131715944,17131715946),
  (17132380887,17132380889),
  (17133298880,17133298882),
  (17134265969,17134265971),
  (17134629674,17134629676),
  (17135737693,17135737695),
  (17136707565,17136707567),
  (17137216476,17137216478),
  (17138288291,17138288293),
  (17139195609,17139195611),
  (17140481675,17140481677),
  (17141217208,17141217210),
  (17141477582,17141477584),
  (17142793633,17142793635),
  (17142936487,17142936489),
  (17144069859,17144069861),
  (17144548497,17144548499),
  (17145951501,17145951503),
  (17146668677,17146668679),
  (17147541583,17147541585),
  (17148775087,17148775089),
  (17149382227,17149382229),
  (17149980086,17149980088),
  (17150836798,17150836800),
  (17151613917,17151613919),
  (17152707859,17152707861),
  (17153751900,17153751902),
  (17154001357,17154001359),
  (17154731817,17154731819),
  (17155368828,17155368830),
  (17156941432,17156941434),
  (17157781860,17157781862),
  (17158707349,17158707351),
  (17159481415,17159481417),
  (17160307564,17160307566),
  (17160786895,17160786897),
  (17161825581,17161825583),
  (17162370154,17162370156),
  (17163128578,17163128580),
  (17164263220,17164263222),
  (17165117601,17165117603),
  (17165939164,17165939166),
  (17167103294,17167103296),
  (17167683832,17167683834),
  (17168175955,17168175957),
  (17169719104,17169719106),
  (17170489490,17170489492),
  (17170832210,17170832212),
  (17171901952,17171901954),
  (17172300916,17172300918),
  (17173488540,17173488542),
  (17174319667,17174319669),
  (17174483348,17174483350),
  (17176328033,17176328035),
  (17177258284,17177258286),
  (17178053785,17178053787),
  (17178516054,17178516056),
  (17179407868,17179407870)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G16290.ClosedWindow
