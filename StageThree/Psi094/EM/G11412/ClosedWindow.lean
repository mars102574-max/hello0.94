import Psi094.EM.G11412.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G11412.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G11412.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G11412 Generated.Psi094.EM.G11412.Core Generated.Psi094.EM.G11412.Phase3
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
open Generated.Psi094.EM.G11412.Stencil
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
  ⟨11967235653, 11967235655, v32, v32⟩,
  ⟨11967554225, 11967554227, v38, v38⟩,
  ⟨11968550327, 11968550329, v59, v59⟩,
  ⟨11969664682, 11969664684, v81, v81⟩,
  ⟨11970564900, 11970564902, v100, v100⟩,
  ⟨11971458566, 11971458568, v118, v118⟩,
  ⟨11972133814, 11972133816, v132, v132⟩,
  ⟨11972860548, 11972860550, v146, v146⟩,
  ⟨11973656569, 11973656571, v162, v162⟩,
  ⟨11974452916, 11974452918, v179, v179⟩]
def setOfPairs1 : List Pair := [
  ⟨11975320538, 11975320540, v196, v196⟩,
  ⟨11976695460, 11976695462, v224, v224⟩,
  ⟨11977631445, 11977631447, v243, v243⟩,
  ⟨11978662439, 11978662441, v264, v264⟩,
  ⟨11979229691, 11979229693, v276, v276⟩,
  ⟨11980121902, 11980121904, v294, v294⟩,
  ⟨11980776869, 11980776871, v307, v307⟩,
  ⟨11981305780, 11981305782, v318, v318⟩,
  ⟨11982948588, 11982948590, v352, v352⟩,
  ⟨11983771573, 11983771575, v368, v368⟩]
def setOfPairs2 : List Pair := [
  ⟨11984004752, 11984004754, v373, v373⟩,
  ⟨11984875549, 11984875551, v391, v391⟩,
  ⟨11986400261, 11986400263, v422, v422⟩,
  ⟨11987000566, 11987000568, v434, v434⟩,
  ⟨11988251090, 11988251092, v459, v459⟩,
  ⟨11988884990, 11988884992, v472, v472⟩,
  ⟨11989819608, 11989819610, v491, v491⟩,
  ⟨11990806252, 11990806254, v511, v511⟩,
  ⟨11991325481, 11991325483, v522, v522⟩,
  ⟨11992080469, 11992080471, v537, v537⟩]
def setOfPairs3 : List Pair := [
  ⟨11992735685, 11992735687, v551, v551⟩,
  ⟨11993879579, 11993879581, v574, v574⟩,
  ⟨11994900636, 11994900638, v595, v595⟩,
  ⟨11996306982, 11996306984, v623, v623⟩,
  ⟨11996978849, 11996978851, v637, v637⟩,
  ⟨11997419340, 11997419342, v646, v646⟩,
  ⟨11998387858, 11998387860, v666, v666⟩,
  ⟨11999491956, 11999491958, v688, v688⟩,
  ⟨12000223075, 12000223077, v703, v703⟩,
  ⟨12001218054, 12001218056, v723, v723⟩]
def setOfPairs4 : List Pair := [
  ⟨12001634570, 12001634572, v732, v732⟩,
  ⟨12002965211, 12002965213, v759, v759⟩,
  ⟨12003385424, 12003385426, v767, v767⟩,
  ⟨12004502497, 12004502499, v790, v790⟩,
  ⟨12005172484, 12005172486, v804, v804⟩,
  ⟨12006868595, 12006868597, v838, v838⟩,
  ⟨12007723432, 12007723434, v856, v856⟩,
  ⟨12008132505, 12008132507, v864, v864⟩,
  ⟨12008952627, 12008952629, v881, v881⟩,
  ⟨12009810027, 12009810029, v898, v898⟩]
def setOfPairs5 : List Pair := [
  ⟨12010437696, 12010437698, v911, v911⟩,
  ⟨12011571434, 12011571436, v934, v934⟩,
  ⟨12012200883, 12012200885, v947, v947⟩,
  ⟨12013456325, 12013456327, v972, v972⟩,
  ⟨12014167257, 12014167259, v987, v987⟩,
  ⟨12015254950, 12015254952, v1009, v1009⟩,
  ⟨12016333256, 12016333258, v1031, v1031⟩,
  ⟨12016903272, 12016903274, v1042, v1042⟩,
  ⟨12017558445, 12017558447, v1056, v1056⟩,
  ⟨12018871614, 12018871616, v1082, v1082⟩]
def setOfPairs6 : List Pair := [
  ⟨12019626753, 12019626755, v1098, v1098⟩,
  ⟨12020572668, 12020572670, v1117, v1117⟩,
  ⟨12021022863, 12021022865, v1126, v1126⟩,
  ⟨12021834428, 12021834430, v1143, v1143⟩,
  ⟨12022417891, 12022417893, v1155, v1155⟩,
  ⟨12024202626, 12024202628, v1191, v1191⟩,
  ⟨12025112751, 12025112753, v1209, v1209⟩,
  ⟨12025724743, 12025724745, v1222, v1222⟩,
  ⟨12026724142, 12026724144, v1242, v1242⟩,
  ⟨12027787407, 12027787409, v1264, v1264⟩]
def setOfPairs7 : List Pair := [
  ⟨12028098951, 12028098953, v1270, v1270⟩,
  ⟨12028774286, 12028774288, v1284, v1284⟩,
  ⟨12030209188, 12030209190, v1313, v1313⟩,
  ⟨12030555030, 12030555032, v1320, v1320⟩,
  ⟨12031969749, 12031969751, v1349, v1349⟩,
  ⟨12032539664, 12032539666, v1360, v1360⟩,
  ⟨12033382305, 12033382307, v1378, v1378⟩,
  ⟨12034638842, 12034638844, v1403, v1403⟩,
  ⟨12035203778, 12035203780, v1415, v1415⟩,
  ⟨12036486024, 12036486026, v1441, v1441⟩]
def setOfPairs8 : List Pair := [
  ⟨12037481121, 12037481123, v1461, v1461⟩,
  ⟨12037968579, 12037968581, v1471, v1471⟩,
  ⟨12038533269, 12038533271, v1482, v1482⟩,
  ⟨12039587680, 12039587682, v1504, v1504⟩,
  ⟨12040451859, 12040451861, v1521, v1521⟩,
  ⟨12041213029, 12041213031, v1537, v1537⟩,
  ⟨12041859395, 12041859397, v1550, v1550⟩,
  ⟨12043654822, 12043654824, v1587, v1587⟩,
  ⟨12044428596, 12044428598, v1602, v1602⟩,
  ⟨12045231225, 12045231227, v1619, v1619⟩]
def setOfPairs9 : List Pair := [
  ⟨12045706506, 12045706508, v1628, v1628⟩,
  ⟨12046518469, 12046518471, v1645, v1645⟩,
  ⟨12047573666, 12047573668, v1666, v1666⟩,
  ⟨12048630764, 12048630766, v1688, v1688⟩,
  ⟨12049345874, 12049345876, v1702, v1702⟩,
  ⟨12050009631, 12050009633, v1716, v1716⟩,
  ⟨12050932451, 12050932453, v1735, v1735⟩,
  ⟨12051709800, 12051709802, v1750, v1750⟩,
  ⟨12052855909, 12052855911, v1774, v1774⟩,
  ⟨12053920164, 12053920166, v1795, v1795⟩]
def setOfPairs10 : List Pair := [
  ⟨12054919875, 12054919877, v1816, v1816⟩,
  ⟨12055649311, 12055649313, v1831, v1831⟩,
  ⟨12056400983, 12056400985, v1846, v1846⟩,
  ⟨12057665148, 12057665150, v1872, v1872⟩,
  ⟨12057780938, 12057780940, v1874, v1874⟩,
  ⟨12058484483, 12058484485, v1888, v1888⟩,
  ⟨12059509593, 12059509595, v1909, v1909⟩,
  ⟨12061127891, 12061127893, v1942, v1942⟩,
  ⟨12061367315, 12061367317, v1947, v1947⟩,
  ⟨12062813711, 12062813713, v1976, v1976⟩]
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

def raw : List (Nat × Nat) := [(11967235653,11967235655),
  (11967554225,11967554227),
  (11968550327,11968550329),
  (11969664682,11969664684),
  (11970564900,11970564902),
  (11971458566,11971458568),
  (11972133814,11972133816),
  (11972860548,11972860550),
  (11973656569,11973656571),
  (11974452916,11974452918),
  (11975320538,11975320540),
  (11976695460,11976695462),
  (11977631445,11977631447),
  (11978662439,11978662441),
  (11979229691,11979229693),
  (11980121902,11980121904),
  (11980776869,11980776871),
  (11981305780,11981305782),
  (11982948588,11982948590),
  (11983771573,11983771575),
  (11984004752,11984004754),
  (11984875549,11984875551),
  (11986400261,11986400263),
  (11987000566,11987000568),
  (11988251090,11988251092),
  (11988884990,11988884992),
  (11989819608,11989819610),
  (11990806252,11990806254),
  (11991325481,11991325483),
  (11992080469,11992080471),
  (11992735685,11992735687),
  (11993879579,11993879581),
  (11994900636,11994900638),
  (11996306982,11996306984),
  (11996978849,11996978851),
  (11997419340,11997419342),
  (11998387858,11998387860),
  (11999491956,11999491958),
  (12000223075,12000223077),
  (12001218054,12001218056),
  (12001634570,12001634572),
  (12002965211,12002965213),
  (12003385424,12003385426),
  (12004502497,12004502499),
  (12005172484,12005172486),
  (12006868595,12006868597),
  (12007723432,12007723434),
  (12008132505,12008132507),
  (12008952627,12008952629),
  (12009810027,12009810029),
  (12010437696,12010437698),
  (12011571434,12011571436),
  (12012200883,12012200885),
  (12013456325,12013456327),
  (12014167257,12014167259),
  (12015254950,12015254952),
  (12016333256,12016333258),
  (12016903272,12016903274),
  (12017558445,12017558447),
  (12018871614,12018871616),
  (12019626753,12019626755),
  (12020572668,12020572670),
  (12021022863,12021022865),
  (12021834428,12021834430),
  (12022417891,12022417893),
  (12024202626,12024202628),
  (12025112751,12025112753),
  (12025724743,12025724745),
  (12026724142,12026724144),
  (12027787407,12027787409),
  (12028098951,12028098953),
  (12028774286,12028774288),
  (12030209188,12030209190),
  (12030555030,12030555032),
  (12031969749,12031969751),
  (12032539664,12032539666),
  (12033382305,12033382307),
  (12034638842,12034638844),
  (12035203778,12035203780),
  (12036486024,12036486026),
  (12037481121,12037481123),
  (12037968579,12037968581),
  (12038533269,12038533271),
  (12039587680,12039587682),
  (12040451859,12040451861),
  (12041213029,12041213031),
  (12041859395,12041859397),
  (12043654822,12043654824),
  (12044428596,12044428598),
  (12045231225,12045231227),
  (12045706506,12045706508),
  (12046518469,12046518471),
  (12047573666,12047573668),
  (12048630764,12048630766),
  (12049345874,12049345876),
  (12050009631,12050009633),
  (12050932451,12050932453),
  (12051709800,12051709802),
  (12052855909,12052855911),
  (12053920164,12053920166),
  (12054919875,12054919877),
  (12055649311,12055649313),
  (12056400983,12056400985),
  (12057665148,12057665150),
  (12057780938,12057780940),
  (12058484483,12058484485),
  (12059509593,12059509595),
  (12061127891,12061127893),
  (12061367315,12061367317),
  (12062813711,12062813713)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G11412.ClosedWindow
