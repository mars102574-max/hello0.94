import Psi094.EM.G15644.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G15644.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G15644.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G15644 Generated.Psi094.EM.G15644.Core Generated.Psi094.EM.G15644.Phase3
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


def anc := _root_.Psi094.Tail.anchor 10 10
open Generated.Psi094.EM.G15644.Stencil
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
  ⟨16404355763, 16404355765, v23, v23⟩,
  ⟨16404602878, 16404602880, v28, v28⟩,
  ⟨16405445699, 16405445701, v45, v45⟩,
  ⟨16406649005, 16406649007, v69, v69⟩,
  ⟨16407396337, 16407396339, v84, v84⟩,
  ⟨16408931251, 16408931253, v116, v116⟩,
  ⟨16409291630, 16409291632, v123, v123⟩,
  ⟨16409734884, 16409734886, v132, v132⟩,
  ⟨16410646839, 16410646841, v151, v151⟩,
  ⟨16411739040, 16411739042, v173, v173⟩]
def setOfPairs1 : List Pair := [
  ⟨16412297240, 16412297242, v184, v184⟩,
  ⟨16412877964, 16412877966, v196, v196⟩,
  ⟨16413841393, 16413841395, v216, v216⟩,
  ⟨16415161915, 16415161917, v242, v242⟩,
  ⟨16416278279, 16416278281, v265, v265⟩,
  ⟨16416677968, 16416677970, v273, v273⟩,
  ⟨16417860013, 16417860015, v297, v297⟩,
  ⟨16418141977, 16418141979, v303, v303⟩,
  ⟨16418999743, 16418999745, v321, v321⟩,
  ⟨16420405530, 16420405532, v349, v349⟩]
def setOfPairs2 : List Pair := [
  ⟨16420730688, 16420730690, v356, v356⟩,
  ⟨16421932192, 16421932194, v380, v380⟩,
  ⟨16422365485, 16422365487, v389, v389⟩,
  ⟨16422987742, 16422987744, v402, v402⟩,
  ⟨16424005122, 16424005124, v422, v422⟩,
  ⟨16425257938, 16425257940, v448, v448⟩,
  ⟨16426166940, 16426166942, v466, v466⟩,
  ⟨16426878287, 16426878289, v481, v481⟩,
  ⟨16427955165, 16427955167, v503, v503⟩,
  ⟨16428674578, 16428674580, v517, v517⟩]
def setOfPairs3 : List Pair := [
  ⟨16429426217, 16429426219, v533, v533⟩,
  ⟨16429917452, 16429917454, v543, v543⟩,
  ⟨16430453869, 16430453871, v554, v554⟩,
  ⟨16431796928, 16431796930, v581, v581⟩,
  ⟨16432830066, 16432830068, v602, v602⟩,
  ⟨16433267656, 16433267658, v611, v611⟩,
  ⟨16434549587, 16434549589, v637, v637⟩,
  ⟨16435190573, 16435190575, v650, v650⟩,
  ⟨16436262287, 16436262289, v672, v672⟩,
  ⟨16436919401, 16436919403, v685, v685⟩]
def setOfPairs4 : List Pair := [
  ⟨16437773770, 16437773772, v703, v703⟩,
  ⟨16438712177, 16438712179, v722, v722⟩,
  ⟨16439492039, 16439492041, v737, v737⟩,
  ⟨16440360012, 16440360014, v755, v755⟩,
  ⟨16440756874, 16440756876, v763, v763⟩,
  ⟨16441921466, 16441921468, v787, v787⟩,
  ⟨16442414848, 16442414850, v797, v797⟩,
  ⟨16443210366, 16443210368, v813, v813⟩,
  ⟨16445115946, 16445115948, v852, v852⟩,
  ⟨16445864605, 16445864607, v867, v867⟩]
def setOfPairs5 : List Pair := [
  ⟨16446005607, 16446005609, v870, v870⟩,
  ⟨16447137014, 16447137016, v893, v893⟩,
  ⟨16447563784, 16447563786, v902, v902⟩,
  ⟨16448867059, 16448867061, v928, v928⟩,
  ⟨16449226047, 16449226049, v936, v936⟩,
  ⟨16450505856, 16450505858, v962, v962⟩,
  ⟨16450938905, 16450938907, v970, v970⟩,
  ⟨16451834663, 16451834665, v989, v989⟩,
  ⟨16453093315, 16453093317, v1014, v1014⟩,
  ⟨16453791612, 16453791614, v1028, v1028⟩]
def setOfPairs6 : List Pair := [
  ⟨16454334923, 16454334925, v1039, v1039⟩,
  ⟨16455755688, 16455755690, v1068, v1068⟩,
  ⟨16456344001, 16456344003, v1080, v1080⟩,
  ⟨16457390310, 16457390312, v1102, v1102⟩,
  ⟨16458082338, 16458082340, v1116, v1116⟩,
  ⟨16458724217, 16458724219, v1129, v1129⟩,
  ⟨16459389923, 16459389925, v1142, v1142⟩,
  ⟨16460163638, 16460163640, v1158, v1158⟩,
  ⟨16460937067, 16460937069, v1174, v1174⟩,
  ⟨16462255835, 16462255837, v1201, v1201⟩]
def setOfPairs7 : List Pair := [
  ⟨16463158175, 16463158177, v1219, v1219⟩,
  ⟨16464004886, 16464004888, v1236, v1236⟩,
  ⟨16464907950, 16464907952, v1255, v1255⟩,
  ⟨16465781052, 16465781054, v1272, v1272⟩,
  ⟨16466288295, 16466288297, v1283, v1283⟩,
  ⟨16467076813, 16467076815, v1299, v1299⟩,
  ⟨16467806914, 16467806916, v1314, v1314⟩,
  ⟨16469146388, 16469146390, v1341, v1341⟩,
  ⟨16469946418, 16469946420, v1357, v1357⟩,
  ⟨16470247457, 16470247459, v1363, v1363⟩]
def setOfPairs8 : List Pair := [
  ⟨16471063100, 16471063102, v1380, v1380⟩,
  ⟨16472009555, 16472009557, v1399, v1399⟩,
  ⟨16473447915, 16473447917, v1428, v1428⟩,
  ⟨16474086259, 16474086261, v1441, v1441⟩,
  ⟨16475053537, 16475053539, v1461, v1461⟩,
  ⟨16475851986, 16475851988, v1477, v1477⟩,
  ⟨16476567003, 16476567005, v1492, v1492⟩,
  ⟨16477102044, 16477102046, v1503, v1503⟩,
  ⟨16478137909, 16478137911, v1524, v1524⟩,
  ⟨16478868144, 16478868146, v1539, v1539⟩]
def setOfPairs9 : List Pair := [
  ⟨16479315706, 16479315708, v1548, v1548⟩,
  ⟨16480750807, 16480750809, v1577, v1577⟩,
  ⟨16481506303, 16481506305, v1592, v1592⟩,
  ⟨16482732726, 16482732728, v1617, v1617⟩,
  ⟨16483575833, 16483575835, v1634, v1634⟩,
  ⟨16483743577, 16483743579, v1638, v1638⟩,
  ⟨16484727865, 16484727867, v1658, v1658⟩,
  ⟨16486074678, 16486074680, v1685, v1685⟩,
  ⟨16486799155, 16486799157, v1700, v1700⟩,
  ⟨16487411366, 16487411368, v1712, v1712⟩]
def setOfPairs10 : List Pair := [
  ⟨16487857918, 16487857920, v1721, v1721⟩,
  ⟨16489243245, 16489243247, v1750, v1750⟩,
  ⟨16489594567, 16489594569, v1757, v1757⟩,
  ⟨16490486401, 16490486403, v1775, v1775⟩,
  ⟨16491586290, 16491586292, v1797, v1797⟩,
  ⟨16492858749, 16492858751, v1823, v1823⟩,
  ⟨16493638130, 16493638132, v1839, v1839⟩,
  ⟨16494498037, 16494498039, v1857, v1857⟩,
  ⟨16494970486, 16494970488, v1866, v1866⟩,
  ⟨16495581334, 16495581336, v1879, v1879⟩]
def setOfPairs11 : List Pair := [
  ⟨16496642376, 16496642378, v1900, v1900⟩,
  ⟨16497227834, 16497227836, v1912, v1912⟩,
  ⟨16498366562, 16498366564, v1935, v1935⟩,
  ⟨16499182802, 16499182804, v1952, v1952⟩,
  ⟨16500088179, 16500088181, v1970, v1970⟩]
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

def raw : List (Nat × Nat) := [(16404355763,16404355765),
  (16404602878,16404602880),
  (16405445699,16405445701),
  (16406649005,16406649007),
  (16407396337,16407396339),
  (16408931251,16408931253),
  (16409291630,16409291632),
  (16409734884,16409734886),
  (16410646839,16410646841),
  (16411739040,16411739042),
  (16412297240,16412297242),
  (16412877964,16412877966),
  (16413841393,16413841395),
  (16415161915,16415161917),
  (16416278279,16416278281),
  (16416677968,16416677970),
  (16417860013,16417860015),
  (16418141977,16418141979),
  (16418999743,16418999745),
  (16420405530,16420405532),
  (16420730688,16420730690),
  (16421932192,16421932194),
  (16422365485,16422365487),
  (16422987742,16422987744),
  (16424005122,16424005124),
  (16425257938,16425257940),
  (16426166940,16426166942),
  (16426878287,16426878289),
  (16427955165,16427955167),
  (16428674578,16428674580),
  (16429426217,16429426219),
  (16429917452,16429917454),
  (16430453869,16430453871),
  (16431796928,16431796930),
  (16432830066,16432830068),
  (16433267656,16433267658),
  (16434549587,16434549589),
  (16435190573,16435190575),
  (16436262287,16436262289),
  (16436919401,16436919403),
  (16437773770,16437773772),
  (16438712177,16438712179),
  (16439492039,16439492041),
  (16440360012,16440360014),
  (16440756874,16440756876),
  (16441921466,16441921468),
  (16442414848,16442414850),
  (16443210366,16443210368),
  (16445115946,16445115948),
  (16445864605,16445864607),
  (16446005607,16446005609),
  (16447137014,16447137016),
  (16447563784,16447563786),
  (16448867059,16448867061),
  (16449226047,16449226049),
  (16450505856,16450505858),
  (16450938905,16450938907),
  (16451834663,16451834665),
  (16453093315,16453093317),
  (16453791612,16453791614),
  (16454334923,16454334925),
  (16455755688,16455755690),
  (16456344001,16456344003),
  (16457390310,16457390312),
  (16458082338,16458082340),
  (16458724217,16458724219),
  (16459389923,16459389925),
  (16460163638,16460163640),
  (16460937067,16460937069),
  (16462255835,16462255837),
  (16463158175,16463158177),
  (16464004886,16464004888),
  (16464907950,16464907952),
  (16465781052,16465781054),
  (16466288295,16466288297),
  (16467076813,16467076815),
  (16467806914,16467806916),
  (16469146388,16469146390),
  (16469946418,16469946420),
  (16470247457,16470247459),
  (16471063100,16471063102),
  (16472009555,16472009557),
  (16473447915,16473447917),
  (16474086259,16474086261),
  (16475053537,16475053539),
  (16475851986,16475851988),
  (16476567003,16476567005),
  (16477102044,16477102046),
  (16478137909,16478137911),
  (16478868144,16478868146),
  (16479315706,16479315708),
  (16480750807,16480750809),
  (16481506303,16481506305),
  (16482732726,16482732728),
  (16483575833,16483575835),
  (16483743577,16483743579),
  (16484727865,16484727867),
  (16486074678,16486074680),
  (16486799155,16486799157),
  (16487411366,16487411368),
  (16487857918,16487857920),
  (16489243245,16489243247),
  (16489594567,16489594569),
  (16490486401,16490486403),
  (16491586290,16491586292),
  (16492858749,16492858751),
  (16493638130,16493638132),
  (16494498037,16494498039),
  (16494970486,16494970488),
  (16495581334,16495581336),
  (16496642376,16496642378),
  (16497227834,16497227836),
  (16498366562,16498366564),
  (16499182802,16499182804),
  (16500088179,16500088181)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G15644.ClosedWindow
