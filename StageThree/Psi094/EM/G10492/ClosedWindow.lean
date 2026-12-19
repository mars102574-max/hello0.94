import Psi094.EM.G10492.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G10492.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G10492.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G10492 Generated.Psi094.EM.G10492.Core Generated.Psi094.EM.G10492.Phase3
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


def anc := _root_.Psi094.Tail.anchor 20 3
open Generated.Psi094.EM.G10492.Stencil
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
  ⟨11002107662, 11002107664, v23, v23⟩,
  ⟨11002589382, 11002589384, v33, v33⟩,
  ⟨11003151460, 11003151462, v44, v44⟩,
  ⟨11005000715, 11005000717, v82, v82⟩,
  ⟨11005270158, 11005270160, v87, v87⟩,
  ⟨11006112228, 11006112230, v104, v104⟩,
  ⟨11007623265, 11007623267, v135, v135⟩,
  ⟨11008301182, 11008301184, v149, v149⟩,
  ⟨11009211038, 11009211040, v167, v167⟩,
  ⟨11009840708, 11009840710, v180, v180⟩]
def setOfPairs1 : List Pair := [
  ⟨11010895524, 11010895526, v202, v202⟩,
  ⟨11011975914, 11011975916, v224, v224⟩,
  ⟨11012660289, 11012660291, v238, v238⟩,
  ⟨11013411085, 11013411087, v253, v253⟩,
  ⟨11014123768, 11014123770, v267, v267⟩,
  ⟨11014819106, 11014819108, v282, v282⟩,
  ⟨11015971342, 11015971344, v305, v305⟩,
  ⟨11017513829, 11017513831, v336, v336⟩,
  ⟨11018383275, 11018383277, v354, v354⟩,
  ⟨11018985157, 11018985159, v366, v366⟩]
def setOfPairs2 : List Pair := [
  ⟨11019500406, 11019500408, v377, v377⟩,
  ⟨11020774105, 11020774107, v403, v403⟩,
  ⟨11021407412, 11021407414, v416, v416⟩,
  ⟨11022171332, 11022171334, v431, v431⟩,
  ⟨11023107828, 11023107830, v450, v450⟩,
  ⟨11024039510, 11024039512, v469, v469⟩,
  ⟨11025192607, 11025192609, v493, v493⟩,
  ⟨11025864909, 11025864911, v506, v506⟩,
  ⟨11026682791, 11026682793, v523, v523⟩,
  ⟨11027820955, 11027820957, v546, v546⟩]
def setOfPairs3 : List Pair := [
  ⟨11028840530, 11028840532, v567, v567⟩,
  ⟨11029864576, 11029864578, v588, v588⟩,
  ⟨11030469137, 11030469139, v600, v600⟩,
  ⟨11030948436, 11030948438, v610, v610⟩,
  ⟨11032220475, 11032220477, v636, v636⟩,
  ⟨11032756267, 11032756269, v647, v647⟩,
  ⟨11033448693, 11033448695, v661, v661⟩,
  ⟨11034742177, 11034742179, v687, v687⟩,
  ⟨11036002387, 11036002389, v713, v713⟩,
  ⟨11036718941, 11036718943, v727, v727⟩]
def setOfPairs4 : List Pair := [
  ⟨11037930152, 11037930154, v752, v752⟩,
  ⟨11038403712, 11038403714, v761, v761⟩,
  ⟨11039036417, 11039036419, v774, v774⟩,
  ⟨11039832563, 11039832565, v790, v790⟩,
  ⟨11041427495, 11041427497, v823, v823⟩,
  ⟨11041737200, 11041737202, v829, v829⟩,
  ⟨11042980414, 11042980416, v855, v855⟩,
  ⟨11043142524, 11043142526, v858, v858⟩,
  ⟨11044231219, 11044231221, v880, v880⟩,
  ⟨11045767670, 11045767672, v911, v911⟩]
def setOfPairs5 : List Pair := [
  ⟨11046521942, 11046521944, v927, v927⟩,
  ⟨11047262140, 11047262142, v942, v942⟩,
  ⟨11048494127, 11048494129, v967, v967⟩,
  ⟨11049217625, 11049217627, v981, v981⟩,
  ⟨11049816820, 11049816822, v994, v994⟩,
  ⟨11050458767, 11050458769, v1007, v1007⟩,
  ⟨11051547946, 11051547948, v1029, v1029⟩,
  ⟨11052080693, 11052080695, v1040, v1040⟩,
  ⟨11053589337, 11053589339, v1070, v1070⟩,
  ⟨11054380919, 11054380921, v1086, v1086⟩]
def setOfPairs6 : List Pair := [
  ⟨11055623122, 11055623124, v1112, v1112⟩,
  ⟨11055967771, 11055967773, v1119, v1119⟩,
  ⟨11057082649, 11057082651, v1141, v1141⟩,
  ⟨11057815614, 11057815616, v1156, v1156⟩,
  ⟨11059186983, 11059186985, v1184, v1184⟩,
  ⟨11059491892, 11059491894, v1190, v1190⟩,
  ⟨11060404294, 11060404296, v1209, v1209⟩,
  ⟨11061382565, 11061382567, v1229, v1229⟩,
  ⟨11062177881, 11062177883, v1245, v1245⟩,
  ⟨11062953559, 11062953561, v1261, v1261⟩]
def setOfPairs7 : List Pair := [
  ⟨11063671753, 11063671755, v1275, v1275⟩,
  ⟨11065798691, 11065798693, v1319, v1319⟩,
  ⟨11065982171, 11065982173, v1322, v1322⟩,
  ⟨11067004055, 11067004057, v1343, v1343⟩,
  ⟨11067535109, 11067535111, v1354, v1354⟩,
  ⟨11068397687, 11068397689, v1372, v1372⟩,
  ⟨11069298712, 11069298714, v1390, v1390⟩,
  ⟨11070148063, 11070148065, v1407, v1407⟩,
  ⟨11071088904, 11071088906, v1426, v1426⟩,
  ⟨11072058659, 11072058661, v1446, v1446⟩]
def setOfPairs8 : List Pair := [
  ⟨11072724871, 11072724873, v1460, v1460⟩,
  ⟨11074173911, 11074173913, v1489, v1489⟩,
  ⟨11074763018, 11074763020, v1501, v1501⟩,
  ⟨11075559088, 11075559090, v1517, v1517⟩,
  ⟨11076926154, 11076926156, v1545, v1545⟩,
  ⟨11077163881, 11077163883, v1550, v1550⟩,
  ⟨11078749345, 11078749347, v1582, v1582⟩,
  ⟨11079162980, 11079162982, v1591, v1591⟩,
  ⟨11079870339, 11079870341, v1605, v1605⟩,
  ⟨11080303975, 11080303977, v1614, v1614⟩]
def setOfPairs9 : List Pair := [
  ⟨11081583309, 11081583311, v1640, v1640⟩,
  ⟨11082854173, 11082854175, v1666, v1666⟩,
  ⟨11083927088, 11083927090, v1688, v1688⟩,
  ⟨11084648538, 11084648540, v1702, v1702⟩,
  ⟨11085526783, 11085526785, v1720, v1720⟩,
  ⟨11086486741, 11086486743, v1740, v1740⟩,
  ⟨11087109477, 11087109479, v1752, v1752⟩,
  ⟨11087693472, 11087693474, v1764, v1764⟩,
  ⟨11088848360, 11088848362, v1788, v1788⟩,
  ⟨11089982121, 11089982123, v1811, v1811⟩]
def setOfPairs10 : List Pair := [
  ⟨11090791524, 11090791526, v1827, v1827⟩,
  ⟨11091045204, 11091045206, v1832, v1832⟩,
  ⟨11092626480, 11092626482, v1865, v1865⟩,
  ⟨11093159149, 11093159151, v1875, v1875⟩,
  ⟨11094493533, 11094493535, v1903, v1903⟩,
  ⟨11095685258, 11095685260, v1927, v1927⟩,
  ⟨11096044746, 11096044748, v1934, v1934⟩,
  ⟨11096882893, 11096882895, v1951, v1951⟩,
  ⟨11097743883, 11097743885, v1969, v1969⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108]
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

def raw : List (Nat × Nat) := [(11002107662,11002107664),
  (11002589382,11002589384),
  (11003151460,11003151462),
  (11005000715,11005000717),
  (11005270158,11005270160),
  (11006112228,11006112230),
  (11007623265,11007623267),
  (11008301182,11008301184),
  (11009211038,11009211040),
  (11009840708,11009840710),
  (11010895524,11010895526),
  (11011975914,11011975916),
  (11012660289,11012660291),
  (11013411085,11013411087),
  (11014123768,11014123770),
  (11014819106,11014819108),
  (11015971342,11015971344),
  (11017513829,11017513831),
  (11018383275,11018383277),
  (11018985157,11018985159),
  (11019500406,11019500408),
  (11020774105,11020774107),
  (11021407412,11021407414),
  (11022171332,11022171334),
  (11023107828,11023107830),
  (11024039510,11024039512),
  (11025192607,11025192609),
  (11025864909,11025864911),
  (11026682791,11026682793),
  (11027820955,11027820957),
  (11028840530,11028840532),
  (11029864576,11029864578),
  (11030469137,11030469139),
  (11030948436,11030948438),
  (11032220475,11032220477),
  (11032756267,11032756269),
  (11033448693,11033448695),
  (11034742177,11034742179),
  (11036002387,11036002389),
  (11036718941,11036718943),
  (11037930152,11037930154),
  (11038403712,11038403714),
  (11039036417,11039036419),
  (11039832563,11039832565),
  (11041427495,11041427497),
  (11041737200,11041737202),
  (11042980414,11042980416),
  (11043142524,11043142526),
  (11044231219,11044231221),
  (11045767670,11045767672),
  (11046521942,11046521944),
  (11047262140,11047262142),
  (11048494127,11048494129),
  (11049217625,11049217627),
  (11049816820,11049816822),
  (11050458767,11050458769),
  (11051547946,11051547948),
  (11052080693,11052080695),
  (11053589337,11053589339),
  (11054380919,11054380921),
  (11055623122,11055623124),
  (11055967771,11055967773),
  (11057082649,11057082651),
  (11057815614,11057815616),
  (11059186983,11059186985),
  (11059491892,11059491894),
  (11060404294,11060404296),
  (11061382565,11061382567),
  (11062177881,11062177883),
  (11062953559,11062953561),
  (11063671753,11063671755),
  (11065798691,11065798693),
  (11065982171,11065982173),
  (11067004055,11067004057),
  (11067535109,11067535111),
  (11068397687,11068397689),
  (11069298712,11069298714),
  (11070148063,11070148065),
  (11071088904,11071088906),
  (11072058659,11072058661),
  (11072724871,11072724873),
  (11074173911,11074173913),
  (11074763018,11074763020),
  (11075559088,11075559090),
  (11076926154,11076926156),
  (11077163881,11077163883),
  (11078749345,11078749347),
  (11079162980,11079162982),
  (11079870339,11079870341),
  (11080303975,11080303977),
  (11081583309,11081583311),
  (11082854173,11082854175),
  (11083927088,11083927090),
  (11084648538,11084648540),
  (11085526783,11085526785),
  (11086486741,11086486743),
  (11087109477,11087109479),
  (11087693472,11087693474),
  (11088848360,11088848362),
  (11089982121,11089982123),
  (11090791524,11090791526),
  (11091045204,11091045206),
  (11092626480,11092626482),
  (11093159149,11093159151),
  (11094493533,11094493535),
  (11095685258,11095685260),
  (11096044746,11096044748),
  (11096882893,11096882895),
  (11097743883,11097743885)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G10492.ClosedWindow
