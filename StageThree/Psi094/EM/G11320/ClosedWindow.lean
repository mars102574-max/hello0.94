import Psi094.EM.G11320.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G11320.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G11320.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G11320 Generated.Psi094.EM.G11320.Core Generated.Psi094.EM.G11320.Phase3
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


def anc := _root_.Psi094.Tail.anchor 17 5
open Generated.Psi094.EM.G11320.Stencil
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
  ⟨11870050611, 11870050613, v17, v17⟩,
  ⟨11870920117, 11870920119, v35, v35⟩,
  ⟨11871948824, 11871948826, v56, v56⟩,
  ⟨11873281272, 11873281274, v83, v83⟩,
  ⟨11873476945, 11873476947, v87, v87⟩,
  ⟨11875024242, 11875024244, v118, v118⟩,
  ⟨11875638140, 11875638142, v131, v131⟩,
  ⟨11876647606, 11876647608, v152, v152⟩,
  ⟨11877015971, 11877015973, v159, v159⟩,
  ⟨11878065140, 11878065142, v180, v180⟩]
def setOfPairs1 : List Pair := [
  ⟨11878768222, 11878768224, v195, v195⟩,
  ⟨11879284393, 11879284395, v205, v205⟩,
  ⟨11881054676, 11881054678, v241, v241⟩,
  ⟨11881968755, 11881968757, v260, v260⟩,
  ⟨11882553534, 11882553536, v272, v272⟩,
  ⟨11883505475, 11883505477, v291, v291⟩,
  ⟨11884466444, 11884466446, v311, v311⟩,
  ⟨11885130595, 11885130597, v324, v324⟩,
  ⟨11886046314, 11886046316, v343, v343⟩,
  ⟨11886801836, 11886801838, v358, v358⟩]
def setOfPairs2 : List Pair := [
  ⟨11887821751, 11887821753, v379, v379⟩,
  ⟨11888824833, 11888824835, v399, v399⟩,
  ⟨11889326165, 11889326167, v409, v409⟩,
  ⟨11889966404, 11889966406, v422, v422⟩,
  ⟨11891269628, 11891269630, v449, v449⟩,
  ⟨11892662588, 11892662590, v477, v477⟩,
  ⟨11893453220, 11893453222, v493, v493⟩,
  ⟨11894001690, 11894001692, v505, v505⟩,
  ⟨11894918963, 11894918965, v523, v523⟩,
  ⟨11895776640, 11895776642, v541, v541⟩]
def setOfPairs3 : List Pair := [
  ⟨11896220838, 11896220840, v550, v550⟩,
  ⟨11897250328, 11897250330, v571, v571⟩,
  ⟨11898470486, 11898470488, v596, v596⟩,
  ⟨11898824541, 11898824543, v603, v603⟩,
  ⟨11900179406, 11900179408, v630, v630⟩,
  ⟨11901278627, 11901278629, v653, v653⟩,
  ⟨11902210408, 11902210410, v672, v672⟩,
  ⟨11902510165, 11902510167, v678, v678⟩,
  ⟨11903492319, 11903492321, v698, v698⟩,
  ⟨11904782503, 11904782505, v724, v724⟩]
def setOfPairs4 : List Pair := [
  ⟨11905564561, 11905564563, v740, v740⟩,
  ⟨11906420671, 11906420673, v757, v757⟩,
  ⟨11906844197, 11906844199, v766, v766⟩,
  ⟨11907440117, 11907440119, v778, v778⟩,
  ⟨11908959403, 11908959405, v809, v809⟩,
  ⟨11909470275, 11909470277, v819, v819⟩,
  ⟨11910936120, 11910936122, v849, v849⟩,
  ⟨11912156225, 11912156227, v874, v874⟩,
  ⟨11912274932, 11912274934, v876, v876⟩,
  ⟨11913520702, 11913520704, v902, v902⟩]
def setOfPairs5 : List Pair := [
  ⟨11914128138, 11914128140, v914, v914⟩,
  ⟨11914794519, 11914794521, v928, v928⟩,
  ⟨11915630336, 11915630338, v945, v945⟩,
  ⟨11916964264, 11916964266, v972, v972⟩,
  ⟨11917477406, 11917477408, v982, v982⟩,
  ⟨11918608392, 11918608394, v1005, v1005⟩,
  ⟨11919290782, 11919290784, v1019, v1019⟩,
  ⟨11920309484, 11920309486, v1040, v1040⟩,
  ⟨11921255400, 11921255402, v1059, v1059⟩,
  ⟨11922572876, 11922572878, v1086, v1086⟩]
def setOfPairs6 : List Pair := [
  ⟨11923053746, 11923053748, v1096, v1096⟩,
  ⟨11923635076, 11923635078, v1107, v1107⟩,
  ⟨11924854302, 11924854304, v1132, v1132⟩,
  ⟨11925549599, 11925549601, v1146, v1146⟩,
  ⟨11926324239, 11926324241, v1162, v1162⟩,
  ⟨11926763176, 11926763178, v1171, v1171⟩,
  ⟨11927919132, 11927919134, v1195, v1195⟩,
  ⟨11929719421, 11929719423, v1231, v1231⟩,
  ⟨11930150022, 11930150024, v1240, v1240⟩,
  ⟨11930961997, 11930961999, v1257, v1257⟩]
def setOfPairs7 : List Pair := [
  ⟨11931821001, 11931821003, v1274, v1274⟩,
  ⟨11932441786, 11932441788, v1287, v1287⟩,
  ⟨11933495840, 11933495842, v1308, v1308⟩,
  ⟨11934357428, 11934357430, v1326, v1326⟩,
  ⟨11935294729, 11935294731, v1345, v1345⟩,
  ⟨11936025694, 11936025696, v1360, v1360⟩,
  ⟨11936757143, 11936757145, v1374, v1374⟩,
  ⟨11937653619, 11937653621, v1393, v1393⟩,
  ⟨11938804100, 11938804102, v1416, v1416⟩,
  ⟨11939885141, 11939885143, v1438, v1438⟩]
def setOfPairs8 : List Pair := [
  ⟨11940431241, 11940431243, v1449, v1449⟩,
  ⟨11941965528, 11941965530, v1480, v1480⟩,
  ⟨11942556685, 11942556687, v1492, v1492⟩,
  ⟨11942930525, 11942930527, v1500, v1500⟩,
  ⟨11943847896, 11943847898, v1519, v1519⟩,
  ⟨11944510456, 11944510458, v1532, v1532⟩,
  ⟨11945594849, 11945594851, v1554, v1554⟩,
  ⟨11946691794, 11946691796, v1577, v1577⟩,
  ⟨11947522656, 11947522658, v1593, v1593⟩,
  ⟨11948431720, 11948431722, v1612, v1612⟩]
def setOfPairs9 : List Pair := [
  ⟨11949766578, 11949766580, v1639, v1639⟩,
  ⟨11950239657, 11950239659, v1649, v1649⟩,
  ⟨11950903191, 11950903193, v1662, v1662⟩,
  ⟨11951844455, 11951844457, v1681, v1681⟩,
  ⟨11953093225, 11953093227, v1707, v1707⟩,
  ⟨11953686835, 11953686837, v1719, v1719⟩,
  ⟨11954373782, 11954373784, v1733, v1733⟩,
  ⟨11955590461, 11955590463, v1758, v1758⟩,
  ⟨11955796085, 11955796087, v1762, v1762⟩,
  ⟨11956746247, 11956746249, v1781, v1781⟩]
def setOfPairs10 : List Pair := [
  ⟨11958556598, 11958556600, v1818, v1818⟩,
  ⟨11959281525, 11959281527, v1833, v1833⟩,
  ⟨11960037028, 11960037030, v1848, v1848⟩,
  ⟨11960943591, 11960943593, v1867, v1867⟩,
  ⟨11961237679, 11961237681, v1873, v1873⟩,
  ⟨11962574638, 11962574640, v1900, v1900⟩,
  ⟨11963353520, 11963353522, v1916, v1916⟩,
  ⟨11963723778, 11963723780, v1923, v1923⟩,
  ⟨11965029787, 11965029789, v1950, v1950⟩,
  ⟨11965924576, 11965924578, v1968, v1968⟩]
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

def raw : List (Nat × Nat) := [(11870050611,11870050613),
  (11870920117,11870920119),
  (11871948824,11871948826),
  (11873281272,11873281274),
  (11873476945,11873476947),
  (11875024242,11875024244),
  (11875638140,11875638142),
  (11876647606,11876647608),
  (11877015971,11877015973),
  (11878065140,11878065142),
  (11878768222,11878768224),
  (11879284393,11879284395),
  (11881054676,11881054678),
  (11881968755,11881968757),
  (11882553534,11882553536),
  (11883505475,11883505477),
  (11884466444,11884466446),
  (11885130595,11885130597),
  (11886046314,11886046316),
  (11886801836,11886801838),
  (11887821751,11887821753),
  (11888824833,11888824835),
  (11889326165,11889326167),
  (11889966404,11889966406),
  (11891269628,11891269630),
  (11892662588,11892662590),
  (11893453220,11893453222),
  (11894001690,11894001692),
  (11894918963,11894918965),
  (11895776640,11895776642),
  (11896220838,11896220840),
  (11897250328,11897250330),
  (11898470486,11898470488),
  (11898824541,11898824543),
  (11900179406,11900179408),
  (11901278627,11901278629),
  (11902210408,11902210410),
  (11902510165,11902510167),
  (11903492319,11903492321),
  (11904782503,11904782505),
  (11905564561,11905564563),
  (11906420671,11906420673),
  (11906844197,11906844199),
  (11907440117,11907440119),
  (11908959403,11908959405),
  (11909470275,11909470277),
  (11910936120,11910936122),
  (11912156225,11912156227),
  (11912274932,11912274934),
  (11913520702,11913520704),
  (11914128138,11914128140),
  (11914794519,11914794521),
  (11915630336,11915630338),
  (11916964264,11916964266),
  (11917477406,11917477408),
  (11918608392,11918608394),
  (11919290782,11919290784),
  (11920309484,11920309486),
  (11921255400,11921255402),
  (11922572876,11922572878),
  (11923053746,11923053748),
  (11923635076,11923635078),
  (11924854302,11924854304),
  (11925549599,11925549601),
  (11926324239,11926324241),
  (11926763176,11926763178),
  (11927919132,11927919134),
  (11929719421,11929719423),
  (11930150022,11930150024),
  (11930961997,11930961999),
  (11931821001,11931821003),
  (11932441786,11932441788),
  (11933495840,11933495842),
  (11934357428,11934357430),
  (11935294729,11935294731),
  (11936025694,11936025696),
  (11936757143,11936757145),
  (11937653619,11937653621),
  (11938804100,11938804102),
  (11939885141,11939885143),
  (11940431241,11940431243),
  (11941965528,11941965530),
  (11942556685,11942556687),
  (11942930525,11942930527),
  (11943847896,11943847898),
  (11944510456,11944510458),
  (11945594849,11945594851),
  (11946691794,11946691796),
  (11947522656,11947522658),
  (11948431720,11948431722),
  (11949766578,11949766580),
  (11950239657,11950239659),
  (11950903191,11950903193),
  (11951844455,11951844457),
  (11953093225,11953093227),
  (11953686835,11953686837),
  (11954373782,11954373784),
  (11955590461,11955590463),
  (11955796085,11955796087),
  (11956746247,11956746249),
  (11958556598,11958556600),
  (11959281525,11959281527),
  (11960037028,11960037030),
  (11960943591,11960943593),
  (11961237679,11961237681),
  (11962574638,11962574640),
  (11963353520,11963353522),
  (11963723778,11963723780),
  (11965029787,11965029789),
  (11965924576,11965924578)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G11320.ClosedWindow
