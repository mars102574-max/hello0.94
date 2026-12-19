import Psi094.EM.G13252.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G13252.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G13252.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G13252 Generated.Psi094.EM.G13252.Core Generated.Psi094.EM.G13252.Phase3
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
open Generated.Psi094.EM.G13252.Stencil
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
  ⟨13896257753, 13896257755, v25, v25⟩,
  ⟨13897114217, 13897114219, v42, v42⟩,
  ⟨13898135419, 13898135421, v63, v63⟩,
  ⟨13898870322, 13898870324, v78, v78⟩,
  ⟨13899631805, 13899631807, v93, v93⟩,
  ⟨13900431066, 13900431068, v109, v109⟩,
  ⟨13900955631, 13900955633, v120, v120⟩,
  ⟨13902630420, 13902630422, v154, v154⟩,
  ⟨13902880518, 13902880520, v159, v159⟩,
  ⟨13903837755, 13903837757, v179, v179⟩]
def setOfPairs1 : List Pair := [
  ⟨13904395941, 13904395943, v190, v190⟩,
  ⟨13905110494, 13905110496, v205, v205⟩,
  ⟨13906844654, 13906844656, v240, v240⟩,
  ⟨13907530949, 13907530951, v254, v254⟩,
  ⟨13908366697, 13908366699, v271, v271⟩,
  ⟨13909339298, 13909339300, v291, v291⟩,
  ⟨13909937877, 13909937879, v303, v303⟩,
  ⟨13910686021, 13910686023, v318, v318⟩,
  ⟨13911521460, 13911521462, v335, v335⟩,
  ⟨13912231068, 13912231070, v350, v350⟩]
def setOfPairs2 : List Pair := [
  ⟨13913074494, 13913074496, v367, v367⟩,
  ⟨13914179924, 13914179926, v389, v389⟩,
  ⟨13915121519, 13915121521, v408, v408⟩,
  ⟨13916252579, 13916252581, v431, v431⟩,
  ⟨13916795644, 13916795646, v442, v442⟩,
  ⟨13917654830, 13917654832, v460, v460⟩,
  ⟨13918389788, 13918389790, v475, v475⟩,
  ⟨13919767367, 13919767369, v503, v503⟩,
  ⟨13920556638, 13920556640, v519, v519⟩,
  ⟨13920859812, 13920859814, v525, v525⟩]
def setOfPairs3 : List Pair := [
  ⟨13921589883, 13921589885, v540, v540⟩,
  ⟨13922874117, 13922874119, v566, v566⟩,
  ⟨13923556346, 13923556348, v580, v580⟩,
  ⟨13923945981, 13923945983, v588, v588⟩,
  ⟨13925735350, 13925735352, v624, v624⟩,
  ⟨13926468113, 13926468115, v639, v639⟩,
  ⟨13927725509, 13927725511, v665, v665⟩,
  ⟨13928081365, 13928081367, v672, v672⟩,
  ⟨13928511850, 13928511852, v681, v681⟩,
  ⟨13929710210, 13929710212, v705, v705⟩]
def setOfPairs4 : List Pair := [
  ⟨13930250038, 13930250040, v716, v716⟩,
  ⟨13931588170, 13931588172, v743, v743⟩,
  ⟨13932068595, 13932068597, v753, v753⟩,
  ⟨13933204713, 13933204715, v776, v776⟩,
  ⟨13933745149, 13933745151, v787, v787⟩,
  ⟨13934841033, 13934841035, v810, v810⟩,
  ⟨13935910025, 13935910027, v831, v831⟩,
  ⟨13936848099, 13936848101, v850, v850⟩,
  ⟨13937410539, 13937410541, v862, v862⟩,
  ⟨13938469758, 13938469760, v883, v883⟩]
def setOfPairs5 : List Pair := [
  ⟨13939308447, 13939308449, v900, v900⟩,
  ⟨13940186970, 13940186972, v918, v918⟩,
  ⟨13940648123, 13940648125, v928, v928⟩,
  ⟨13941404385, 13941404387, v943, v943⟩,
  ⟨13942026276, 13942026278, v956, v956⟩,
  ⟨13943678239, 13943678241, v989, v989⟩,
  ⟨13944681193, 13944681195, v1010, v1010⟩,
  ⟨13945347591, 13945347593, v1023, v1023⟩,
  ⟨13946075645, 13946075647, v1038, v1038⟩,
  ⟨13947080085, 13947080087, v1059, v1059⟩]
def setOfPairs6 : List Pair := [
  ⟨13947768395, 13947768397, v1073, v1073⟩,
  ⟨13948522863, 13948522865, v1088, v1088⟩,
  ⟨13949375558, 13949375560, v1105, v1105⟩,
  ⟨13950456653, 13950456655, v1127, v1127⟩,
  ⟨13951281784, 13951281786, v1144, v1144⟩,
  ⟨13951635441, 13951635443, v1151, v1151⟩,
  ⟨13952916474, 13952916476, v1177, v1177⟩,
  ⟨13953664683, 13953664685, v1193, v1193⟩,
  ⟨13954612667, 13954612669, v1212, v1212⟩,
  ⟨13956011334, 13956011336, v1240, v1240⟩]
def setOfPairs7 : List Pair := [
  ⟨13956756104, 13956756106, v1255, v1255⟩,
  ⟨13957241426, 13957241428, v1265, v1265⟩,
  ⟨13958051163, 13958051165, v1282, v1282⟩,
  ⟨13958801728, 13958801730, v1297, v1297⟩,
  ⟨13959467788, 13959467790, v1311, v1311⟩,
  ⟨13960653872, 13960653874, v1335, v1335⟩,
  ⟨13961441733, 13961441735, v1351, v1351⟩,
  ⟨13962053964, 13962053966, v1363, v1363⟩,
  ⟨13963651877, 13963651879, v1396, v1396⟩,
  ⟨13964503004, 13964503006, v1413, v1413⟩]
def setOfPairs8 : List Pair := [
  ⟨13964962512, 13964962514, v1422, v1422⟩,
  ⟨13965630131, 13965630133, v1436, v1436⟩,
  ⟨13966707824, 13966707826, v1458, v1458⟩,
  ⟨13967835413, 13967835415, v1481, v1481⟩,
  ⟨13968375236, 13968375238, v1492, v1492⟩,
  ⟨13969394248, 13969394250, v1513, v1513⟩,
  ⟨13970005282, 13970005284, v1525, v1525⟩,
  ⟨13970458683, 13970458685, v1534, v1534⟩,
  ⟨13971684142, 13971684144, v1559, v1559⟩,
  ⟨13972649042, 13972649044, v1579, v1579⟩]
def setOfPairs9 : List Pair := [
  ⟨13974268769, 13974268771, v1612, v1612⟩,
  ⟨13974476982, 13974476984, v1616, v1616⟩,
  ⟨13975348372, 13975348374, v1634, v1634⟩,
  ⟨13976294207, 13976294209, v1653, v1653⟩,
  ⟨13977187189, 13977187191, v1671, v1671⟩,
  ⟨13977592864, 13977592866, v1679, v1679⟩,
  ⟨13978427762, 13978427764, v1696, v1696⟩,
  ⟨13979355613, 13979355615, v1715, v1715⟩,
  ⟨13980775591, 13980775593, v1744, v1744⟩,
  ⟨13981187199, 13981187201, v1752, v1752⟩]
def setOfPairs10 : List Pair := [
  ⟨13982090568, 13982090570, v1771, v1771⟩,
  ⟨13983022061, 13983022063, v1790, v1790⟩,
  ⟨13984139887, 13984139889, v1813, v1813⟩,
  ⟨13984821651, 13984821653, v1826, v1826⟩,
  ⟨13985896133, 13985896135, v1848, v1848⟩,
  ⟨13986490312, 13986490314, v1860, v1860⟩,
  ⟨13987275764, 13987275766, v1876, v1876⟩,
  ⟨13988332657, 13988332659, v1898, v1898⟩,
  ⟨13988717848, 13988717850, v1906, v1906⟩,
  ⟨13989634683, 13989634685, v1924, v1924⟩]
def setOfPairs11 : List Pair := [
  ⟨13990363813, 13990363815, v1939, v1939⟩,
  ⟨13991882855, 13991882857, v1970, v1970⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111]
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

def raw : List (Nat × Nat) := [(13896257753,13896257755),
  (13897114217,13897114219),
  (13898135419,13898135421),
  (13898870322,13898870324),
  (13899631805,13899631807),
  (13900431066,13900431068),
  (13900955631,13900955633),
  (13902630420,13902630422),
  (13902880518,13902880520),
  (13903837755,13903837757),
  (13904395941,13904395943),
  (13905110494,13905110496),
  (13906844654,13906844656),
  (13907530949,13907530951),
  (13908366697,13908366699),
  (13909339298,13909339300),
  (13909937877,13909937879),
  (13910686021,13910686023),
  (13911521460,13911521462),
  (13912231068,13912231070),
  (13913074494,13913074496),
  (13914179924,13914179926),
  (13915121519,13915121521),
  (13916252579,13916252581),
  (13916795644,13916795646),
  (13917654830,13917654832),
  (13918389788,13918389790),
  (13919767367,13919767369),
  (13920556638,13920556640),
  (13920859812,13920859814),
  (13921589883,13921589885),
  (13922874117,13922874119),
  (13923556346,13923556348),
  (13923945981,13923945983),
  (13925735350,13925735352),
  (13926468113,13926468115),
  (13927725509,13927725511),
  (13928081365,13928081367),
  (13928511850,13928511852),
  (13929710210,13929710212),
  (13930250038,13930250040),
  (13931588170,13931588172),
  (13932068595,13932068597),
  (13933204713,13933204715),
  (13933745149,13933745151),
  (13934841033,13934841035),
  (13935910025,13935910027),
  (13936848099,13936848101),
  (13937410539,13937410541),
  (13938469758,13938469760),
  (13939308447,13939308449),
  (13940186970,13940186972),
  (13940648123,13940648125),
  (13941404385,13941404387),
  (13942026276,13942026278),
  (13943678239,13943678241),
  (13944681193,13944681195),
  (13945347591,13945347593),
  (13946075645,13946075647),
  (13947080085,13947080087),
  (13947768395,13947768397),
  (13948522863,13948522865),
  (13949375558,13949375560),
  (13950456653,13950456655),
  (13951281784,13951281786),
  (13951635441,13951635443),
  (13952916474,13952916476),
  (13953664683,13953664685),
  (13954612667,13954612669),
  (13956011334,13956011336),
  (13956756104,13956756106),
  (13957241426,13957241428),
  (13958051163,13958051165),
  (13958801728,13958801730),
  (13959467788,13959467790),
  (13960653872,13960653874),
  (13961441733,13961441735),
  (13962053964,13962053966),
  (13963651877,13963651879),
  (13964503004,13964503006),
  (13964962512,13964962514),
  (13965630131,13965630133),
  (13966707824,13966707826),
  (13967835413,13967835415),
  (13968375236,13968375238),
  (13969394248,13969394250),
  (13970005282,13970005284),
  (13970458683,13970458685),
  (13971684142,13971684144),
  (13972649042,13972649044),
  (13974268769,13974268771),
  (13974476982,13974476984),
  (13975348372,13975348374),
  (13976294207,13976294209),
  (13977187189,13977187191),
  (13977592864,13977592866),
  (13978427762,13978427764),
  (13979355613,13979355615),
  (13980775591,13980775593),
  (13981187199,13981187201),
  (13982090568,13982090570),
  (13983022061,13983022063),
  (13984139887,13984139889),
  (13984821651,13984821653),
  (13985896133,13985896135),
  (13986490312,13986490314),
  (13987275764,13987275766),
  (13988332657,13988332659),
  (13988717848,13988717850),
  (13989634683,13989634685),
  (13990363813,13990363815),
  (13991882855,13991882857)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G13252.ClosedWindow
