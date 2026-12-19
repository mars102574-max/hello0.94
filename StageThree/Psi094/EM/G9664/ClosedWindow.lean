import Psi094.EM.G9664.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G9664.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G9664.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G9664 Generated.Psi094.EM.G9664.Core Generated.Psi094.EM.G9664.Phase3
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


def anc := _root_.Psi094.Tail.anchor 15 6
open Generated.Psi094.EM.G9664.Stencil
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

def setOfPairs0 : List Pair := [
  ⟨10134528410, 10134528412, v36, v36⟩,
  ⟨10134996292, 10134996294, v46, v46⟩,
  ⟨10136382039, 10136382041, v74, v74⟩,
  ⟨10137175826, 10137175828, v90, v90⟩,
  ⟨10137774775, 10137774777, v102, v102⟩,
  ⟨10138366905, 10138366907, v114, v114⟩,
  ⟨10139463178, 10139463180, v136, v136⟩,
  ⟨10139899908, 10139899910, v145, v145⟩,
  ⟨10141774131, 10141774133, v183, v183⟩,
  ⟨10142345424, 10142345426, v195, v195⟩]
def setOfPairs1 : List Pair := [
  ⟨10143291083, 10143291085, v214, v214⟩,
  ⟨10144498108, 10144498110, v239, v239⟩,
  ⟨10145100963, 10145100965, v251, v251⟩,
  ⟨10145742739, 10145742741, v264, v264⟩,
  ⟨10146527806, 10146527808, v280, v280⟩,
  ⟨10147869481, 10147869483, v307, v307⟩,
  ⟨10148581415, 10148581417, v322, v322⟩,
  ⟨10149491790, 10149491792, v340, v340⟩,
  ⟨10150012432, 10150012434, v351, v351⟩,
  ⟨10151015568, 10151015570, v371, v371⟩]
def setOfPairs2 : List Pair := [
  ⟨10152242767, 10152242769, v396, v396⟩,
  ⟨10153463898, 10153463900, v421, v421⟩,
  ⟨10154270545, 10154270547, v438, v438⟩,
  ⟨10155028209, 10155028211, v453, v453⟩,
  ⟨10155781525, 10155781527, v468, v468⟩,
  ⟨10156465193, 10156465195, v482, v482⟩,
  ⟨10157491645, 10157491647, v503, v503⟩,
  ⟨10158222239, 10158222241, v518, v518⟩,
  ⟨10159078772, 10159078774, v535, v535⟩,
  ⟨10160098403, 10160098405, v556, v556⟩]
def setOfPairs3 : List Pair := [
  ⟨10161758081, 10161758083, v590, v590⟩,
  ⟨10162111878, 10162111880, v597, v597⟩,
  ⟨10162934496, 10162934498, v614, v614⟩,
  ⟨10163611725, 10163611727, v628, v628⟩,
  ⟨10165063535, 10165063537, v657, v657⟩,
  ⟨10165745351, 10165745353, v671, v671⟩,
  ⟨10166560111, 10166560113, v688, v688⟩,
  ⟨10167350024, 10167350026, v704, v704⟩,
  ⟨10168009063, 10168009065, v717, v717⟩,
  ⟨10169052381, 10169052383, v738, v738⟩]
def setOfPairs4 : List Pair := [
  ⟨10169861713, 10169861715, v755, v755⟩,
  ⟨10171092566, 10171092568, v780, v780⟩,
  ⟨10172517460, 10172517462, v809, v809⟩,
  ⟨10173023209, 10173023211, v819, v819⟩,
  ⟨10173644716, 10173644718, v832, v832⟩,
  ⟨10175004159, 10175004161, v859, v859⟩,
  ⟨10175210992, 10175210994, v864, v864⟩,
  ⟨10175885161, 10175885163, v877, v877⟩,
  ⟨10177348858, 10177348860, v907, v907⟩,
  ⟨10178320521, 10178320523, v927, v927⟩]
def setOfPairs5 : List Pair := [
  ⟨10178962020, 10178962022, v940, v940⟩,
  ⟨10179770924, 10179770926, v956, v956⟩,
  ⟨10181151228, 10181151230, v985, v985⟩,
  ⟨10181867658, 10181867660, v999, v999⟩,
  ⟨10182885512, 10182885514, v1020, v1020⟩,
  ⟨10183651949, 10183651951, v1035, v1035⟩,
  ⟨10184471563, 10184471565, v1052, v1052⟩,
  ⟨10185661647, 10185661649, v1076, v1076⟩,
  ⟨10186366776, 10186366778, v1091, v1091⟩,
  ⟨10186589843, 10186589845, v1095, v1095⟩]
def setOfPairs6 : List Pair := [
  ⟨10187602055, 10187602057, v1116, v1116⟩,
  ⟨10188871322, 10188871324, v1142, v1142⟩,
  ⟨10190289448, 10190289450, v1170, v1170⟩,
  ⟨10191114283, 10191114285, v1187, v1187⟩,
  ⟨10191723146, 10191723148, v1200, v1200⟩,
  ⟨10192645734, 10192645736, v1218, v1218⟩,
  ⟨10193316843, 10193316845, v1232, v1232⟩,
  ⟨10194252467, 10194252469, v1251, v1251⟩,
  ⟨10195365742, 10195365744, v1274, v1274⟩,
  ⟨10196077576, 10196077578, v1288, v1288⟩]
def setOfPairs7 : List Pair := [
  ⟨10196745057, 10196745059, v1302, v1302⟩,
  ⟨10197977402, 10197977404, v1327, v1327⟩,
  ⟨10198647205, 10198647207, v1341, v1341⟩,
  ⟨10199922091, 10199922093, v1366, v1366⟩,
  ⟨10200421850, 10200421852, v1377, v1377⟩,
  ⟨10202116024, 10202116026, v1411, v1411⟩,
  ⟨10202769874, 10202769876, v1424, v1424⟩,
  ⟨10203249407, 10203249409, v1434, v1434⟩,
  ⟨10204083993, 10204083995, v1451, v1451⟩,
  ⟨10204748860, 10204748862, v1465, v1465⟩]
def setOfPairs8 : List Pair := [
  ⟨10206108827, 10206108829, v1492, v1492⟩,
  ⟨10206430325, 10206430327, v1499, v1499⟩,
  ⟨10207735856, 10207735858, v1525, v1525⟩,
  ⟨10209031138, 10209031140, v1552, v1552⟩,
  ⟨10209701783, 10209701785, v1565, v1565⟩,
  ⟨10210881655, 10210881657, v1589, v1589⟩,
  ⟨10211285187, 10211285189, v1598, v1598⟩,
  ⟨10212103759, 10212103761, v1614, v1614⟩,
  ⟨10213272400, 10213272402, v1638, v1638⟩,
  ⟨10214258599, 10214258601, v1658, v1658⟩]
def setOfPairs9 : List Pair := [
  ⟨10214868749, 10214868751, v1671, v1671⟩,
  ⟨10215881246, 10215881248, v1691, v1691⟩,
  ⟨10216519338, 10216519340, v1704, v1704⟩,
  ⟨10217045373, 10217045375, v1715, v1715⟩,
  ⟨10219043229, 10219043231, v1755, v1755⟩,
  ⟨10219883350, 10219883352, v1773, v1773⟩,
  ⟨10220287534, 10220287536, v1781, v1781⟩,
  ⟨10221521675, 10221521677, v1806, v1806⟩,
  ⟨10222189183, 10222189185, v1819, v1819⟩,
  ⟨10223073103, 10223073105, v1837, v1837⟩]
def setOfPairs10 : List Pair := [
  ⟨10223694372, 10223694374, v1850, v1850⟩,
  ⟨10224426554, 10224426556, v1865, v1865⟩,
  ⟨10225695648, 10225695650, v1891, v1891⟩,
  ⟨10226798113, 10226798115, v1913, v1913⟩,
  ⟨10227513779, 10227513781, v1928, v1928⟩,
  ⟨10228523858, 10228523860, v1948, v1948⟩,
  ⟨10229378042, 10229378044, v1966, v1966⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106]
private theorem covered : covers (bank0 ++ bank1 ++ bank2 ++ bank3 ++ bank4 ++ bank5 ++ bank6 ++ bank7 ++ bank8) keys (runs data) = true := by decide +kernel
private theorem samples : certified (sampleOK cert epsGrid48) (runs data) :=
  covers_sound covered (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append bank0_ok bank1_ok) bank2_ok) bank3_ok) bank4_ok) bank5_ok) bank6_ok) bank7_ok) bank8_ok)
private theorem signsPart0 : setOfPairs0.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart1 : setOfPairs1.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart2 : setOfPairs2.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart3 : setOfPairs3.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart4 : setOfPairs4.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart5 : setOfPairs5.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart6 : setOfPairs6.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart7 : setOfPairs7.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart8 : setOfPairs8.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart9 : setOfPairs9.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart10 : setOfPairs10.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signs : data.all (_root_.Psi094.EM.Quad.pairOK .low cert epsGrid48 logNu128 anc) = true := by
  simp only [data,List.all_append,signsPart0,signsPart1,signsPart2,signsPart3,signsPart4,signsPart5,signsPart6,signsPart7,signsPart8,signsPart9,signsPart10,Bool.true_and]

def raw : List (Nat × Nat) := [(10134528410,10134528412),
  (10134996292,10134996294),
  (10136382039,10136382041),
  (10137175826,10137175828),
  (10137774775,10137774777),
  (10138366905,10138366907),
  (10139463178,10139463180),
  (10139899908,10139899910),
  (10141774131,10141774133),
  (10142345424,10142345426),
  (10143291083,10143291085),
  (10144498108,10144498110),
  (10145100963,10145100965),
  (10145742739,10145742741),
  (10146527806,10146527808),
  (10147869481,10147869483),
  (10148581415,10148581417),
  (10149491790,10149491792),
  (10150012432,10150012434),
  (10151015568,10151015570),
  (10152242767,10152242769),
  (10153463898,10153463900),
  (10154270545,10154270547),
  (10155028209,10155028211),
  (10155781525,10155781527),
  (10156465193,10156465195),
  (10157491645,10157491647),
  (10158222239,10158222241),
  (10159078772,10159078774),
  (10160098403,10160098405),
  (10161758081,10161758083),
  (10162111878,10162111880),
  (10162934496,10162934498),
  (10163611725,10163611727),
  (10165063535,10165063537),
  (10165745351,10165745353),
  (10166560111,10166560113),
  (10167350024,10167350026),
  (10168009063,10168009065),
  (10169052381,10169052383),
  (10169861713,10169861715),
  (10171092566,10171092568),
  (10172517460,10172517462),
  (10173023209,10173023211),
  (10173644716,10173644718),
  (10175004159,10175004161),
  (10175210992,10175210994),
  (10175885161,10175885163),
  (10177348858,10177348860),
  (10178320521,10178320523),
  (10178962020,10178962022),
  (10179770924,10179770926),
  (10181151228,10181151230),
  (10181867658,10181867660),
  (10182885512,10182885514),
  (10183651949,10183651951),
  (10184471563,10184471565),
  (10185661647,10185661649),
  (10186366776,10186366778),
  (10186589843,10186589845),
  (10187602055,10187602057),
  (10188871322,10188871324),
  (10190289448,10190289450),
  (10191114283,10191114285),
  (10191723146,10191723148),
  (10192645734,10192645736),
  (10193316843,10193316845),
  (10194252467,10194252469),
  (10195365742,10195365744),
  (10196077576,10196077578),
  (10196745057,10196745059),
  (10197977402,10197977404),
  (10198647205,10198647207),
  (10199922091,10199922093),
  (10200421850,10200421852),
  (10202116024,10202116026),
  (10202769874,10202769876),
  (10203249407,10203249409),
  (10204083993,10204083995),
  (10204748860,10204748862),
  (10206108827,10206108829),
  (10206430325,10206430327),
  (10207735856,10207735858),
  (10209031138,10209031140),
  (10209701783,10209701785),
  (10210881655,10210881657),
  (10211285187,10211285189),
  (10212103759,10212103761),
  (10213272400,10213272402),
  (10214258599,10214258601),
  (10214868749,10214868751),
  (10215881246,10215881248),
  (10216519338,10216519340),
  (10217045373,10217045375),
  (10219043229,10219043231),
  (10219883350,10219883352),
  (10220287534,10220287536),
  (10221521675,10221521677),
  (10222189183,10222189185),
  (10223073103,10223073105),
  (10223694372,10223694374),
  (10224426554,10224426556),
  (10225695648,10225695650),
  (10226798113,10226798115),
  (10227513779,10227513781),
  (10228523858,10228523860),
  (10229378042,10229378044)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G9664.ClosedWindow
