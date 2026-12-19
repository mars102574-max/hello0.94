import Psi094.EM.G8560.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G8560.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G8560.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G8560 Generated.Psi094.EM.G8560.Core Generated.Psi094.EM.G8560.Phase3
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


def anc := _root_.Psi094.Tail.anchor 21 2
open Generated.Psi094.EM.G8560.Stencil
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
  ⟨8976257428, 8976257430, v23, v23⟩,
  ⟨8977698563, 8977698565, v52, v52⟩,
  ⟨8978279777, 8978279779, v64, v64⟩,
  ⟨8979567094, 8979567096, v90, v90⟩,
  ⟨8979910903, 8979910905, v97, v97⟩,
  ⟨8980799036, 8980799038, v115, v115⟩,
  ⟨8981702239, 8981702241, v134, v134⟩,
  ⟨8983365137, 8983365139, v168, v168⟩,
  ⟨8983931297, 8983931299, v179, v179⟩,
  ⟨8984982189, 8984982191, v200, v200⟩]
def setOfPairs1 : List Pair := [
  ⟨8985976746, 8985976748, v221, v221⟩,
  ⟨8986792447, 8986792449, v237, v237⟩,
  ⟨8987288498, 8987288500, v247, v247⟩,
  ⟨8988203570, 8988203572, v266, v266⟩,
  ⟨8988840652, 8988840654, v279, v279⟩,
  ⟨8990367871, 8990367873, v310, v310⟩,
  ⟨8991447976, 8991447978, v332, v332⟩,
  ⟨8991723716, 8991723718, v338, v338⟩,
  ⟨8993331147, 8993331149, v370, v370⟩,
  ⟨8994054420, 8994054422, v385, v385⟩]
def setOfPairs2 : List Pair := [
  ⟨8994654777, 8994654779, v397, v397⟩,
  ⟨8995981912, 8995981914, v424, v424⟩,
  ⟨8996696058, 8996696060, v439, v439⟩,
  ⟨8997518183, 8997518185, v455, v455⟩,
  ⟨8998414035, 8998414037, v474, v474⟩,
  ⟨8999190382, 8999190384, v489, v489⟩,
  ⟨8999909380, 8999909382, v504, v504⟩,
  ⟨9000885179, 9000885181, v524, v524⟩,
  ⟨9002708068, 9002708070, v561, v561⟩,
  ⟨9003256862, 9003256864, v572, v572⟩]
def setOfPairs3 : List Pair := [
  ⟨9004329017, 9004329019, v594, v594⟩,
  ⟨9004867951, 9004867953, v605, v605⟩,
  ⟨9005270147, 9005270149, v613, v613⟩,
  ⟨9006892949, 9006892951, v646, v646⟩,
  ⟨9007401206, 9007401208, v657, v657⟩,
  ⟨9008416625, 9008416627, v677, v677⟩,
  ⟨9009159252, 9009159254, v692, v692⟩,
  ⟨9010330626, 9010330628, v716, v716⟩,
  ⟨9011520600, 9011520602, v740, v740⟩,
  ⟨9011988594, 9011988596, v750, v750⟩]
def setOfPairs4 : List Pair := [
  ⟨9013088389, 9013088391, v772, v772⟩,
  ⟨9014384777, 9014384779, v799, v799⟩,
  ⟨9015011047, 9015011049, v811, v811⟩,
  ⟨9015897695, 9015897697, v829, v829⟩,
  ⟨9016712167, 9016712169, v846, v846⟩,
  ⟨9017157778, 9017157780, v855, v855⟩,
  ⟨9018273188, 9018273190, v878, v878⟩,
  ⟨9019154667, 9019154669, v896, v896⟩,
  ⟨9020690588, 9020690590, v927, v927⟩,
  ⟨9021598893, 9021598895, v945, v945⟩]
def setOfPairs5 : List Pair := [
  ⟨9022162731, 9022162733, v957, v957⟩,
  ⟨9023386589, 9023386591, v982, v982⟩,
  ⟨9024113225, 9024113227, v997, v997⟩,
  ⟨9024670894, 9024670896, v1008, v1008⟩,
  ⟨9025586026, 9025586028, v1027, v1027⟩,
  ⟨9027058719, 9027058721, v1056, v1056⟩,
  ⟨9027690510, 9027690512, v1069, v1069⟩,
  ⟨9028207846, 9028207848, v1080, v1080⟩,
  ⟨9029183653, 9029183655, v1100, v1100⟩,
  ⟨9030344104, 9030344106, v1123, v1123⟩]
def setOfPairs6 : List Pair := [
  ⟨9031751137, 9031751139, v1152, v1152⟩,
  ⟨9032594652, 9032594654, v1169, v1169⟩,
  ⟨9033031663, 9033031665, v1178, v1178⟩,
  ⟨9034299070, 9034299072, v1204, v1204⟩,
  ⟨9034881192, 9034881194, v1216, v1216⟩,
  ⟨9035758093, 9035758095, v1233, v1233⟩,
  ⟨9036294927, 9036294929, v1244, v1244⟩,
  ⟨9037681377, 9037681379, v1273, v1273⟩,
  ⟨9038316253, 9038316255, v1286, v1286⟩,
  ⟨9039935523, 9039935525, v1318, v1318⟩]
def setOfPairs7 : List Pair := [
  ⟨9040772621, 9040772623, v1335, v1335⟩,
  ⟨9041231546, 9041231548, v1345, v1345⟩,
  ⟨9042169276, 9042169278, v1364, v1364⟩,
  ⟨9043150211, 9043150213, v1384, v1384⟩,
  ⟨9044472437, 9044472439, v1411, v1411⟩,
  ⟨9045033963, 9045033965, v1422, v1422⟩,
  ⟨9045614312, 9045614314, v1434, v1434⟩,
  ⟨9046557395, 9046557397, v1453, v1453⟩,
  ⟨9047566448, 9047566450, v1474, v1474⟩,
  ⟨9048452595, 9048452597, v1492, v1492⟩]
def setOfPairs8 : List Pair := [
  ⟨9049557748, 9049557750, v1514, v1514⟩,
  ⟨9050961440, 9050961442, v1543, v1543⟩,
  ⟨9051726196, 9051726198, v1558, v1558⟩,
  ⟨9052432014, 9052432016, v1573, v1573⟩,
  ⟨9052976728, 9052976730, v1584, v1584⟩,
  ⟨9054026733, 9054026735, v1605, v1605⟩,
  ⟨9054670732, 9054670734, v1618, v1618⟩,
  ⟨9055963568, 9055963570, v1645, v1645⟩,
  ⟨9056747586, 9056747588, v1661, v1661⟩,
  ⟨9057757618, 9057757620, v1681, v1681⟩]
def setOfPairs9 : List Pair := [
  ⟨9058573642, 9058573644, v1698, v1698⟩,
  ⟨9059756135, 9059756137, v1722, v1722⟩,
  ⟨9060672715, 9060672717, v1740, v1740⟩,
  ⟨9061434088, 9061434090, v1756, v1756⟩,
  ⟨9062468469, 9062468471, v1777, v1777⟩,
  ⟨9063318932, 9063318934, v1794, v1794⟩,
  ⟨9064065525, 9064065527, v1809, v1809⟩,
  ⟨9065269706, 9065269708, v1834, v1834⟩,
  ⟨9065599639, 9065599641, v1841, v1841⟩,
  ⟨9066010820, 9066010822, v1849, v1849⟩]
def setOfPairs10 : List Pair := [
  ⟨9068274848, 9068274850, v1895, v1895⟩,
  ⟨9068897494, 9068897496, v1908, v1908⟩,
  ⟨9069952636, 9069952638, v1929, v1929⟩,
  ⟨9070433492, 9070433494, v1939, v1939⟩,
  ⟨9071624797, 9071624799, v1963, v1963⟩,
  ⟨9072141646, 9072141648, v1974, v1974⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105]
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

def raw : List (Nat × Nat) := [(8976257428,8976257430),
  (8977698563,8977698565),
  (8978279777,8978279779),
  (8979567094,8979567096),
  (8979910903,8979910905),
  (8980799036,8980799038),
  (8981702239,8981702241),
  (8983365137,8983365139),
  (8983931297,8983931299),
  (8984982189,8984982191),
  (8985976746,8985976748),
  (8986792447,8986792449),
  (8987288498,8987288500),
  (8988203570,8988203572),
  (8988840652,8988840654),
  (8990367871,8990367873),
  (8991447976,8991447978),
  (8991723716,8991723718),
  (8993331147,8993331149),
  (8994054420,8994054422),
  (8994654777,8994654779),
  (8995981912,8995981914),
  (8996696058,8996696060),
  (8997518183,8997518185),
  (8998414035,8998414037),
  (8999190382,8999190384),
  (8999909380,8999909382),
  (9000885179,9000885181),
  (9002708068,9002708070),
  (9003256862,9003256864),
  (9004329017,9004329019),
  (9004867951,9004867953),
  (9005270147,9005270149),
  (9006892949,9006892951),
  (9007401206,9007401208),
  (9008416625,9008416627),
  (9009159252,9009159254),
  (9010330626,9010330628),
  (9011520600,9011520602),
  (9011988594,9011988596),
  (9013088389,9013088391),
  (9014384777,9014384779),
  (9015011047,9015011049),
  (9015897695,9015897697),
  (9016712167,9016712169),
  (9017157778,9017157780),
  (9018273188,9018273190),
  (9019154667,9019154669),
  (9020690588,9020690590),
  (9021598893,9021598895),
  (9022162731,9022162733),
  (9023386589,9023386591),
  (9024113225,9024113227),
  (9024670894,9024670896),
  (9025586026,9025586028),
  (9027058719,9027058721),
  (9027690510,9027690512),
  (9028207846,9028207848),
  (9029183653,9029183655),
  (9030344104,9030344106),
  (9031751137,9031751139),
  (9032594652,9032594654),
  (9033031663,9033031665),
  (9034299070,9034299072),
  (9034881192,9034881194),
  (9035758093,9035758095),
  (9036294927,9036294929),
  (9037681377,9037681379),
  (9038316253,9038316255),
  (9039935523,9039935525),
  (9040772621,9040772623),
  (9041231546,9041231548),
  (9042169276,9042169278),
  (9043150211,9043150213),
  (9044472437,9044472439),
  (9045033963,9045033965),
  (9045614312,9045614314),
  (9046557395,9046557397),
  (9047566448,9047566450),
  (9048452595,9048452597),
  (9049557748,9049557750),
  (9050961440,9050961442),
  (9051726196,9051726198),
  (9052432014,9052432016),
  (9052976728,9052976730),
  (9054026733,9054026735),
  (9054670732,9054670734),
  (9055963568,9055963570),
  (9056747586,9056747588),
  (9057757618,9057757620),
  (9058573642,9058573644),
  (9059756135,9059756137),
  (9060672715,9060672717),
  (9061434088,9061434090),
  (9062468469,9062468471),
  (9063318932,9063318934),
  (9064065525,9064065527),
  (9065269706,9065269708),
  (9065599639,9065599641),
  (9066010820,9066010822),
  (9068274848,9068274850),
  (9068897494,9068897496),
  (9069952636,9069952638),
  (9070433492,9070433494),
  (9071624797,9071624799),
  (9072141646,9072141648)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G8560.ClosedWindow
