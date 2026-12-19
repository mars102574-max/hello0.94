import Psi094.EM.G9112.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G9112.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G9112.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G9112 Generated.Psi094.EM.G9112.Core Generated.Psi094.EM.G9112.Phase3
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


def anc := _root_.Psi094.Tail.anchor 18 4
open Generated.Psi094.EM.G9112.Stencil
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
  ⟨9555024629, 9555024631, v22, v22⟩,
  ⟨9555990069, 9555990071, v42, v42⟩,
  ⟨9556363886, 9556363888, v49, v49⟩,
  ⟨9557188126, 9557188128, v66, v66⟩,
  ⟨9557815255, 9557815257, v79, v79⟩,
  ⟨9559263836, 9559263838, v108, v108⟩,
  ⟨9560011107, 9560011109, v123, v123⟩,
  ⟨9560770181, 9560770183, v139, v139⟩,
  ⟨9561766304, 9561766306, v159, v159⟩,
  ⟨9563135049, 9563135051, v187, v187⟩]
def setOfPairs1 : List Pair := [
  ⟨9563610036, 9563610038, v197, v197⟩,
  ⟨9564675009, 9564675011, v218, v218⟩,
  ⟨9565639765, 9565639767, v238, v238⟩,
  ⟨9566571834, 9566571836, v257, v257⟩,
  ⟨9567296420, 9567296422, v272, v272⟩,
  ⟨9568318575, 9568318577, v292, v292⟩,
  ⟨9568889599, 9568889601, v304, v304⟩,
  ⟨9569551486, 9569551488, v318, v318⟩,
  ⟨9570480440, 9570480442, v336, v336⟩,
  ⟨9572393640, 9572393642, v375, v375⟩]
def setOfPairs2 : List Pair := [
  ⟨9572946280, 9572946282, v387, v387⟩,
  ⟨9573967280, 9573967282, v407, v407⟩,
  ⟨9574304352, 9574304354, v414, v414⟩,
  ⟨9575551334, 9575551336, v440, v440⟩,
  ⟨9576515656, 9576515658, v459, v459⟩,
  ⟨9576910036, 9576910038, v467, v467⟩,
  ⟨9578006851, 9578006853, v490, v490⟩,
  ⟨9579189981, 9579189983, v514, v514⟩,
  ⟨9579936718, 9579936720, v529, v529⟩,
  ⟨9580502524, 9580502526, v540, v540⟩]
def setOfPairs3 : List Pair := [
  ⟨9581998543, 9581998545, v571, v571⟩,
  ⟨9582517034, 9582517036, v581, v581⟩,
  ⟨9584227877, 9584227879, v616, v616⟩,
  ⟨9584590988, 9584590990, v624, v624⟩,
  ⟨9585407745, 9585407747, v640, v640⟩,
  ⟨9586361261, 9586361263, v660, v660⟩,
  ⟨9586959352, 9586959354, v672, v672⟩,
  ⟨9587756344, 9587756346, v688, v688⟩,
  ⟨9588829040, 9588829042, v710, v710⟩,
  ⟨9589897058, 9589897060, v731, v731⟩]
def setOfPairs4 : List Pair := [
  ⟨9590828022, 9590828024, v750, v750⟩,
  ⟨9592172859, 9592172861, v778, v778⟩,
  ⟨9592955256, 9592955258, v794, v794⟩,
  ⟨9593545552, 9593545554, v806, v806⟩,
  ⟨9594007058, 9594007060, v815, v815⟩,
  ⟨9595546715, 9595546717, v846, v846⟩,
  ⟨9596376366, 9596376368, v863, v863⟩,
  ⟨9597248096, 9597248098, v881, v881⟩,
  ⟨9597896945, 9597896947, v894, v894⟩,
  ⟨9598392283, 9598392285, v904, v904⟩]
def setOfPairs5 : List Pair := [
  ⟨9599829812, 9599829814, v934, v934⟩,
  ⟨9600854157, 9600854159, v954, v954⟩,
  ⟨9602021042, 9602021044, v978, v978⟩,
  ⟨9602814551, 9602814553, v994, v994⟩,
  ⟨9603729448, 9603729450, v1013, v1013⟩,
  ⟨9604367724, 9604367726, v1026, v1026⟩,
  ⟨9605327195, 9605327197, v1045, v1045⟩,
  ⟨9605790972, 9605790974, v1055, v1055⟩,
  ⟨9606976170, 9606976172, v1079, v1079⟩,
  ⟨9607710847, 9607710849, v1094, v1094⟩]
def setOfPairs6 : List Pair := [
  ⟨9609162268, 9609162270, v1123, v1123⟩,
  ⟨9609952646, 9609952648, v1139, v1139⟩,
  ⟨9610669497, 9610669499, v1154, v1154⟩,
  ⟨9611647892, 9611647894, v1174, v1174⟩,
  ⟨9612697216, 9612697218, v1195, v1195⟩,
  ⟨9613664505, 9613664507, v1215, v1215⟩,
  ⟨9614399231, 9614399233, v1230, v1230⟩,
  ⟨9615116517, 9615116519, v1245, v1245⟩,
  ⟨9616132874, 9616132876, v1265, v1265⟩,
  ⟨9616912037, 9616912039, v1281, v1281⟩]
def setOfPairs7 : List Pair := [
  ⟨9617762755, 9617762757, v1298, v1298⟩,
  ⟨9618256203, 9618256205, v1308, v1308⟩,
  ⟨9620474505, 9620474507, v1354, v1354⟩,
  ⟨9620903779, 9620903781, v1362, v1362⟩,
  ⟨9621657310, 9621657312, v1378, v1378⟩,
  ⟨9622667674, 9622667676, v1398, v1398⟩,
  ⟨9623284438, 9623284440, v1411, v1411⟩,
  ⟨9623967238, 9623967240, v1425, v1425⟩,
  ⟨9625178975, 9625178977, v1449, v1449⟩,
  ⟨9626264391, 9626264393, v1471, v1471⟩]
def setOfPairs8 : List Pair := [
  ⟨9626702878, 9626702880, v1480, v1480⟩,
  ⟨9627713377, 9627713379, v1501, v1501⟩,
  ⟨9628875409, 9628875411, v1524, v1524⟩,
  ⟨9629807240, 9629807242, v1543, v1543⟩,
  ⟨9630926445, 9630926447, v1566, v1566⟩,
  ⟨9631313166, 9631313168, v1574, v1574⟩,
  ⟨9632825366, 9632825368, v1605, v1605⟩,
  ⟨9633629561, 9633629563, v1621, v1621⟩,
  ⟨9634118627, 9634118629, v1631, v1631⟩,
  ⟨9634803696, 9634803698, v1645, v1645⟩]
def setOfPairs9 : List Pair := [
  ⟨9635561275, 9635561277, v1660, v1660⟩,
  ⟨9636798035, 9636798037, v1686, v1686⟩,
  ⟨9637947630, 9637947632, v1709, v1709⟩,
  ⟨9638970593, 9638970595, v1730, v1730⟩,
  ⟨9639945999, 9639946001, v1750, v1750⟩,
  ⟨9640646013, 9640646015, v1764, v1764⟩,
  ⟨9641654870, 9641654872, v1784, v1784⟩,
  ⟨9642092520, 9642092522, v1793, v1793⟩,
  ⟨9643272570, 9643272572, v1817, v1817⟩,
  ⟨9644147519, 9644147521, v1835, v1835⟩]
def setOfPairs10 : List Pair := [
  ⟨9645251626, 9645251628, v1858, v1858⟩,
  ⟨9645629738, 9645629740, v1865, v1865⟩,
  ⟨9646906273, 9646906275, v1891, v1891⟩,
  ⟨9647372188, 9647372190, v1901, v1901⟩,
  ⟨9648825889, 9648825891, v1930, v1930⟩,
  ⟨9650098343, 9650098345, v1956, v1956⟩,
  ⟨9650843722, 9650843724, v1971, v1971⟩]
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

def raw : List (Nat × Nat) := [(9555024629,9555024631),
  (9555990069,9555990071),
  (9556363886,9556363888),
  (9557188126,9557188128),
  (9557815255,9557815257),
  (9559263836,9559263838),
  (9560011107,9560011109),
  (9560770181,9560770183),
  (9561766304,9561766306),
  (9563135049,9563135051),
  (9563610036,9563610038),
  (9564675009,9564675011),
  (9565639765,9565639767),
  (9566571834,9566571836),
  (9567296420,9567296422),
  (9568318575,9568318577),
  (9568889599,9568889601),
  (9569551486,9569551488),
  (9570480440,9570480442),
  (9572393640,9572393642),
  (9572946280,9572946282),
  (9573967280,9573967282),
  (9574304352,9574304354),
  (9575551334,9575551336),
  (9576515656,9576515658),
  (9576910036,9576910038),
  (9578006851,9578006853),
  (9579189981,9579189983),
  (9579936718,9579936720),
  (9580502524,9580502526),
  (9581998543,9581998545),
  (9582517034,9582517036),
  (9584227877,9584227879),
  (9584590988,9584590990),
  (9585407745,9585407747),
  (9586361261,9586361263),
  (9586959352,9586959354),
  (9587756344,9587756346),
  (9588829040,9588829042),
  (9589897058,9589897060),
  (9590828022,9590828024),
  (9592172859,9592172861),
  (9592955256,9592955258),
  (9593545552,9593545554),
  (9594007058,9594007060),
  (9595546715,9595546717),
  (9596376366,9596376368),
  (9597248096,9597248098),
  (9597896945,9597896947),
  (9598392283,9598392285),
  (9599829812,9599829814),
  (9600854157,9600854159),
  (9602021042,9602021044),
  (9602814551,9602814553),
  (9603729448,9603729450),
  (9604367724,9604367726),
  (9605327195,9605327197),
  (9605790972,9605790974),
  (9606976170,9606976172),
  (9607710847,9607710849),
  (9609162268,9609162270),
  (9609952646,9609952648),
  (9610669497,9610669499),
  (9611647892,9611647894),
  (9612697216,9612697218),
  (9613664505,9613664507),
  (9614399231,9614399233),
  (9615116517,9615116519),
  (9616132874,9616132876),
  (9616912037,9616912039),
  (9617762755,9617762757),
  (9618256203,9618256205),
  (9620474505,9620474507),
  (9620903779,9620903781),
  (9621657310,9621657312),
  (9622667674,9622667676),
  (9623284438,9623284440),
  (9623967238,9623967240),
  (9625178975,9625178977),
  (9626264391,9626264393),
  (9626702878,9626702880),
  (9627713377,9627713379),
  (9628875409,9628875411),
  (9629807240,9629807242),
  (9630926445,9630926447),
  (9631313166,9631313168),
  (9632825366,9632825368),
  (9633629561,9633629563),
  (9634118627,9634118629),
  (9634803696,9634803698),
  (9635561275,9635561277),
  (9636798035,9636798037),
  (9637947630,9637947632),
  (9638970593,9638970595),
  (9639945999,9639946001),
  (9640646013,9640646015),
  (9641654870,9641654872),
  (9642092520,9642092522),
  (9643272570,9643272572),
  (9644147519,9644147521),
  (9645251626,9645251628),
  (9645629738,9645629740),
  (9646906273,9646906275),
  (9647372188,9647372190),
  (9648825889,9648825891),
  (9650098343,9650098345),
  (9650843722,9650843724)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G9112.ClosedWindow
