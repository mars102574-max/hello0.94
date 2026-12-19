import Psi094.EM.G8744.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G8744.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G8744.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G8744 Generated.Psi094.EM.G8744.Core Generated.Psi094.EM.G8744.Phase3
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


def anc := _root_.Psi094.Tail.anchor 2 14
open Generated.Psi094.EM.G8744.Stencil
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
  ⟨9169853561, 9169853563, v36, v36⟩,
  ⟨9170821747, 9170821749, v56, v56⟩,
  ⟨9171310773, 9171310775, v66, v66⟩,
  ⟨9172740795, 9172740797, v95, v95⟩,
  ⟨9173346099, 9173346101, v107, v107⟩,
  ⟨9174532932, 9174532934, v132, v132⟩,
  ⟨9175386120, 9175386122, v149, v149⟩,
  ⟨9176451834, 9176451836, v171, v171⟩,
  ⟨9177136250, 9177136252, v184, v184⟩,
  ⟨9177842595, 9177842597, v199, v199⟩]
def setOfPairs1 : List Pair := [
  ⟨9178998887, 9178998889, v222, v222⟩,
  ⟨9179505787, 9179505789, v233, v233⟩,
  ⟨9180292501, 9180292503, v249, v249⟩,
  ⟨9181377415, 9181377417, v271, v271⟩,
  ⟨9183326950, 9183326952, v310, v310⟩,
  ⟨9183774752, 9183774754, v320, v320⟩,
  ⟨9184274479, 9184274481, v330, v330⟩,
  ⟨9185097920, 9185097922, v346, v346⟩,
  ⟨9186362272, 9186362274, v372, v372⟩,
  ⟨9186926291, 9186926293, v384, v384⟩]
def setOfPairs2 : List Pair := [
  ⟨9187967777, 9187967779, v405, v405⟩,
  ⟨9189087215, 9189087217, v428, v428⟩,
  ⟨9189359024, 9189359026, v433, v433⟩,
  ⟨9190774790, 9190774792, v462, v462⟩,
  ⟨9191545772, 9191545774, v478, v478⟩,
  ⟨9192560943, 9192560945, v498, v498⟩,
  ⟨9193702442, 9193702444, v522, v522⟩,
  ⟨9194753648, 9194753650, v543, v543⟩,
  ⟨9195352288, 9195352290, v555, v555⟩,
  ⟨9196348184, 9196348186, v575, v575⟩]
def setOfPairs3 : List Pair := [
  ⟨9197091228, 9197091230, v590, v590⟩,
  ⟨9197475716, 9197475718, v598, v598⟩,
  ⟨9198542560, 9198542562, v620, v620⟩,
  ⟨9200093168, 9200093170, v652, v652⟩,
  ⟨9200559111, 9200559113, v661, v661⟩,
  ⟨9201929331, 9201929333, v689, v689⟩,
  ⟨9202735855, 9202735857, v705, v705⟩,
  ⟨9203692839, 9203692841, v725, v725⟩,
  ⟨9204417695, 9204417697, v740, v740⟩,
  ⟨9204974224, 9204974226, v751, v751⟩]
def setOfPairs4 : List Pair := [
  ⟨9206365318, 9206365320, v779, v779⟩,
  ⟨9207284811, 9207284813, v798, v798⟩,
  ⟨9207965121, 9207965123, v812, v812⟩,
  ⟨9208593807, 9208593809, v824, v824⟩,
  ⟨9209395053, 9209395055, v841, v841⟩,
  ⟨9210794533, 9210794535, v869, v869⟩,
  ⟨9212106118, 9212106120, v896, v896⟩,
  ⟨9212790221, 9212790223, v910, v910⟩,
  ⟨9213759427, 9213759429, v930, v930⟩,
  ⟨9214378935, 9214378937, v942, v942⟩]
def setOfPairs5 : List Pair := [
  ⟨9215131384, 9215131386, v957, v957⟩,
  ⟨9216109265, 9216109267, v977, v977⟩,
  ⟨9217041668, 9217041670, v996, v996⟩,
  ⟨9217617819, 9217617821, v1008, v1008⟩,
  ⟨9218939420, 9218939422, v1035, v1035⟩,
  ⟨9220063876, 9220063878, v1058, v1058⟩,
  ⟨9220913194, 9220913196, v1075, v1075⟩,
  ⟨9221731212, 9221731214, v1092, v1092⟩,
  ⟨9222333078, 9222333080, v1104, v1104⟩,
  ⟨9223909249, 9223909251, v1136, v1136⟩]
def setOfPairs6 : List Pair := [
  ⟨9224618077, 9224618079, v1151, v1151⟩,
  ⟨9225301884, 9225301886, v1164, v1164⟩,
  ⟨9225853689, 9225853691, v1176, v1176⟩,
  ⟨9227078274, 9227078276, v1201, v1201⟩,
  ⟨9227891156, 9227891158, v1217, v1217⟩,
  ⟨9228386655, 9228386657, v1227, v1227⟩,
  ⟨9230230704, 9230230706, v1265, v1265⟩,
  ⟨9231063573, 9231063575, v1282, v1282⟩,
  ⟨9231894285, 9231894287, v1299, v1299⟩,
  ⟨9232891181, 9232891183, v1319, v1319⟩]
def setOfPairs7 : List Pair := [
  ⟨9233340233, 9233340235, v1328, v1328⟩,
  ⟨9234046035, 9234046037, v1342, v1342⟩,
  ⟨9235321321, 9235321323, v1368, v1368⟩,
  ⟨9236091569, 9236091571, v1384, v1384⟩,
  ⟨9237339569, 9237339571, v1409, v1409⟩,
  ⟨9237796725, 9237796727, v1419, v1419⟩,
  ⟨9238586481, 9238586483, v1435, v1435⟩,
  ⟨9240227635, 9240227637, v1468, v1468⟩,
  ⟨9240812678, 9240812680, v1480, v1480⟩,
  ⟨9241972873, 9241972875, v1504, v1504⟩]
def setOfPairs8 : List Pair := [
  ⟨9242475261, 9242475263, v1514, v1514⟩,
  ⟨9243821230, 9243821232, v1541, v1541⟩,
  ⟨9244595910, 9244595912, v1557, v1557⟩,
  ⟨9244872961, 9244872963, v1563, v1563⟩,
  ⟨9245928485, 9245928487, v1584, v1584⟩,
  ⟨9246623181, 9246623183, v1598, v1598⟩,
  ⟨9248254991, 9248254993, v1631, v1631⟩,
  ⟨9249312717, 9249312719, v1653, v1653⟩,
  ⟨9249937751, 9249937753, v1666, v1666⟩,
  ⟨9250996990, 9250996992, v1687, v1687⟩]
def setOfPairs9 : List Pair := [
  ⟨9251567633, 9251567635, v1699, v1699⟩,
  ⟨9252557368, 9252557370, v1719, v1719⟩,
  ⟨9253496129, 9253496131, v1738, v1738⟩,
  ⟨9254466552, 9254466554, v1758, v1758⟩,
  ⟨9255225955, 9255225957, v1773, v1773⟩,
  ⟨9255986233, 9255986235, v1789, v1789⟩,
  ⟨9256961991, 9256961993, v1809, v1809⟩,
  ⟨9258088113, 9258088115, v1831, v1831⟩,
  ⟨9258671636, 9258671638, v1843, v1843⟩,
  ⟨9260474064, 9260474066, v1880, v1880⟩]
def setOfPairs10 : List Pair := [
  ⟨9261123793, 9261123795, v1893, v1893⟩,
  ⟨9261723400, 9261723402, v1905, v1905⟩,
  ⟨9262442240, 9262442242, v1920, v1920⟩,
  ⟨9263358760, 9263358762, v1939, v1939⟩,
  ⟨9264062789, 9264062791, v1953, v1953⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104]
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

def raw : List (Nat × Nat) := [(9169853561,9169853563),
  (9170821747,9170821749),
  (9171310773,9171310775),
  (9172740795,9172740797),
  (9173346099,9173346101),
  (9174532932,9174532934),
  (9175386120,9175386122),
  (9176451834,9176451836),
  (9177136250,9177136252),
  (9177842595,9177842597),
  (9178998887,9178998889),
  (9179505787,9179505789),
  (9180292501,9180292503),
  (9181377415,9181377417),
  (9183326950,9183326952),
  (9183774752,9183774754),
  (9184274479,9184274481),
  (9185097920,9185097922),
  (9186362272,9186362274),
  (9186926291,9186926293),
  (9187967777,9187967779),
  (9189087215,9189087217),
  (9189359024,9189359026),
  (9190774790,9190774792),
  (9191545772,9191545774),
  (9192560943,9192560945),
  (9193702442,9193702444),
  (9194753648,9194753650),
  (9195352288,9195352290),
  (9196348184,9196348186),
  (9197091228,9197091230),
  (9197475716,9197475718),
  (9198542560,9198542562),
  (9200093168,9200093170),
  (9200559111,9200559113),
  (9201929331,9201929333),
  (9202735855,9202735857),
  (9203692839,9203692841),
  (9204417695,9204417697),
  (9204974224,9204974226),
  (9206365318,9206365320),
  (9207284811,9207284813),
  (9207965121,9207965123),
  (9208593807,9208593809),
  (9209395053,9209395055),
  (9210794533,9210794535),
  (9212106118,9212106120),
  (9212790221,9212790223),
  (9213759427,9213759429),
  (9214378935,9214378937),
  (9215131384,9215131386),
  (9216109265,9216109267),
  (9217041668,9217041670),
  (9217617819,9217617821),
  (9218939420,9218939422),
  (9220063876,9220063878),
  (9220913194,9220913196),
  (9221731212,9221731214),
  (9222333078,9222333080),
  (9223909249,9223909251),
  (9224618077,9224618079),
  (9225301884,9225301886),
  (9225853689,9225853691),
  (9227078274,9227078276),
  (9227891156,9227891158),
  (9228386655,9228386657),
  (9230230704,9230230706),
  (9231063573,9231063575),
  (9231894285,9231894287),
  (9232891181,9232891183),
  (9233340233,9233340235),
  (9234046035,9234046037),
  (9235321321,9235321323),
  (9236091569,9236091571),
  (9237339569,9237339571),
  (9237796725,9237796727),
  (9238586481,9238586483),
  (9240227635,9240227637),
  (9240812678,9240812680),
  (9241972873,9241972875),
  (9242475261,9242475263),
  (9243821230,9243821232),
  (9244595910,9244595912),
  (9244872961,9244872963),
  (9245928485,9245928487),
  (9246623181,9246623183),
  (9248254991,9248254993),
  (9249312717,9249312719),
  (9249937751,9249937753),
  (9250996990,9250996992),
  (9251567633,9251567635),
  (9252557368,9252557370),
  (9253496129,9253496131),
  (9254466552,9254466554),
  (9255225955,9255225957),
  (9255986233,9255986235),
  (9256961991,9256961993),
  (9258088113,9258088115),
  (9258671636,9258671638),
  (9260474064,9260474066),
  (9261123793,9261123795),
  (9261723400,9261723402),
  (9262442240,9262442242),
  (9263358760,9263358762),
  (9264062789,9264062791)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G8744.ClosedWindow
