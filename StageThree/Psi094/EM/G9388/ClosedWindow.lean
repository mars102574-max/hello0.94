import Psi094.EM.G9388.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G9388.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G9388.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G9388 Generated.Psi094.EM.G9388.Core Generated.Psi094.EM.G9388.Phase3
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


def anc := _root_.Psi094.Tail.anchor 7 11
open Generated.Psi094.EM.G9388.Stencil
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
  ⟨9844159206, 9844159208, v16, v16⟩,
  ⟨9845058221, 9845058223, v35, v35⟩,
  ⟨9846223500, 9846223502, v58, v58⟩,
  ⟨9847229397, 9847229399, v79, v79⟩,
  ⟨9848546501, 9848546503, v106, v106⟩,
  ⟨9849237119, 9849237121, v120, v120⟩,
  ⟨9850306959, 9850306961, v142, v142⟩,
  ⟨9851046234, 9851046236, v157, v157⟩,
  ⟨9851479959, 9851479961, v165, v165⟩,
  ⟨9852237968, 9852237970, v181, v181⟩]
def setOfPairs1 : List Pair := [
  ⟨9853964191, 9853964193, v216, v216⟩,
  ⟨9854326687, 9854326689, v223, v223⟩,
  ⟨9855166178, 9855166180, v240, v240⟩,
  ⟨9856084036, 9856084038, v259, v259⟩,
  ⟨9857223487, 9857223489, v282, v282⟩,
  ⟨9858111259, 9858111261, v300, v300⟩,
  ⟨9859291318, 9859291320, v324, v324⟩,
  ⟨9860161659, 9860161661, v342, v342⟩,
  ⟨9860725693, 9860725695, v353, v353⟩,
  ⟨9861923212, 9861923214, v378, v378⟩]
def setOfPairs2 : List Pair := [
  ⟨9862400426, 9862400428, v388, v388⟩,
  ⟨9863239114, 9863239116, v405, v405⟩,
  ⟨9864214087, 9864214089, v424, v424⟩,
  ⟨9864736078, 9864736080, v435, v435⟩,
  ⟨9866545815, 9866545817, v472, v472⟩,
  ⟨9867733433, 9867733435, v496, v496⟩,
  ⟨9867948108, 9867948110, v500, v500⟩,
  ⟨9868627985, 9868627987, v514, v514⟩,
  ⟨9870022918, 9870022920, v543, v543⟩,
  ⟨9870618346, 9870618348, v555, v555⟩]
def setOfPairs3 : List Pair := [
  ⟨9871678923, 9871678925, v576, v576⟩,
  ⟨9872455019, 9872455021, v592, v592⟩,
  ⟨9873206176, 9873206178, v607, v607⟩,
  ⟨9874234871, 9874234873, v628, v628⟩,
  ⟨9874999003, 9874999005, v644, v644⟩,
  ⟨9875854914, 9875854916, v661, v661⟩,
  ⟨9877317766, 9877317768, v691, v691⟩,
  ⟨9878196802, 9878196804, v709, v709⟩,
  ⟨9879186981, 9879186983, v729, v729⟩,
  ⟨9879725026, 9879725028, v740, v740⟩]
def setOfPairs4 : List Pair := [
  ⟨9880533197, 9880533199, v756, v756⟩,
  ⟨9881351364, 9881351366, v773, v773⟩,
  ⟨9881963264, 9881963266, v786, v786⟩,
  ⟨9883260774, 9883260776, v812, v812⟩,
  ⟨9884408902, 9884408904, v835, v835⟩,
  ⟨9884794390, 9884794392, v843, v843⟩,
  ⟨9886221160, 9886221162, v872, v872⟩,
  ⟨9887420664, 9887420666, v897, v897⟩,
  ⟨9887625012, 9887625014, v901, v901⟩,
  ⟨9888633206, 9888633208, v921, v921⟩]
def setOfPairs5 : List Pair := [
  ⟨9889629393, 9889629395, v942, v942⟩,
  ⟨9890917332, 9890917334, v968, v968⟩,
  ⟨9891348498, 9891348500, v977, v977⟩,
  ⟨9892084281, 9892084283, v991, v991⟩,
  ⟨9892965033, 9892965035, v1009, v1009⟩,
  ⟨9893520409, 9893520411, v1021, v1021⟩,
  ⟨9895599248, 9895599250, v1063, v1063⟩,
  ⟨9895851585, 9895851587, v1068, v1068⟩,
  ⟨9897336049, 9897336051, v1098, v1098⟩,
  ⟨9897811222, 9897811224, v1108, v1108⟩]
def setOfPairs6 : List Pair := [
  ⟨9898535030, 9898535032, v1123, v1123⟩,
  ⟨9899400567, 9899400569, v1140, v1140⟩,
  ⟨9900504746, 9900504748, v1163, v1163⟩,
  ⟨9900942566, 9900942568, v1172, v1172⟩,
  ⟨9902174239, 9902174241, v1197, v1197⟩,
  ⟨9903078221, 9903078223, v1215, v1215⟩,
  ⟨9904059958, 9904059960, v1235, v1235⟩,
  ⟨9905019608, 9905019610, v1255, v1255⟩,
  ⟨9905683689, 9905683691, v1268, v1268⟩,
  ⟨9906849080, 9906849082, v1292, v1292⟩]
def setOfPairs7 : List Pair := [
  ⟨9908205996, 9908205998, v1319, v1319⟩,
  ⟨9908633966, 9908633968, v1328, v1328⟩,
  ⟨9909202911, 9909202913, v1340, v1340⟩,
  ⟨9910137939, 9910137941, v1359, v1359⟩,
  ⟨9911296565, 9911296567, v1382, v1382⟩,
  ⟨9911749798, 9911749800, v1392, v1392⟩,
  ⟨9912592070, 9912592072, v1409, v1409⟩,
  ⟨9914225090, 9914225092, v1442, v1442⟩,
  ⟨9915208610, 9915208612, v1462, v1462⟩,
  ⟨9916004537, 9916004539, v1478, v1478⟩]
def setOfPairs8 : List Pair := [
  ⟨9916687254, 9916687256, v1492, v1492⟩,
  ⟨9917402863, 9917402865, v1507, v1507⟩,
  ⟨9918298648, 9918298650, v1525, v1525⟩,
  ⟨9919287169, 9919287171, v1545, v1545⟩,
  ⟨9920476633, 9920476635, v1569, v1569⟩,
  ⟨9921002127, 9921002129, v1580, v1580⟩,
  ⟨9921770804, 9921770806, v1595, v1595⟩,
  ⟨9922608119, 9922608121, v1612, v1612⟩,
  ⟨9923951752, 9923951754, v1640, v1640⟩,
  ⟨9925046456, 9925046458, v1662, v1662⟩]
def setOfPairs9 : List Pair := [
  ⟨9925811164, 9925811166, v1678, v1678⟩,
  ⟨9926578102, 9926578104, v1693, v1693⟩,
  ⟨9927771430, 9927771432, v1718, v1718⟩,
  ⟨9928436407, 9928436409, v1731, v1731⟩,
  ⟨9929104596, 9929104598, v1745, v1745⟩,
  ⟨9929444300, 9929444302, v1752, v1752⟩,
  ⟨9930940371, 9930940373, v1782, v1782⟩,
  ⟨9931922362, 9931922364, v1802, v1802⟩,
  ⟨9933063918, 9933063920, v1825, v1825⟩,
  ⟨9933918651, 9933918653, v1843, v1843⟩]
def setOfPairs10 : List Pair := [
  ⟨9934620322, 9934620324, v1857, v1857⟩,
  ⟨9935850591, 9935850593, v1882, v1882⟩,
  ⟨9936221907, 9936221909, v1889, v1889⟩,
  ⟨9937499335, 9937499337, v1915, v1915⟩,
  ⟨9938222259, 9938222261, v1930, v1930⟩,
  ⟨9939300593, 9939300595, v1952, v1952⟩,
  ⟨9939692529, 9939692531, v1960, v1960⟩]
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

def raw : List (Nat × Nat) := [(9844159206,9844159208),
  (9845058221,9845058223),
  (9846223500,9846223502),
  (9847229397,9847229399),
  (9848546501,9848546503),
  (9849237119,9849237121),
  (9850306959,9850306961),
  (9851046234,9851046236),
  (9851479959,9851479961),
  (9852237968,9852237970),
  (9853964191,9853964193),
  (9854326687,9854326689),
  (9855166178,9855166180),
  (9856084036,9856084038),
  (9857223487,9857223489),
  (9858111259,9858111261),
  (9859291318,9859291320),
  (9860161659,9860161661),
  (9860725693,9860725695),
  (9861923212,9861923214),
  (9862400426,9862400428),
  (9863239114,9863239116),
  (9864214087,9864214089),
  (9864736078,9864736080),
  (9866545815,9866545817),
  (9867733433,9867733435),
  (9867948108,9867948110),
  (9868627985,9868627987),
  (9870022918,9870022920),
  (9870618346,9870618348),
  (9871678923,9871678925),
  (9872455019,9872455021),
  (9873206176,9873206178),
  (9874234871,9874234873),
  (9874999003,9874999005),
  (9875854914,9875854916),
  (9877317766,9877317768),
  (9878196802,9878196804),
  (9879186981,9879186983),
  (9879725026,9879725028),
  (9880533197,9880533199),
  (9881351364,9881351366),
  (9881963264,9881963266),
  (9883260774,9883260776),
  (9884408902,9884408904),
  (9884794390,9884794392),
  (9886221160,9886221162),
  (9887420664,9887420666),
  (9887625012,9887625014),
  (9888633206,9888633208),
  (9889629393,9889629395),
  (9890917332,9890917334),
  (9891348498,9891348500),
  (9892084281,9892084283),
  (9892965033,9892965035),
  (9893520409,9893520411),
  (9895599248,9895599250),
  (9895851585,9895851587),
  (9897336049,9897336051),
  (9897811222,9897811224),
  (9898535030,9898535032),
  (9899400567,9899400569),
  (9900504746,9900504748),
  (9900942566,9900942568),
  (9902174239,9902174241),
  (9903078221,9903078223),
  (9904059958,9904059960),
  (9905019608,9905019610),
  (9905683689,9905683691),
  (9906849080,9906849082),
  (9908205996,9908205998),
  (9908633966,9908633968),
  (9909202911,9909202913),
  (9910137939,9910137941),
  (9911296565,9911296567),
  (9911749798,9911749800),
  (9912592070,9912592072),
  (9914225090,9914225092),
  (9915208610,9915208612),
  (9916004537,9916004539),
  (9916687254,9916687256),
  (9917402863,9917402865),
  (9918298648,9918298650),
  (9919287169,9919287171),
  (9920476633,9920476635),
  (9921002127,9921002129),
  (9921770804,9921770806),
  (9922608119,9922608121),
  (9923951752,9923951754),
  (9925046456,9925046458),
  (9925811164,9925811166),
  (9926578102,9926578104),
  (9927771430,9927771432),
  (9928436407,9928436409),
  (9929104596,9929104598),
  (9929444300,9929444302),
  (9930940371,9930940373),
  (9931922362,9931922364),
  (9933063918,9933063920),
  (9933918651,9933918653),
  (9934620322,9934620324),
  (9935850591,9935850593),
  (9936221907,9936221909),
  (9937499335,9937499337),
  (9938222259,9938222261),
  (9939300593,9939300595),
  (9939692529,9939692531)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G9388.ClosedWindow
