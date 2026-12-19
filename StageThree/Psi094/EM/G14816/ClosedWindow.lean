import Psi094.EM.G14816.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G14816.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G14816.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G14816 Generated.Psi094.EM.G14816.Core Generated.Psi094.EM.G14816.Phase3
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


def anc := _root_.Psi094.Tail.anchor 21 3
open Generated.Psi094.EM.G14816.Stencil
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
  ⟨15535850800, 15535850802, v17, v17⟩,
  ⟨15536534690, 15536534692, v31, v31⟩,
  ⟨15537064268, 15537064270, v42, v42⟩,
  ⟨15538278198, 15538278200, v66, v66⟩,
  ⟨15539055715, 15539055717, v82, v82⟩,
  ⟨15539873770, 15539873772, v99, v99⟩,
  ⟨15541340507, 15541340509, v129, v129⟩,
  ⟨15541773877, 15541773879, v137, v137⟩,
  ⟨15542349278, 15542349280, v149, v149⟩,
  ⟨15543523366, 15543523368, v173, v173⟩]
def setOfPairs1 : List Pair := [
  ⟨15544468473, 15544468475, v192, v192⟩,
  ⟨15545357435, 15545357437, v210, v210⟩,
  ⟨15546120178, 15546120180, v226, v226⟩,
  ⟨15546495737, 15546495739, v233, v233⟩,
  ⟨15547497538, 15547497540, v254, v254⟩,
  ⟨15548400243, 15548400245, v272, v272⟩,
  ⟨15549153740, 15549153742, v288, v288⟩,
  ⟨15549827581, 15549827583, v301, v301⟩,
  ⟨15551540187, 15551540189, v336, v336⟩,
  ⟨15552409535, 15552409537, v354, v354⟩]
def setOfPairs2 : List Pair := [
  ⟨15552793680, 15552793682, v362, v362⟩,
  ⟨15553701809, 15553701811, v380, v380⟩,
  ⟨15554303014, 15554303016, v392, v392⟩,
  ⟨15555106319, 15555106321, v409, v409⟩,
  ⟨15556083279, 15556083281, v428, v428⟩,
  ⟨15556995224, 15556995226, v447, v447⟩,
  ⟨15557861158, 15557861160, v465, v465⟩,
  ⟨15558568920, 15558568922, v479, v479⟩,
  ⟨15559228491, 15559228493, v492, v492⟩,
  ⟨15560635199, 15560635201, v521, v521⟩]
def setOfPairs3 : List Pair := [
  ⟨15561243263, 15561243265, v533, v533⟩,
  ⟨15562363586, 15562363588, v556, v556⟩,
  ⟨15562979853, 15562979855, v569, v569⟩,
  ⟨15563889898, 15563889900, v587, v587⟩,
  ⟨15564905669, 15564905671, v608, v608⟩,
  ⟨15565396396, 15565396398, v618, v618⟩,
  ⟨15566294049, 15566294051, v636, v636⟩,
  ⟨15566557958, 15566557960, v642, v642⟩,
  ⟨15567604158, 15567604160, v663, v663⟩,
  ⟨15569339382, 15569339384, v698, v698⟩]
def setOfPairs4 : List Pair := [
  ⟨15569779137, 15569779139, v707, v707⟩,
  ⟨15570654049, 15570654051, v725, v725⟩,
  ⟨15571694134, 15571694136, v746, v746⟩,
  ⟨15572338603, 15572338605, v759, v759⟩,
  ⟨15572958290, 15572958292, v772, v772⟩,
  ⟨15573989847, 15573989849, v793, v793⟩,
  ⟨15574825854, 15574825856, v810, v810⟩,
  ⟨15575521320, 15575521322, v824, v824⟩,
  ⟨15576611484, 15576611486, v846, v846⟩,
  ⟨15577242569, 15577242571, v859, v859⟩]
def setOfPairs5 : List Pair := [
  ⟨15577756520, 15577756522, v869, v869⟩,
  ⟨15579134867, 15579134869, v897, v897⟩,
  ⟨15579805218, 15579805220, v911, v911⟩,
  ⟨15581208424, 15581208426, v940, v940⟩,
  ⟨15581941199, 15581941201, v955, v955⟩,
  ⟨15582612645, 15582612647, v968, v968⟩,
  ⟨15583362953, 15583362955, v983, v983⟩,
  ⟨15583597138, 15583597140, v988, v988⟩,
  ⟨15585055054, 15585055056, v1018, v1018⟩,
  ⟨15585671803, 15585671805, v1030, v1030⟩]
def setOfPairs6 : List Pair := [
  ⟨15586383414, 15586383416, v1045, v1045⟩,
  ⟨15587456417, 15587456419, v1067, v1067⟩,
  ⟨15588469886, 15588469888, v1087, v1087⟩,
  ⟨15589656776, 15589656778, v1112, v1112⟩,
  ⟨15590291301, 15590291303, v1124, v1124⟩,
  ⟨15590642541, 15590642543, v1132, v1132⟩,
  ⟨15591658974, 15591658976, v1152, v1152⟩,
  ⟨15593078647, 15593078649, v1181, v1181⟩,
  ⟨15593385020, 15593385022, v1187, v1187⟩,
  ⟨15594411893, 15594411895, v1208, v1208⟩]
def setOfPairs7 : List Pair := [
  ⟨15594946447, 15594946449, v1219, v1219⟩,
  ⟨15595781229, 15595781231, v1236, v1236⟩,
  ⟨15596482828, 15596482830, v1250, v1250⟩,
  ⟨15597516346, 15597516348, v1271, v1271⟩,
  ⟨15599187883, 15599187885, v1305, v1305⟩,
  ⟨15599430387, 15599430389, v1310, v1310⟩,
  ⟨15600491903, 15600491905, v1332, v1332⟩,
  ⟨15601096708, 15601096710, v1344, v1344⟩,
  ⟨15602197575, 15602197577, v1367, v1367⟩,
  ⟨15602781274, 15602781276, v1379, v1379⟩]
def setOfPairs8 : List Pair := [
  ⟨15603109940, 15603109942, v1385, v1385⟩,
  ⟨15604354343, 15604354345, v1411, v1411⟩,
  ⟨15605356673, 15605356675, v1431, v1431⟩,
  ⟨15606337700, 15606337702, v1451, v1451⟩,
  ⟨15606835687, 15606835689, v1461, v1461⟩,
  ⟨15607851864, 15607851866, v1482, v1482⟩,
  ⟨15608725771, 15608725773, v1500, v1500⟩,
  ⟨15609909779, 15609909781, v1524, v1524⟩,
  ⟨15610624973, 15610624975, v1538, v1538⟩,
  ⟨15611207593, 15611207595, v1550, v1550⟩]
def setOfPairs9 : List Pair := [
  ⟨15612294245, 15612294247, v1572, v1572⟩,
  ⟨15612991387, 15612991389, v1586, v1586⟩,
  ⟨15613707024, 15613707026, v1601, v1601⟩,
  ⟨15614287316, 15614287318, v1613, v1613⟩,
  ⟨15615262869, 15615262871, v1633, v1633⟩,
  ⟨15616083282, 15616083284, v1649, v1649⟩,
  ⟨15617530531, 15617530533, v1679, v1679⟩,
  ⟨15618700034, 15618700036, v1702, v1702⟩,
  ⟨15618867805, 15618867807, v1706, v1706⟩,
  ⟨15619766775, 15619766777, v1724, v1724⟩]
def setOfPairs10 : List Pair := [
  ⟨15620604369, 15620604371, v1741, v1741⟩,
  ⟨15621159137, 15621159139, v1752, v1752⟩,
  ⟨15622335286, 15622335288, v1776, v1776⟩,
  ⟨15623525631, 15623525633, v1801, v1801⟩,
  ⟨15623824139, 15623824141, v1807, v1807⟩,
  ⟨15624249277, 15624249279, v1815, v1815⟩,
  ⟨15625794960, 15625794962, v1847, v1847⟩,
  ⟨15626480782, 15626480784, v1861, v1861⟩,
  ⟨15627452802, 15627452804, v1881, v1881⟩,
  ⟨15628219331, 15628219333, v1896, v1896⟩]
def setOfPairs11 : List Pair := [
  ⟨15629526978, 15629526980, v1923, v1923⟩,
  ⟨15630199516, 15630199518, v1936, v1936⟩,
  ⟨15630786504, 15630786506, v1948, v1948⟩,
  ⟨15631527449, 15631527451, v1963, v1963⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111, 112, 112, 113, 113]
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

def raw : List (Nat × Nat) := [(15535850800,15535850802),
  (15536534690,15536534692),
  (15537064268,15537064270),
  (15538278198,15538278200),
  (15539055715,15539055717),
  (15539873770,15539873772),
  (15541340507,15541340509),
  (15541773877,15541773879),
  (15542349278,15542349280),
  (15543523366,15543523368),
  (15544468473,15544468475),
  (15545357435,15545357437),
  (15546120178,15546120180),
  (15546495737,15546495739),
  (15547497538,15547497540),
  (15548400243,15548400245),
  (15549153740,15549153742),
  (15549827581,15549827583),
  (15551540187,15551540189),
  (15552409535,15552409537),
  (15552793680,15552793682),
  (15553701809,15553701811),
  (15554303014,15554303016),
  (15555106319,15555106321),
  (15556083279,15556083281),
  (15556995224,15556995226),
  (15557861158,15557861160),
  (15558568920,15558568922),
  (15559228491,15559228493),
  (15560635199,15560635201),
  (15561243263,15561243265),
  (15562363586,15562363588),
  (15562979853,15562979855),
  (15563889898,15563889900),
  (15564905669,15564905671),
  (15565396396,15565396398),
  (15566294049,15566294051),
  (15566557958,15566557960),
  (15567604158,15567604160),
  (15569339382,15569339384),
  (15569779137,15569779139),
  (15570654049,15570654051),
  (15571694134,15571694136),
  (15572338603,15572338605),
  (15572958290,15572958292),
  (15573989847,15573989849),
  (15574825854,15574825856),
  (15575521320,15575521322),
  (15576611484,15576611486),
  (15577242569,15577242571),
  (15577756520,15577756522),
  (15579134867,15579134869),
  (15579805218,15579805220),
  (15581208424,15581208426),
  (15581941199,15581941201),
  (15582612645,15582612647),
  (15583362953,15583362955),
  (15583597138,15583597140),
  (15585055054,15585055056),
  (15585671803,15585671805),
  (15586383414,15586383416),
  (15587456417,15587456419),
  (15588469886,15588469888),
  (15589656776,15589656778),
  (15590291301,15590291303),
  (15590642541,15590642543),
  (15591658974,15591658976),
  (15593078647,15593078649),
  (15593385020,15593385022),
  (15594411893,15594411895),
  (15594946447,15594946449),
  (15595781229,15595781231),
  (15596482828,15596482830),
  (15597516346,15597516348),
  (15599187883,15599187885),
  (15599430387,15599430389),
  (15600491903,15600491905),
  (15601096708,15601096710),
  (15602197575,15602197577),
  (15602781274,15602781276),
  (15603109940,15603109942),
  (15604354343,15604354345),
  (15605356673,15605356675),
  (15606337700,15606337702),
  (15606835687,15606835689),
  (15607851864,15607851866),
  (15608725771,15608725773),
  (15609909779,15609909781),
  (15610624973,15610624975),
  (15611207593,15611207595),
  (15612294245,15612294247),
  (15612991387,15612991389),
  (15613707024,15613707026),
  (15614287316,15614287318),
  (15615262869,15615262871),
  (15616083282,15616083284),
  (15617530531,15617530533),
  (15618700034,15618700036),
  (15618867805,15618867807),
  (15619766775,15619766777),
  (15620604369,15620604371),
  (15621159137,15621159139),
  (15622335286,15622335288),
  (15623525631,15623525633),
  (15623824139,15623824141),
  (15624249277,15624249279),
  (15625794960,15625794962),
  (15626480782,15626480784),
  (15627452802,15627452804),
  (15628219331,15628219333),
  (15629526978,15629526980),
  (15630199516,15630199518),
  (15630786504,15630786506),
  (15631527449,15631527451)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G14816.ClosedWindow
