import Psi094.EM.G9848.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G9848.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G9848.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G9848 Generated.Psi094.EM.G9848.Core Generated.Psi094.EM.G9848.Phase3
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
open Generated.Psi094.EM.G9848.Stencil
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
  ⟨10326967421, 10326967423, v26, v26⟩,
  ⟨10328011897, 10328011899, v47, v47⟩,
  ⟨10328831075, 10328831077, v64, v64⟩,
  ⟨10329698457, 10329698459, v81, v81⟩,
  ⟨10330176441, 10330176443, v91, v91⟩,
  ⟨10331149813, 10331149815, v111, v111⟩,
  ⟨10332287826, 10332287828, v134, v134⟩,
  ⟨10333764508, 10333764510, v164, v164⟩,
  ⟨10334797967, 10334797969, v185, v185⟩,
  ⟨10334950717, 10334950719, v188, v188⟩]
def setOfPairs1 : List Pair := [
  ⟨10335719443, 10335719445, v204, v204⟩,
  ⟨10337034783, 10337034785, v231, v231⟩,
  ⟨10337630199, 10337630201, v243, v243⟩,
  ⟨10338310458, 10338310460, v257, v257⟩,
  ⟨10339337062, 10339337064, v278, v278⟩,
  ⟨10340389109, 10340389111, v299, v299⟩,
  ⟨10341453935, 10341453937, v321, v321⟩,
  ⟨10342608910, 10342608912, v344, v344⟩,
  ⟨10342837350, 10342837352, v349, v349⟩,
  ⟨10343981859, 10343981861, v372, v372⟩]
def setOfPairs2 : List Pair := [
  ⟨10345378735, 10345378737, v400, v400⟩,
  ⟨10345791113, 10345791115, v409, v409⟩,
  ⟨10346765195, 10346765197, v429, v429⟩,
  ⟨10347635752, 10347635754, v446, v446⟩,
  ⟨10348097342, 10348097344, v456, v456⟩,
  ⟨10349248908, 10349248910, v479, v479⟩,
  ⟨10349793517, 10349793519, v490, v490⟩,
  ⟨10351542925, 10351542927, v526, v526⟩,
  ⟨10352128075, 10352128077, v538, v538⟩,
  ⟨10353432037, 10353432039, v564, v564⟩]
def setOfPairs3 : List Pair := [
  ⟨10353979117, 10353979119, v575, v575⟩,
  ⟨10354917631, 10354917633, v595, v595⟩,
  ⟨10355318147, 10355318149, v603, v603⟩,
  ⟨10356238861, 10356238863, v621, v621⟩,
  ⟨10357605823, 10357605825, v649, v649⟩,
  ⟨10358520306, 10358520308, v668, v668⟩,
  ⟨10358920821, 10358920823, v676, v676⟩,
  ⟨10359809759, 10359809761, v694, v694⟩,
  ⟨10361086788, 10361086790, v720, v720⟩,
  ⟨10362229584, 10362229586, v743, v743⟩]
def setOfPairs4 : List Pair := [
  ⟨10362900405, 10362900407, v757, v757⟩,
  ⟨10363756136, 10363756138, v774, v774⟩,
  ⟨10364986043, 10364986045, v799, v799⟩,
  ⟨10365611262, 10365611264, v812, v812⟩,
  ⟨10366045345, 10366045347, v821, v821⟩,
  ⟨10367195110, 10367195112, v844, v844⟩,
  ⟨10367790605, 10367790607, v856, v856⟩,
  ⟨10368698608, 10368698610, v875, v875⟩,
  ⟨10370546147, 10370546149, v912, v912⟩,
  ⟨10370896388, 10370896390, v920, v920⟩]
def setOfPairs5 : List Pair := [
  ⟨10372124376, 10372124378, v945, v945⟩,
  ⟨10372532440, 10372532442, v953, v953⟩,
  ⟨10373439633, 10373439635, v971, v971⟩,
  ⟨10374573342, 10374573344, v994, v994⟩,
  ⟨10375421648, 10375421650, v1012, v1012⟩,
  ⟨10376285896, 10376285898, v1029, v1029⟩,
  ⟨10376732568, 10376732570, v1038, v1038⟩,
  ⟨10378058073, 10378058075, v1065, v1065⟩,
  ⟨10378997094, 10378997096, v1084, v1084⟩,
  ⟨10379230398, 10379230400, v1089, v1089⟩]
def setOfPairs6 : List Pair := [
  ⟨10381033772, 10381033774, v1126, v1126⟩,
  ⟨10382020328, 10382020330, v1146, v1146⟩,
  ⟨10382817063, 10382817065, v1162, v1162⟩,
  ⟨10383434168, 10383434170, v1175, v1175⟩,
  ⟨10384212354, 10384212356, v1191, v1191⟩,
  ⟨10384878011, 10384878013, v1204, v1204⟩,
  ⟨10386032830, 10386032832, v1228, v1228⟩,
  ⟨10386662494, 10386662496, v1240, v1240⟩,
  ⟨10387891025, 10387891027, v1265, v1265⟩,
  ⟨10388697917, 10388697919, v1282, v1282⟩]
def setOfPairs7 : List Pair := [
  ⟨10389922407, 10389922409, v1307, v1307⟩,
  ⟨10390624859, 10390624861, v1321, v1321⟩,
  ⟨10391754582, 10391754584, v1344, v1344⟩,
  ⟨10392102690, 10392102692, v1351, v1351⟩,
  ⟨10393309131, 10393309133, v1376, v1376⟩,
  ⟨10394259650, 10394259652, v1395, v1395⟩,
  ⟨10395308475, 10395308477, v1416, v1416⟩,
  ⟨10395804158, 10395804160, v1426, v1426⟩,
  ⟨10396267776, 10396267778, v1436, v1436⟩,
  ⟨10397256172, 10397256174, v1456, v1456⟩]
def setOfPairs8 : List Pair := [
  ⟨10398799403, 10398799405, v1487, v1487⟩,
  ⟨10399921923, 10399921925, v1510, v1510⟩,
  ⟨10400517033, 10400517035, v1522, v1522⟩,
  ⟨10401481579, 10401481581, v1542, v1542⟩,
  ⟨10402268824, 10402268826, v1558, v1558⟩,
  ⟨10403177844, 10403177846, v1576, v1576⟩,
  ⟨10403672783, 10403672785, v1586, v1586⟩,
  ⟨10404552003, 10404552005, v1604, v1604⟩,
  ⟨10405942326, 10405942328, v1633, v1633⟩,
  ⟨10406522326, 10406522328, v1644, v1644⟩]
def setOfPairs9 : List Pair := [
  ⟨10407403104, 10407403106, v1662, v1662⟩,
  ⟨10408598502, 10408598504, v1687, v1687⟩,
  ⟨10409372742, 10409372744, v1702, v1702⟩,
  ⟨10410120323, 10410120325, v1718, v1718⟩,
  ⟨10411775622, 10411775624, v1751, v1751⟩,
  ⟨10412109565, 10412109567, v1758, v1758⟩,
  ⟨10412806596, 10412806598, v1772, v1772⟩,
  ⟨10413676746, 10413676748, v1790, v1790⟩,
  ⟨10414739036, 10414739038, v1812, v1812⟩,
  ⟨10415139407, 10415139409, v1820, v1820⟩]
def setOfPairs10 : List Pair := [
  ⟨10416372007, 10416372009, v1845, v1845⟩,
  ⟨10417106752, 10417106754, v1860, v1860⟩,
  ⟨10418962788, 10418962790, v1898, v1898⟩,
  ⟨10419489852, 10419489854, v1908, v1908⟩,
  ⟨10420093013, 10420093015, v1921, v1921⟩,
  ⟨10420842965, 10420842967, v1936, v1936⟩,
  ⟨10421675464, 10421675466, v1953, v1953⟩]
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

def raw : List (Nat × Nat) := [(10326967421,10326967423),
  (10328011897,10328011899),
  (10328831075,10328831077),
  (10329698457,10329698459),
  (10330176441,10330176443),
  (10331149813,10331149815),
  (10332287826,10332287828),
  (10333764508,10333764510),
  (10334797967,10334797969),
  (10334950717,10334950719),
  (10335719443,10335719445),
  (10337034783,10337034785),
  (10337630199,10337630201),
  (10338310458,10338310460),
  (10339337062,10339337064),
  (10340389109,10340389111),
  (10341453935,10341453937),
  (10342608910,10342608912),
  (10342837350,10342837352),
  (10343981859,10343981861),
  (10345378735,10345378737),
  (10345791113,10345791115),
  (10346765195,10346765197),
  (10347635752,10347635754),
  (10348097342,10348097344),
  (10349248908,10349248910),
  (10349793517,10349793519),
  (10351542925,10351542927),
  (10352128075,10352128077),
  (10353432037,10353432039),
  (10353979117,10353979119),
  (10354917631,10354917633),
  (10355318147,10355318149),
  (10356238861,10356238863),
  (10357605823,10357605825),
  (10358520306,10358520308),
  (10358920821,10358920823),
  (10359809759,10359809761),
  (10361086788,10361086790),
  (10362229584,10362229586),
  (10362900405,10362900407),
  (10363756136,10363756138),
  (10364986043,10364986045),
  (10365611262,10365611264),
  (10366045345,10366045347),
  (10367195110,10367195112),
  (10367790605,10367790607),
  (10368698608,10368698610),
  (10370546147,10370546149),
  (10370896388,10370896390),
  (10372124376,10372124378),
  (10372532440,10372532442),
  (10373439633,10373439635),
  (10374573342,10374573344),
  (10375421648,10375421650),
  (10376285896,10376285898),
  (10376732568,10376732570),
  (10378058073,10378058075),
  (10378997094,10378997096),
  (10379230398,10379230400),
  (10381033772,10381033774),
  (10382020328,10382020330),
  (10382817063,10382817065),
  (10383434168,10383434170),
  (10384212354,10384212356),
  (10384878011,10384878013),
  (10386032830,10386032832),
  (10386662494,10386662496),
  (10387891025,10387891027),
  (10388697917,10388697919),
  (10389922407,10389922409),
  (10390624859,10390624861),
  (10391754582,10391754584),
  (10392102690,10392102692),
  (10393309131,10393309133),
  (10394259650,10394259652),
  (10395308475,10395308477),
  (10395804158,10395804160),
  (10396267776,10396267778),
  (10397256172,10397256174),
  (10398799403,10398799405),
  (10399921923,10399921925),
  (10400517033,10400517035),
  (10401481579,10401481581),
  (10402268824,10402268826),
  (10403177844,10403177846),
  (10403672783,10403672785),
  (10404552003,10404552005),
  (10405942326,10405942328),
  (10406522326,10406522328),
  (10407403104,10407403106),
  (10408598502,10408598504),
  (10409372742,10409372744),
  (10410120323,10410120325),
  (10411775622,10411775624),
  (10412109565,10412109567),
  (10412806596,10412806598),
  (10413676746,10413676748),
  (10414739036,10414739038),
  (10415139407,10415139409),
  (10416372007,10416372009),
  (10417106752,10417106754),
  (10418962788,10418962790),
  (10419489852,10419489854),
  (10420093013,10420093015),
  (10420842965,10420842967),
  (10421675464,10421675466)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G9848.ClosedWindow
