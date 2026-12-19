import Psi094.EM.G9756.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G9756.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G9756.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G9756 Generated.Psi094.EM.G9756.Core Generated.Psi094.EM.G9756.Phase3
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
open Generated.Psi094.EM.G9756.Stencil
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
  ⟨10230306024, 10230306026, v22, v22⟩,
  ⟨10231229604, 10231229606, v41, v41⟩,
  ⟨10232326996, 10232326998, v63, v63⟩,
  ⟨10232858845, 10232858847, v74, v74⟩,
  ⟨10233674199, 10233674201, v90, v90⟩,
  ⟨10234385809, 10234385811, v105, v105⟩,
  ⟨10235531167, 10235531169, v128, v128⟩,
  ⟨10236081019, 10236081021, v139, v139⟩,
  ⟨10237555873, 10237555875, v169, v169⟩,
  ⟨10238732638, 10238732640, v193, v193⟩]
def setOfPairs1 : List Pair := [
  ⟨10239657196, 10239657198, v212, v212⟩,
  ⟨10240181450, 10240181452, v223, v223⟩,
  ⟨10240643567, 10240643569, v232, v232⟩,
  ⟨10241745730, 10241745732, v255, v255⟩,
  ⟨10242667153, 10242667155, v273, v273⟩,
  ⟨10243897396, 10243897398, v298, v298⟩,
  ⟨10244549204, 10244549206, v312, v312⟩,
  ⟨10244900609, 10244900611, v319, v319⟩,
  ⟨10246550747, 10246550749, v352, v352⟩,
  ⟨10247370617, 10247370619, v369, v369⟩]
def setOfPairs2 : List Pair := [
  ⟨10248031397, 10248031399, v383, v383⟩,
  ⟨10249519619, 10249519621, v413, v413⟩,
  ⟨10249922971, 10249922973, v421, v421⟩,
  ⟨10251142727, 10251142729, v446, v446⟩,
  ⟨10251644836, 10251644838, v456, v456⟩,
  ⟨10252653878, 10252653880, v477, v477⟩,
  ⟨10253132162, 10253132164, v486, v486⟩,
  ⟨10253899674, 10253899676, v502, v502⟩,
  ⟨10255401829, 10255401831, v533, v533⟩,
  ⟨10256524228, 10256524230, v555, v555⟩]
def setOfPairs3 : List Pair := [
  ⟨10257574684, 10257574686, v577, v577⟩,
  ⟨10257810918, 10257810920, v582, v582⟩,
  ⟨10258976639, 10258976641, v605, v605⟩,
  ⟨10259981325, 10259981327, v626, v626⟩,
  ⟨10260715732, 10260715734, v641, v641⟩,
  ⟨10261259913, 10261259915, v652, v652⟩,
  ⟨10262703683, 10262703685, v681, v681⟩,
  ⟨10263413114, 10263413116, v696, v696⟩,
  ⟨10263962854, 10263962856, v707, v707⟩,
  ⟨10264932379, 10264932381, v726, v726⟩]
def setOfPairs4 : List Pair := [
  ⟨10265941124, 10265941126, v747, v747⟩,
  ⟨10267638785, 10267638787, v781, v781⟩,
  ⟨10267914905, 10267914907, v787, v787⟩,
  ⟨10269281483, 10269281485, v815, v815⟩,
  ⟨10269383845, 10269383847, v817, v817⟩,
  ⟨10270551364, 10270551366, v841, v841⟩,
  ⟨10271242354, 10271242356, v855, v855⟩,
  ⟨10272062109, 10272062111, v871, v871⟩,
  ⟨10273206330, 10273206332, v895, v895⟩,
  ⟨10273983499, 10273983501, v911, v911⟩]
def setOfPairs5 : List Pair := [
  ⟨10275097088, 10275097090, v933, v933⟩,
  ⟨10276410451, 10276410453, v960, v960⟩,
  ⟨10276917021, 10276917023, v970, v970⟩,
  ⟨10277646602, 10277646604, v985, v985⟩,
  ⟨10278401178, 10278401180, v1000, v1000⟩,
  ⟨10280011273, 10280011275, v1033, v1033⟩,
  ⟨10280594976, 10280594978, v1045, v1045⟩,
  ⟨10281047566, 10281047568, v1054, v1054⟩,
  ⟨10281992523, 10281992525, v1074, v1074⟩,
  ⟨10282727447, 10282727449, v1088, v1088⟩]
def setOfPairs6 : List Pair := [
  ⟨10283820272, 10283820274, v1111, v1111⟩,
  ⟨10285040980, 10285040982, v1136, v1136⟩,
  ⟨10286177089, 10286177091, v1159, v1159⟩,
  ⟨10286836562, 10286836564, v1172, v1172⟩,
  ⟨10287917938, 10287917940, v1194, v1194⟩,
  ⟨10288655174, 10288655176, v1209, v1209⟩,
  ⟨10288909756, 10288909758, v1214, v1214⟩,
  ⟨10290189014, 10290189016, v1240, v1240⟩,
  ⟨10291031581, 10291031583, v1257, v1257⟩,
  ⟨10291925912, 10291925914, v1276, v1276⟩]
def setOfPairs7 : List Pair := [
  ⟨10293116377, 10293116379, v1300, v1300⟩,
  ⟨10293805177, 10293805179, v1314, v1314⟩,
  ⟨10294568750, 10294568752, v1329, v1329⟩,
  ⟨10295878720, 10295878722, v1356, v1356⟩,
  ⟨10296705111, 10296705113, v1373, v1373⟩,
  ⟨10297700106, 10297700108, v1393, v1393⟩,
  ⟨10298483605, 10298483607, v1409, v1409⟩,
  ⟨10299011581, 10299011583, v1420, v1420⟩,
  ⟨10300243900, 10300243902, v1445, v1445⟩,
  ⟨10300899087, 10300899089, v1458, v1458⟩]
def setOfPairs8 : List Pair := [
  ⟨10301520316, 10301520318, v1471, v1471⟩,
  ⟨10302294924, 10302294926, v1487, v1487⟩,
  ⟨10304300457, 10304300459, v1527, v1527⟩,
  ⟨10304930795, 10304930797, v1540, v1540⟩,
  ⟨10305568246, 10305568248, v1553, v1553⟩,
  ⟨10306425493, 10306425495, v1571, v1571⟩,
  ⟨10307432321, 10307432323, v1591, v1591⟩,
  ⟨10307824938, 10307824940, v1599, v1599⟩,
  ⟨10309348023, 10309348025, v1630, v1630⟩,
  ⟨10309848375, 10309848377, v1640, v1640⟩]
def setOfPairs9 : List Pair := [
  ⟨10310794287, 10310794289, v1659, v1659⟩,
  ⟨10311589796, 10311589798, v1676, v1676⟩,
  ⟨10312399731, 10312399733, v1692, v1692⟩,
  ⟨10313911668, 10313911670, v1723, v1723⟩,
  ⟨10314303045, 10314303047, v1731, v1731⟩,
  ⟨10315635521, 10315635523, v1758, v1758⟩,
  ⟨10316552413, 10316552415, v1777, v1777⟩,
  ⟨10317395771, 10317395773, v1794, v1794⟩,
  ⟨10318027947, 10318027949, v1807, v1807⟩,
  ⟨10318752744, 10318752746, v1821, v1821⟩]
def setOfPairs10 : List Pair := [
  ⟨10319210023, 10319210025, v1831, v1831⟩,
  ⟨10320778797, 10320778799, v1863, v1863⟩,
  ⟨10321580553, 10321580555, v1879, v1879⟩,
  ⟨10322464226, 10322464228, v1897, v1897⟩,
  ⟨10323770196, 10323770198, v1923, v1923⟩,
  ⟨10324524685, 10324524687, v1939, v1939⟩,
  ⟨10325206017, 10325206019, v1953, v1953⟩,
  ⟨10326062149, 10326062151, v1970, v1970⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107]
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

def raw : List (Nat × Nat) := [(10230306024,10230306026),
  (10231229604,10231229606),
  (10232326996,10232326998),
  (10232858845,10232858847),
  (10233674199,10233674201),
  (10234385809,10234385811),
  (10235531167,10235531169),
  (10236081019,10236081021),
  (10237555873,10237555875),
  (10238732638,10238732640),
  (10239657196,10239657198),
  (10240181450,10240181452),
  (10240643567,10240643569),
  (10241745730,10241745732),
  (10242667153,10242667155),
  (10243897396,10243897398),
  (10244549204,10244549206),
  (10244900609,10244900611),
  (10246550747,10246550749),
  (10247370617,10247370619),
  (10248031397,10248031399),
  (10249519619,10249519621),
  (10249922971,10249922973),
  (10251142727,10251142729),
  (10251644836,10251644838),
  (10252653878,10252653880),
  (10253132162,10253132164),
  (10253899674,10253899676),
  (10255401829,10255401831),
  (10256524228,10256524230),
  (10257574684,10257574686),
  (10257810918,10257810920),
  (10258976639,10258976641),
  (10259981325,10259981327),
  (10260715732,10260715734),
  (10261259913,10261259915),
  (10262703683,10262703685),
  (10263413114,10263413116),
  (10263962854,10263962856),
  (10264932379,10264932381),
  (10265941124,10265941126),
  (10267638785,10267638787),
  (10267914905,10267914907),
  (10269281483,10269281485),
  (10269383845,10269383847),
  (10270551364,10270551366),
  (10271242354,10271242356),
  (10272062109,10272062111),
  (10273206330,10273206332),
  (10273983499,10273983501),
  (10275097088,10275097090),
  (10276410451,10276410453),
  (10276917021,10276917023),
  (10277646602,10277646604),
  (10278401178,10278401180),
  (10280011273,10280011275),
  (10280594976,10280594978),
  (10281047566,10281047568),
  (10281992523,10281992525),
  (10282727447,10282727449),
  (10283820272,10283820274),
  (10285040980,10285040982),
  (10286177089,10286177091),
  (10286836562,10286836564),
  (10287917938,10287917940),
  (10288655174,10288655176),
  (10288909756,10288909758),
  (10290189014,10290189016),
  (10291031581,10291031583),
  (10291925912,10291925914),
  (10293116377,10293116379),
  (10293805177,10293805179),
  (10294568750,10294568752),
  (10295878720,10295878722),
  (10296705111,10296705113),
  (10297700106,10297700108),
  (10298483605,10298483607),
  (10299011581,10299011583),
  (10300243900,10300243902),
  (10300899087,10300899089),
  (10301520316,10301520318),
  (10302294924,10302294926),
  (10304300457,10304300459),
  (10304930795,10304930797),
  (10305568246,10305568248),
  (10306425493,10306425495),
  (10307432321,10307432323),
  (10307824938,10307824940),
  (10309348023,10309348025),
  (10309848375,10309848377),
  (10310794287,10310794289),
  (10311589796,10311589798),
  (10312399731,10312399733),
  (10313911668,10313911670),
  (10314303045,10314303047),
  (10315635521,10315635523),
  (10316552413,10316552415),
  (10317395771,10317395773),
  (10318027947,10318027949),
  (10318752744,10318752746),
  (10319210023,10319210025),
  (10320778797,10320778799),
  (10321580553,10321580555),
  (10322464226,10322464228),
  (10323770196,10323770198),
  (10324524685,10324524687),
  (10325206017,10325206019),
  (10326062149,10326062151)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G9756.ClosedWindow
