import Psi094.EM.G10032.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G10032.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G10032.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G10032 Generated.Psi094.EM.G10032.Core Generated.Psi094.EM.G10032.Phase3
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


def anc := _root_.Psi094.Tail.anchor 4 13
open Generated.Psi094.EM.G10032.Stencil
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
  ⟨10519329108, 10519329110, v14, v14⟩,
  ⟨10519885247, 10519885249, v25, v25⟩,
  ⟨10521305429, 10521305431, v54, v54⟩,
  ⟨10521791445, 10521791447, v64, v64⟩,
  ⟨10522832438, 10522832440, v85, v85⟩,
  ⟨10523883264, 10523883266, v107, v107⟩,
  ⟨10524768091, 10524768093, v125, v125⟩,
  ⟨10525800288, 10525800290, v146, v146⟩,
  ⟨10526749997, 10526749999, v165, v165⟩,
  ⟨10527269878, 10527269880, v176, v176⟩]
def setOfPairs1 : List Pair := [
  ⟨10528042393, 10528042395, v191, v191⟩,
  ⟨10528669473, 10528669475, v204, v204⟩,
  ⟨10529973742, 10529973744, v231, v231⟩,
  ⟨10530577064, 10530577066, v243, v243⟩,
  ⟨10532008572, 10532008574, v272, v272⟩,
  ⟨10532975073, 10532975075, v292, v292⟩,
  ⟨10533845343, 10533845345, v309, v309⟩,
  ⟨10534724992, 10534724994, v327, v327⟩,
  ⟨10535375557, 10535375559, v341, v341⟩,
  ⟨10535664289, 10535664291, v346, v346⟩]
def setOfPairs2 : List Pair := [
  ⟨10537550560, 10537550562, v385, v385⟩,
  ⟨10538111546, 10538111548, v396, v396⟩,
  ⟨10538698764, 10538698766, v408, v408⟩,
  ⟨10539603388, 10539603390, v427, v427⟩,
  ⟨10540457452, 10540457454, v444, v444⟩,
  ⟨10541677614, 10541677616, v469, v469⟩,
  ⟨10542755191, 10542755193, v491, v491⟩,
  ⟨10543644726, 10543644728, v509, v509⟩,
  ⟨10544631204, 10544631206, v529, v529⟩,
  ⟨10545127488, 10545127490, v539, v539⟩]
def setOfPairs3 : List Pair := [
  ⟨10546161138, 10546161140, v560, v560⟩,
  ⟨10546922518, 10546922520, v576, v576⟩,
  ⟨10547428782, 10547428784, v586, v586⟩,
  ⟨10548511795, 10548511797, v608, v608⟩,
  ⟨10549487551, 10549487553, v628, v628⟩,
  ⟨10551096258, 10551096260, v660, v660⟩,
  ⟨10551459778, 10551459780, v668, v668⟩,
  ⟨10552322822, 10552322824, v685, v685⟩,
  ⟨10553195070, 10553195072, v703, v703⟩,
  ⟨10554258701, 10554258703, v725, v725⟩]
def setOfPairs4 : List Pair := [
  ⟨10555328170, 10555328172, v747, v747⟩,
  ⟨10555714075, 10555714077, v754, v754⟩,
  ⟨10556681507, 10556681509, v774, v774⟩,
  ⟨10557796089, 10557796091, v797, v797⟩,
  ⟨10558377611, 10558377613, v809, v809⟩,
  ⟨10558984861, 10558984863, v821, v821⟩,
  ⟨10560313353, 10560313355, v848, v848⟩,
  ⟨10561630493, 10561630495, v875, v875⟩,
  ⟨10562808540, 10562808542, v899, v899⟩,
  ⟨10562986199, 10562986201, v902, v902⟩]
def setOfPairs5 : List Pair := [
  ⟨10563972920, 10563972922, v922, v922⟩,
  ⟨10564709250, 10564709252, v937, v937⟩,
  ⟨10565570199, 10565570201, v955, v955⟩,
  ⟨10566327484, 10566327486, v970, v970⟩,
  ⟨10567664830, 10567664832, v998, v998⟩,
  ⟨10568427065, 10568427067, v1013, v1013⟩,
  ⟨10568853213, 10568853215, v1022, v1022⟩,
  ⟨10570548029, 10570548031, v1056, v1056⟩,
  ⟨10571271359, 10571271361, v1071, v1071⟩,
  ⟨10571923366, 10571923368, v1084, v1084⟩]
def setOfPairs6 : List Pair := [
  ⟨10572798971, 10572798973, v1102, v1102⟩,
  ⟨10574275088, 10574275090, v1132, v1132⟩,
  ⟨10574566821, 10574566823, v1138, v1138⟩,
  ⟨10575691175, 10575691177, v1161, v1161⟩,
  ⟨10576251117, 10576251119, v1172, v1172⟩,
  ⟨10576659382, 10576659384, v1181, v1181⟩,
  ⟨10578019115, 10578019117, v1208, v1208⟩,
  ⟨10579367857, 10579367859, v1236, v1236⟩,
  ⟨10580193698, 10580193700, v1252, v1252⟩,
  ⟨10581211829, 10581211831, v1273, v1273⟩]
def setOfPairs7 : List Pair := [
  ⟨10582018378, 10582018380, v1290, v1290⟩,
  ⟨10582584215, 10582584217, v1301, v1301⟩,
  ⟨10583508819, 10583508821, v1320, v1320⟩,
  ⟨10584415447, 10584415449, v1338, v1338⟩,
  ⟨10585219570, 10585219572, v1355, v1355⟩,
  ⟨10586288426, 10586288428, v1376, v1376⟩,
  ⟨10587045661, 10587045663, v1392, v1392⟩,
  ⟨10587928498, 10587928500, v1410, v1410⟩,
  ⟨10588886436, 10588886438, v1429, v1429⟩,
  ⟨10589641714, 10589641716, v1445, v1445⟩]
def setOfPairs8 : List Pair := [
  ⟨10591343420, 10591343422, v1479, v1479⟩,
  ⟨10591726262, 10591726264, v1487, v1487⟩,
  ⟨10592769466, 10592769468, v1508, v1508⟩,
  ⟨10593245617, 10593245619, v1518, v1518⟩,
  ⟨10594056561, 10594056563, v1534, v1534⟩,
  ⟨10595231245, 10595231247, v1558, v1558⟩,
  ⟨10595848960, 10595848962, v1571, v1571⟩,
  ⟨10596433039, 10596433041, v1583, v1583⟩,
  ⟨10598008029, 10598008031, v1615, v1615⟩,
  ⟨10599297911, 10599297913, v1641, v1641⟩]
def setOfPairs9 : List Pair := [
  ⟨10599687321, 10599687323, v1649, v1649⟩,
  ⟨10600555908, 10600555910, v1667, v1667⟩,
  ⟨10601461505, 10601461507, v1685, v1685⟩,
  ⟨10602140535, 10602140537, v1699, v1699⟩,
  ⟨10603414692, 10603414694, v1725, v1725⟩,
  ⟨10604187095, 10604187097, v1741, v1741⟩,
  ⟨10605139349, 10605139351, v1760, v1760⟩,
  ⟨10605312504, 10605312506, v1763, v1763⟩,
  ⟨10606637147, 10606637149, v1790, v1790⟩,
  ⟨10607407921, 10607407923, v1806, v1806⟩]
def setOfPairs10 : List Pair := [
  ⟨10609021579, 10609021581, v1839, v1839⟩,
  ⟨10609675775, 10609675777, v1852, v1852⟩,
  ⟨10610320950, 10610320952, v1865, v1865⟩,
  ⟨10611860451, 10611860453, v1897, v1897⟩,
  ⟨10612086130, 10612086132, v1901, v1901⟩,
  ⟨10612717020, 10612717022, v1914, v1914⟩,
  ⟨10613489005, 10613489007, v1930, v1930⟩,
  ⟨10614669940, 10614669942, v1954, v1954⟩]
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

def raw : List (Nat × Nat) := [(10519329108,10519329110),
  (10519885247,10519885249),
  (10521305429,10521305431),
  (10521791445,10521791447),
  (10522832438,10522832440),
  (10523883264,10523883266),
  (10524768091,10524768093),
  (10525800288,10525800290),
  (10526749997,10526749999),
  (10527269878,10527269880),
  (10528042393,10528042395),
  (10528669473,10528669475),
  (10529973742,10529973744),
  (10530577064,10530577066),
  (10532008572,10532008574),
  (10532975073,10532975075),
  (10533845343,10533845345),
  (10534724992,10534724994),
  (10535375557,10535375559),
  (10535664289,10535664291),
  (10537550560,10537550562),
  (10538111546,10538111548),
  (10538698764,10538698766),
  (10539603388,10539603390),
  (10540457452,10540457454),
  (10541677614,10541677616),
  (10542755191,10542755193),
  (10543644726,10543644728),
  (10544631204,10544631206),
  (10545127488,10545127490),
  (10546161138,10546161140),
  (10546922518,10546922520),
  (10547428782,10547428784),
  (10548511795,10548511797),
  (10549487551,10549487553),
  (10551096258,10551096260),
  (10551459778,10551459780),
  (10552322822,10552322824),
  (10553195070,10553195072),
  (10554258701,10554258703),
  (10555328170,10555328172),
  (10555714075,10555714077),
  (10556681507,10556681509),
  (10557796089,10557796091),
  (10558377611,10558377613),
  (10558984861,10558984863),
  (10560313353,10560313355),
  (10561630493,10561630495),
  (10562808540,10562808542),
  (10562986199,10562986201),
  (10563972920,10563972922),
  (10564709250,10564709252),
  (10565570199,10565570201),
  (10566327484,10566327486),
  (10567664830,10567664832),
  (10568427065,10568427067),
  (10568853213,10568853215),
  (10570548029,10570548031),
  (10571271359,10571271361),
  (10571923366,10571923368),
  (10572798971,10572798973),
  (10574275088,10574275090),
  (10574566821,10574566823),
  (10575691175,10575691177),
  (10576251117,10576251119),
  (10576659382,10576659384),
  (10578019115,10578019117),
  (10579367857,10579367859),
  (10580193698,10580193700),
  (10581211829,10581211831),
  (10582018378,10582018380),
  (10582584215,10582584217),
  (10583508819,10583508821),
  (10584415447,10584415449),
  (10585219570,10585219572),
  (10586288426,10586288428),
  (10587045661,10587045663),
  (10587928498,10587928500),
  (10588886436,10588886438),
  (10589641714,10589641716),
  (10591343420,10591343422),
  (10591726262,10591726264),
  (10592769466,10592769468),
  (10593245617,10593245619),
  (10594056561,10594056563),
  (10595231245,10595231247),
  (10595848960,10595848962),
  (10596433039,10596433041),
  (10598008029,10598008031),
  (10599297911,10599297913),
  (10599687321,10599687323),
  (10600555908,10600555910),
  (10601461505,10601461507),
  (10602140535,10602140537),
  (10603414692,10603414694),
  (10604187095,10604187097),
  (10605139349,10605139351),
  (10605312504,10605312506),
  (10606637147,10606637149),
  (10607407921,10607407923),
  (10609021579,10609021581),
  (10609675775,10609675777),
  (10610320950,10610320952),
  (10611860451,10611860453),
  (10612086130,10612086132),
  (10612717020,10612717022),
  (10613489005,10613489007),
  (10614669940,10614669942)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G10032.ClosedWindow
