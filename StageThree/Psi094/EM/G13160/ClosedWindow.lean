import Psi094.EM.G13160.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G13160.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G13160.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G13160 Generated.Psi094.EM.G13160.Core Generated.Psi094.EM.G13160.Phase3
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


def anc := _root_.Psi094.Tail.anchor 0 16
open Generated.Psi094.EM.G13160.Stencil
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
  ⟨13799699645, 13799699647, v23, v23⟩,
  ⟨13800429787, 13800429789, v38, v38⟩,
  ⟨13801810381, 13801810383, v66, v66⟩,
  ⟨13802430112, 13802430114, v78, v78⟩,
  ⟨13802780045, 13802780047, v85, v85⟩,
  ⟨13804251432, 13804251434, v115, v115⟩,
  ⟨13805136662, 13805136664, v133, v133⟩,
  ⟨13805585614, 13805585616, v143, v143⟩,
  ⟨13806653095, 13806653097, v164, v164⟩,
  ⟨13807394604, 13807394606, v179, v179⟩]
def setOfPairs1 : List Pair := [
  ⟨13808232421, 13808232423, v196, v196⟩,
  ⟨13809051602, 13809051604, v213, v213⟩,
  ⟨13809518684, 13809518686, v223, v223⟩,
  ⟨13810684017, 13810684019, v246, v246⟩,
  ⟨13812354441, 13812354443, v280, v280⟩,
  ⟨13812852792, 13812852794, v290, v290⟩,
  ⟨13813656554, 13813656556, v307, v307⟩,
  ⟨13814379720, 13814379722, v321, v321⟩,
  ⟨13815058075, 13815058077, v335, v335⟩,
  ⟨13815977448, 13815977450, v354, v354⟩]
def setOfPairs2 : List Pair := [
  ⟨13816587197, 13816587199, v366, v366⟩,
  ⟨13818048463, 13818048465, v396, v396⟩,
  ⟨13818571016, 13818571018, v407, v407⟩,
  ⟨13819045308, 13819045310, v416, v416⟩,
  ⟨13820464815, 13820464817, v445, v445⟩,
  ⟨13821417306, 13821417308, v465, v465⟩,
  ⟨13822237921, 13822237923, v481, v481⟩,
  ⟨13822789956, 13822789958, v493, v493⟩,
  ⟨13824005526, 13824005528, v517, v517⟩,
  ⟨13825172055, 13825172057, v541, v541⟩]
def setOfPairs3 : List Pair := [
  ⟨13825447080, 13825447082, v547, v547⟩,
  ⟨13826261969, 13826261971, v563, v563⟩,
  ⟨13826906330, 13826906332, v576, v576⟩,
  ⟨13827699861, 13827699863, v592, v592⟩,
  ⟨13828832379, 13828832381, v615, v615⟩,
  ⟨13830090985, 13830090987, v641, v641⟩,
  ⟨13830808443, 13830808445, v656, v656⟩,
  ⟨13831930622, 13831930624, v679, v679⟩,
  ⟨13832470442, 13832470444, v689, v689⟩,
  ⟨13833565220, 13833565222, v712, v712⟩]
def setOfPairs4 : List Pair := [
  ⟨13833670458, 13833670460, v714, v714⟩,
  ⟨13835209651, 13835209653, v745, v745⟩,
  ⟨13835681489, 13835681491, v755, v755⟩,
  ⟨13836612236, 13836612238, v774, v774⟩,
  ⟨13837853700, 13837853702, v799, v799⟩,
  ⟨13838071818, 13838071820, v803, v803⟩,
  ⟨13839069222, 13839069224, v824, v824⟩,
  ⟨13840085265, 13840085267, v844, v844⟩,
  ⟨13841436242, 13841436244, v872, v872⟩,
  ⟨13842263513, 13842263515, v889, v889⟩]
def setOfPairs5 : List Pair := [
  ⟨13842932338, 13842932340, v902, v902⟩,
  ⟨13843609214, 13843609216, v916, v916⟩,
  ⟨13844215748, 13844215750, v928, v928⟩,
  ⟨13845409635, 13845409637, v953, v953⟩,
  ⟨13846240360, 13846240362, v970, v970⟩,
  ⟨13846387439, 13846387441, v973, v973⟩,
  ⟨13847760466, 13847760468, v1001, v1001⟩,
  ⟨13849304135, 13849304137, v1032, v1032⟩,
  ⟨13849597778, 13849597780, v1038, v1038⟩,
  ⟨13850731737, 13850731739, v1061, v1061⟩]
def setOfPairs6 : List Pair := [
  ⟨13851522499, 13851522501, v1077, v1077⟩,
  ⟨13851881225, 13851881227, v1084, v1084⟩,
  ⟨13853319392, 13853319394, v1114, v1114⟩,
  ⟨13854060308, 13854060310, v1129, v1129⟩,
  ⟨13854859373, 13854859375, v1145, v1145⟩,
  ⟨13855538046, 13855538048, v1159, v1159⟩,
  ⟨13856402742, 13856402744, v1176, v1176⟩,
  ⟨13856862655, 13856862657, v1186, v1186⟩,
  ⟨13858249758, 13858249760, v1214, v1214⟩,
  ⟨13859298418, 13859298420, v1235, v1235⟩]
def setOfPairs7 : List Pair := [
  ⟨13860326885, 13860326887, v1256, v1256⟩,
  ⟨13860876154, 13860876156, v1267, v1267⟩,
  ⟨13862204011, 13862204013, v1294, v1294⟩,
  ⟨13862526913, 13862526915, v1301, v1301⟩,
  ⟨13863337948, 13863337950, v1317, v1317⟩,
  ⟨13863687380, 13863687382, v1325, v1325⟩,
  ⟨13865132474, 13865132476, v1354, v1354⟩,
  ⟨13866046509, 13866046511, v1373, v1373⟩,
  ⟨13866914702, 13866914704, v1390, v1390⟩,
  ⟨13867424403, 13867424405, v1401, v1401⟩]
def setOfPairs8 : List Pair := [
  ⟨13868824811, 13868824813, v1429, v1429⟩,
  ⟨13869556996, 13869556998, v1444, v1444⟩,
  ⟨13870323289, 13870323291, v1460, v1460⟩,
  ⟨13871373516, 13871373518, v1481, v1481⟩,
  ⟨13872095066, 13872095068, v1496, v1496⟩,
  ⟨13872958367, 13872958369, v1513, v1513⟩,
  ⟨13873926959, 13873926961, v1533, v1533⟩,
  ⟨13874309470, 13874309472, v1541, v1541⟩,
  ⟨13875198218, 13875198220, v1559, v1559⟩,
  ⟨13876047541, 13876047543, v1576, v1576⟩]
def setOfPairs9 : List Pair := [
  ⟨13876891670, 13876891672, v1593, v1593⟩,
  ⟨13878797108, 13878797110, v1632, v1632⟩,
  ⟨13879155020, 13879155022, v1639, v1639⟩,
  ⟨13879990721, 13879990723, v1656, v1656⟩,
  ⟨13880319982, 13880319984, v1663, v1663⟩,
  ⟨13881619760, 13881619762, v1689, v1689⟩,
  ⟨13882225930, 13882225932, v1702, v1702⟩,
  ⟨13883258989, 13883258991, v1723, v1723⟩,
  ⟨13884006335, 13884006337, v1738, v1738⟩,
  ⟨13884746604, 13884746606, v1753, v1753⟩]
def setOfPairs10 : List Pair := [
  ⟨13885673884, 13885673886, v1772, v1772⟩,
  ⟨13886760852, 13886760854, v1794, v1794⟩,
  ⟨13887501138, 13887501140, v1809, v1809⟩,
  ⟨13888218524, 13888218526, v1824, v1824⟩,
  ⟨13889726648, 13889726650, v1854, v1854⟩,
  ⟨13890361919, 13890361921, v1867, v1867⟩,
  ⟨13891018888, 13891018890, v1881, v1881⟩,
  ⟨13891887622, 13891887624, v1898, v1898⟩,
  ⟨13892657928, 13892657930, v1914, v1914⟩,
  ⟨13893133242, 13893133244, v1924, v1924⟩]
def setOfPairs11 : List Pair := [
  ⟨13894095667, 13894095669, v1943, v1943⟩,
  ⟨13895178603, 13895178605, v1965, v1965⟩]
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

def raw : List (Nat × Nat) := [(13799699645,13799699647),
  (13800429787,13800429789),
  (13801810381,13801810383),
  (13802430112,13802430114),
  (13802780045,13802780047),
  (13804251432,13804251434),
  (13805136662,13805136664),
  (13805585614,13805585616),
  (13806653095,13806653097),
  (13807394604,13807394606),
  (13808232421,13808232423),
  (13809051602,13809051604),
  (13809518684,13809518686),
  (13810684017,13810684019),
  (13812354441,13812354443),
  (13812852792,13812852794),
  (13813656554,13813656556),
  (13814379720,13814379722),
  (13815058075,13815058077),
  (13815977448,13815977450),
  (13816587197,13816587199),
  (13818048463,13818048465),
  (13818571016,13818571018),
  (13819045308,13819045310),
  (13820464815,13820464817),
  (13821417306,13821417308),
  (13822237921,13822237923),
  (13822789956,13822789958),
  (13824005526,13824005528),
  (13825172055,13825172057),
  (13825447080,13825447082),
  (13826261969,13826261971),
  (13826906330,13826906332),
  (13827699861,13827699863),
  (13828832379,13828832381),
  (13830090985,13830090987),
  (13830808443,13830808445),
  (13831930622,13831930624),
  (13832470442,13832470444),
  (13833565220,13833565222),
  (13833670458,13833670460),
  (13835209651,13835209653),
  (13835681489,13835681491),
  (13836612236,13836612238),
  (13837853700,13837853702),
  (13838071818,13838071820),
  (13839069222,13839069224),
  (13840085265,13840085267),
  (13841436242,13841436244),
  (13842263513,13842263515),
  (13842932338,13842932340),
  (13843609214,13843609216),
  (13844215748,13844215750),
  (13845409635,13845409637),
  (13846240360,13846240362),
  (13846387439,13846387441),
  (13847760466,13847760468),
  (13849304135,13849304137),
  (13849597778,13849597780),
  (13850731737,13850731739),
  (13851522499,13851522501),
  (13851881225,13851881227),
  (13853319392,13853319394),
  (13854060308,13854060310),
  (13854859373,13854859375),
  (13855538046,13855538048),
  (13856402742,13856402744),
  (13856862655,13856862657),
  (13858249758,13858249760),
  (13859298418,13859298420),
  (13860326885,13860326887),
  (13860876154,13860876156),
  (13862204011,13862204013),
  (13862526913,13862526915),
  (13863337948,13863337950),
  (13863687380,13863687382),
  (13865132474,13865132476),
  (13866046509,13866046511),
  (13866914702,13866914704),
  (13867424403,13867424405),
  (13868824811,13868824813),
  (13869556996,13869556998),
  (13870323289,13870323291),
  (13871373516,13871373518),
  (13872095066,13872095068),
  (13872958367,13872958369),
  (13873926959,13873926961),
  (13874309470,13874309472),
  (13875198218,13875198220),
  (13876047541,13876047543),
  (13876891670,13876891672),
  (13878797108,13878797110),
  (13879155020,13879155022),
  (13879990721,13879990723),
  (13880319982,13880319984),
  (13881619760,13881619762),
  (13882225930,13882225932),
  (13883258989,13883258991),
  (13884006335,13884006337),
  (13884746604,13884746606),
  (13885673884,13885673886),
  (13886760852,13886760854),
  (13887501138,13887501140),
  (13888218524,13888218526),
  (13889726648,13889726650),
  (13890361919,13890361921),
  (13891018888,13891018890),
  (13891887622,13891887624),
  (13892657928,13892657930),
  (13893133242,13893133244),
  (13894095667,13894095669),
  (13895178603,13895178605)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G13160.ClosedWindow
