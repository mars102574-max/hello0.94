import Psi094.EM.G8652.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G8652.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G8652.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G8652 Generated.Psi094.EM.G8652.Core Generated.Psi094.EM.G8652.Phase3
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
open Generated.Psi094.EM.G8652.Stencil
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
  ⟨9073182935, 9073182937, v32, v32⟩,
  ⟨9074144524, 9074144526, v52, v52⟩,
  ⟨9074902144, 9074902146, v67, v67⟩,
  ⟨9076104127, 9076104129, v92, v92⟩,
  ⟨9076550097, 9076550099, v101, v101⟩,
  ⟨9077877689, 9077877691, v128, v128⟩,
  ⟨9078803904, 9078803906, v147, v147⟩,
  ⟨9079688227, 9079688229, v165, v165⟩,
  ⟨9081155484, 9081155486, v194, v194⟩,
  ⟨9081606619, 9081606621, v204, v204⟩]
def setOfPairs1 : List Pair := [
  ⟨9082208705, 9082208707, v216, v216⟩,
  ⟨9082960415, 9082960417, v231, v231⟩,
  ⟨9083982577, 9083982579, v252, v252⟩,
  ⟨9084933981, 9084933983, v271, v271⟩,
  ⟨9085841076, 9085841078, v290, v290⟩,
  ⟨9086968315, 9086968317, v313, v313⟩,
  ⟨9088251497, 9088251499, v339, v339⟩,
  ⟨9089168195, 9089168197, v357, v357⟩,
  ⟨9089450542, 9089450544, v363, v363⟩,
  ⟨9090438270, 9090438272, v383, v383⟩]
def setOfPairs2 : List Pair := [
  ⟨9091398705, 9091398707, v403, v403⟩,
  ⟨9092872669, 9092872671, v433, v433⟩,
  ⟨9093062423, 9093062425, v437, v437⟩,
  ⟨9094065612, 9094065614, v457, v457⟩,
  ⟨9094849107, 9094849109, v473, v473⟩,
  ⟨9095714388, 9095714390, v491, v491⟩,
  ⟨9097021876, 9097021878, v517, v517⟩,
  ⟨9098414554, 9098414556, v546, v546⟩,
  ⟨9099038548, 9099038550, v558, v558⟩,
  ⟨9099529678, 9099529680, v568, v568⟩]
def setOfPairs3 : List Pair := [
  ⟨9100896530, 9100896532, v596, v596⟩,
  ⟨9101376127, 9101376129, v606, v606⟩,
  ⟨9102252101, 9102252103, v624, v624⟩,
  ⟨9102857970, 9102857972, v636, v636⟩,
  ⟨9104141441, 9104141443, v662, v662⟩,
  ⟨9105310978, 9105310980, v686, v686⟩,
  ⟨9106195887, 9106195889, v704, v704⟩,
  ⟨9107053033, 9107053035, v721, v721⟩,
  ⟨9107712255, 9107712257, v735, v735⟩,
  ⟨9109178625, 9109178627, v765, v765⟩]
def setOfPairs4 : List Pair := [
  ⟨9109794836, 9109794838, v777, v777⟩,
  ⟨9110530615, 9110530617, v792, v792⟩,
  ⟨9111654980, 9111654982, v815, v815⟩,
  ⟨9112507978, 9112507980, v832, v832⟩,
  ⟨9112820433, 9112820435, v839, v839⟩,
  ⟨9114145234, 9114145236, v866, v866⟩,
  ⟨9114771183, 9114771185, v878, v878⟩,
  ⟨9116559252, 9116559254, v915, v915⟩,
  ⟨9117265862, 9117265864, v929, v929⟩,
  ⟨9118317378, 9118317380, v950, v950⟩]
def setOfPairs5 : List Pair := [
  ⟨9118687758, 9118687760, v958, v958⟩,
  ⟨9119818329, 9119818331, v981, v981⟩,
  ⟨9120105612, 9120105614, v987, v987⟩,
  ⟨9121658274, 9121658276, v1018, v1018⟩,
  ⟨9122544537, 9122544539, v1036, v1036⟩,
  ⟨9123237746, 9123237748, v1051, v1051⟩,
  ⟨9123828761, 9123828763, v1063, v1063⟩,
  ⟨9125551673, 9125551675, v1098, v1098⟩,
  ⟨9126194289, 9126194291, v1111, v1111⟩,
  ⟨9126888689, 9126888691, v1125, v1125⟩]
def setOfPairs6 : List Pair := [
  ⟨9128188376, 9128188378, v1151, v1151⟩,
  ⟨9129064818, 9129064820, v1169, v1169⟩,
  ⟨9129956722, 9129956724, v1187, v1187⟩,
  ⟨9130577795, 9130577797, v1200, v1200⟩,
  ⟨9131119211, 9131119213, v1211, v1211⟩,
  ⟨9132215834, 9132215836, v1233, v1233⟩,
  ⟨9133043865, 9133043867, v1250, v1250⟩,
  ⟨9134617703, 9134617705, v1282, v1282⟩,
  ⟨9135482888, 9135482890, v1300, v1300⟩,
  ⟨9136228763, 9136228765, v1315, v1315⟩]
def setOfPairs7 : List Pair := [
  ⟨9137323721, 9137323723, v1337, v1337⟩,
  ⟨9137675569, 9137675571, v1344, v1344⟩,
  ⟨9138954074, 9138954076, v1370, v1370⟩,
  ⟨9139762156, 9139762158, v1387, v1387⟩,
  ⟨9140440677, 9140440679, v1401, v1401⟩,
  ⟨9141632214, 9141632216, v1425, v1425⟩,
  ⟨9142628778, 9142628780, v1445, v1445⟩,
  ⟨9142935280, 9142935282, v1451, v1451⟩,
  ⟨9144052369, 9144052371, v1474, v1474⟩,
  ⟨9145653596, 9145653598, v1507, v1507⟩]
def setOfPairs8 : List Pair := [
  ⟨9146472302, 9146472304, v1523, v1523⟩,
  ⟨9147356647, 9147356649, v1541, v1541⟩,
  ⟨9147890477, 9147890479, v1552, v1552⟩,
  ⟨9148678459, 9148678461, v1568, v1568⟩,
  ⟨9149828836, 9149828838, v1592, v1592⟩,
  ⟨9150437095, 9150437097, v1604, v1604⟩,
  ⟨9151188852, 9151188854, v1619, v1619⟩,
  ⟨9152494358, 9152494360, v1646, v1646⟩,
  ⟨9153678416, 9153678418, v1670, v1670⟩,
  ⟨9154407057, 9154407059, v1685, v1685⟩]
def setOfPairs9 : List Pair := [
  ⟨9155614948, 9155614950, v1709, v1709⟩,
  ⟨9156039595, 9156039597, v1718, v1718⟩,
  ⟨9156819290, 9156819292, v1734, v1734⟩,
  ⟨9158348135, 9158348137, v1765, v1765⟩,
  ⟨9158971593, 9158971595, v1778, v1778⟩,
  ⟨9159746084, 9159746086, v1793, v1793⟩,
  ⟨9160443917, 9160443919, v1808, v1808⟩,
  ⟨9161164884, 9161164886, v1822, v1822⟩,
  ⟨9162338178, 9162338180, v1846, v1846⟩,
  ⟨9163914092, 9163914094, v1878, v1878⟩]
def setOfPairs10 : List Pair := [
  ⟨9164255200, 9164255202, v1885, v1885⟩,
  ⟨9165720775, 9165720777, v1915, v1915⟩,
  ⟨9166319334, 9166319336, v1927, v1927⟩,
  ⟨9167202429, 9167202431, v1945, v1945⟩,
  ⟨9167696945, 9167696947, v1955, v1955⟩,
  ⟨9168485402, 9168485404, v1971, v1971⟩]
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

def raw : List (Nat × Nat) := [(9073182935,9073182937),
  (9074144524,9074144526),
  (9074902144,9074902146),
  (9076104127,9076104129),
  (9076550097,9076550099),
  (9077877689,9077877691),
  (9078803904,9078803906),
  (9079688227,9079688229),
  (9081155484,9081155486),
  (9081606619,9081606621),
  (9082208705,9082208707),
  (9082960415,9082960417),
  (9083982577,9083982579),
  (9084933981,9084933983),
  (9085841076,9085841078),
  (9086968315,9086968317),
  (9088251497,9088251499),
  (9089168195,9089168197),
  (9089450542,9089450544),
  (9090438270,9090438272),
  (9091398705,9091398707),
  (9092872669,9092872671),
  (9093062423,9093062425),
  (9094065612,9094065614),
  (9094849107,9094849109),
  (9095714388,9095714390),
  (9097021876,9097021878),
  (9098414554,9098414556),
  (9099038548,9099038550),
  (9099529678,9099529680),
  (9100896530,9100896532),
  (9101376127,9101376129),
  (9102252101,9102252103),
  (9102857970,9102857972),
  (9104141441,9104141443),
  (9105310978,9105310980),
  (9106195887,9106195889),
  (9107053033,9107053035),
  (9107712255,9107712257),
  (9109178625,9109178627),
  (9109794836,9109794838),
  (9110530615,9110530617),
  (9111654980,9111654982),
  (9112507978,9112507980),
  (9112820433,9112820435),
  (9114145234,9114145236),
  (9114771183,9114771185),
  (9116559252,9116559254),
  (9117265862,9117265864),
  (9118317378,9118317380),
  (9118687758,9118687760),
  (9119818329,9119818331),
  (9120105612,9120105614),
  (9121658274,9121658276),
  (9122544537,9122544539),
  (9123237746,9123237748),
  (9123828761,9123828763),
  (9125551673,9125551675),
  (9126194289,9126194291),
  (9126888689,9126888691),
  (9128188376,9128188378),
  (9129064818,9129064820),
  (9129956722,9129956724),
  (9130577795,9130577797),
  (9131119211,9131119213),
  (9132215834,9132215836),
  (9133043865,9133043867),
  (9134617703,9134617705),
  (9135482888,9135482890),
  (9136228763,9136228765),
  (9137323721,9137323723),
  (9137675569,9137675571),
  (9138954074,9138954076),
  (9139762156,9139762158),
  (9140440677,9140440679),
  (9141632214,9141632216),
  (9142628778,9142628780),
  (9142935280,9142935282),
  (9144052369,9144052371),
  (9145653596,9145653598),
  (9146472302,9146472304),
  (9147356647,9147356649),
  (9147890477,9147890479),
  (9148678459,9148678461),
  (9149828836,9149828838),
  (9150437095,9150437097),
  (9151188852,9151188854),
  (9152494358,9152494360),
  (9153678416,9153678418),
  (9154407057,9154407059),
  (9155614948,9155614950),
  (9156039595,9156039597),
  (9156819290,9156819292),
  (9158348135,9158348137),
  (9158971593,9158971595),
  (9159746084,9159746086),
  (9160443917,9160443919),
  (9161164884,9161164886),
  (9162338178,9162338180),
  (9163914092,9163914094),
  (9164255200,9164255202),
  (9165720775,9165720777),
  (9166319334,9166319336),
  (9167202429,9167202431),
  (9167696945,9167696947),
  (9168485402,9168485404)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G8652.ClosedWindow
