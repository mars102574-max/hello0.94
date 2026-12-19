import Psi094.EM.G12148.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G12148.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G12148.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G12148 Generated.Psi094.EM.G12148.Core Generated.Psi094.EM.G12148.Phase3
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


def anc := _root_.Psi094.Tail.anchor 22 2
open Generated.Psi094.EM.G12148.Stencil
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
  ⟨12738363677, 12738363679, v19, v19⟩,
  ⟨12739092418, 12739092420, v34, v34⟩,
  ⟨12739786795, 12739786797, v48, v48⟩,
  ⟨12740690742, 12740690744, v67, v67⟩,
  ⟨12741606863, 12741606865, v85, v85⟩,
  ⟨12742034594, 12742034596, v94, v94⟩,
  ⟨12742532797, 12742532799, v104, v104⟩,
  ⟨12744337412, 12744337414, v141, v141⟩,
  ⟨12744667979, 12744667981, v147, v147⟩,
  ⟨12745805306, 12745805308, v171, v171⟩]
def setOfPairs1 : List Pair := [
  ⟨12746557187, 12746557189, v186, v186⟩,
  ⟨12747617172, 12747617174, v207, v207⟩,
  ⟨12748660693, 12748660695, v229, v229⟩,
  ⟨12749317748, 12749317750, v242, v242⟩,
  ⟨12750045870, 12750045872, v257, v257⟩,
  ⟨12751170276, 12751170278, v280, v280⟩,
  ⟨12751973217, 12751973219, v296, v296⟩,
  ⟨12752746098, 12752746100, v312, v312⟩,
  ⟨12753315587, 12753315589, v323, v323⟩,
  ⟨12753958909, 12753958911, v336, v336⟩]
def setOfPairs2 : List Pair := [
  ⟨12755133478, 12755133480, v360, v360⟩,
  ⟨12756539948, 12756539950, v389, v389⟩,
  ⟨12757550661, 12757550663, v410, v410⟩,
  ⟨12758143505, 12758143507, v422, v422⟩,
  ⟨12758811601, 12758811603, v435, v435⟩,
  ⟨12759708710, 12759708712, v453, v453⟩,
  ⟨12760314194, 12760314196, v466, v466⟩,
  ⟨12761623694, 12761623696, v492, v492⟩,
  ⟨12762100887, 12762100889, v502, v502⟩,
  ⟨12763121628, 12763121630, v523, v523⟩]
def setOfPairs3 : List Pair := [
  ⟨12763807110, 12763807112, v537, v537⟩,
  ⟨12764958034, 12764958036, v560, v560⟩,
  ⟨12765946752, 12765946754, v580, v580⟩,
  ⟨12766500209, 12766500211, v592, v592⟩,
  ⟨12767571149, 12767571151, v613, v613⟩,
  ⟨12769102504, 12769102506, v645, v645⟩,
  ⟨12769335627, 12769335629, v649, v649⟩,
  ⟨12770127104, 12770127106, v665, v665⟩,
  ⟨12770672980, 12770672982, v677, v677⟩,
  ⟨12771824175, 12771824177, v700, v700⟩]
def setOfPairs4 : List Pair := [
  ⟨12772502799, 12772502801, v714, v714⟩,
  ⟨12773234654, 12773234656, v729, v729⟩,
  ⟨12774730876, 12774730878, v759, v759⟩,
  ⟨12775413203, 12775413205, v773, v773⟩,
  ⟨12776696053, 12776696055, v799, v799⟩,
  ⟨12777180539, 12777180541, v809, v809⟩,
  ⟨12777971841, 12777971843, v825, v825⟩,
  ⟨12778683315, 12778683317, v839, v839⟩,
  ⟨12779759668, 12779759670, v861, v861⟩,
  ⟨12780522917, 12780522919, v877, v877⟩]
def setOfPairs5 : List Pair := [
  ⟨12781615122, 12781615124, v899, v899⟩,
  ⟨12782307409, 12782307411, v913, v913⟩,
  ⟨12782915105, 12782915107, v926, v926⟩,
  ⟨12783510015, 12783510017, v938, v938⟩,
  ⟨12785240017, 12785240019, v973, v973⟩,
  ⟨12786238598, 12786238600, v993, v993⟩,
  ⟨12786761267, 12786761269, v1004, v1004⟩,
  ⟨12787623207, 12787623209, v1021, v1021⟩,
  ⟨12788726075, 12788726077, v1044, v1044⟩,
  ⟨12789101436, 12789101438, v1051, v1051⟩]
def setOfPairs6 : List Pair := [
  ⟨12790144595, 12790144597, v1073, v1073⟩,
  ⟨12790654973, 12790654975, v1083, v1083⟩,
  ⟨12791490301, 12791490303, v1100, v1100⟩,
  ⟨12793126116, 12793126118, v1133, v1133⟩,
  ⟨12793476318, 12793476320, v1140, v1140⟩,
  ⟨12794750221, 12794750223, v1166, v1166⟩,
  ⟨12795540945, 12795540947, v1182, v1182⟩,
  ⟨12796109556, 12796109558, v1194, v1194⟩,
  ⟨12797225557, 12797225559, v1217, v1217⟩,
  ⟨12798128479, 12798128481, v1235, v1235⟩]
def setOfPairs7 : List Pair := [
  ⟨12799027122, 12799027124, v1253, v1253⟩,
  ⟨12799913554, 12799913556, v1271, v1271⟩,
  ⟨12800098039, 12800098041, v1275, v1275⟩,
  ⟨12801301991, 12801301993, v1300, v1300⟩,
  ⟨12802245973, 12802245975, v1319, v1319⟩,
  ⟨12802859177, 12802859179, v1331, v1331⟩,
  ⟨12804288379, 12804288381, v1360, v1360⟩,
  ⟨12805522129, 12805522131, v1386, v1386⟩,
  ⟨12806008980, 12806008982, v1395, v1395⟩,
  ⟨12806896938, 12806896940, v1413, v1413⟩]
def setOfPairs8 : List Pair := [
  ⟨12807354788, 12807354790, v1423, v1423⟩,
  ⟨12808100771, 12808100773, v1438, v1438⟩,
  ⟨12809240086, 12809240088, v1461, v1461⟩,
  ⟨12810330226, 12810330228, v1483, v1483⟩,
  ⟨12810913872, 12810913874, v1495, v1495⟩,
  ⟨12811562082, 12811562084, v1508, v1508⟩,
  ⟨12812912066, 12812912068, v1536, v1536⟩,
  ⟨12813856681, 12813856683, v1555, v1555⟩,
  ⟨12814372848, 12814372850, v1566, v1566⟩,
  ⟨12815689737, 12815689739, v1592, v1592⟩]
def setOfPairs9 : List Pair := [
  ⟨12816400960, 12816400962, v1607, v1607⟩,
  ⟨12817115267, 12817115269, v1621, v1621⟩,
  ⟨12818479530, 12818479532, v1649, v1649⟩,
  ⟨12818572424, 12818572426, v1651, v1651⟩,
  ⟨12819447454, 12819447456, v1669, v1669⟩,
  ⟨12820247502, 12820247504, v1685, v1685⟩,
  ⟨12821083028, 12821083030, v1702, v1702⟩,
  ⟨12822797562, 12822797564, v1737, v1737⟩,
  ⟨12823535783, 12823535785, v1752, v1752⟩,
  ⟨12824290602, 12824290604, v1767, v1767⟩]
def setOfPairs10 : List Pair := [
  ⟨12824731842, 12824731844, v1776, v1776⟩,
  ⟨12826311686, 12826311688, v1808, v1808⟩,
  ⟨12826485345, 12826485347, v1812, v1812⟩,
  ⟨12827349647, 12827349649, v1830, v1830⟩,
  ⟨12828390812, 12828390814, v1851, v1851⟩,
  ⟨12829369401, 12829369403, v1871, v1871⟩,
  ⟨12830145557, 12830145559, v1886, v1886⟩,
  ⟨12830827018, 12830827020, v1900, v1900⟩,
  ⟨12831681341, 12831681343, v1918, v1918⟩,
  ⟨12832852348, 12832852350, v1942, v1942⟩]
def setOfPairs11 : List Pair := [
  ⟨12833930913, 12833930915, v1963, v1963⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110]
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

def raw : List (Nat × Nat) := [(12738363677,12738363679),
  (12739092418,12739092420),
  (12739786795,12739786797),
  (12740690742,12740690744),
  (12741606863,12741606865),
  (12742034594,12742034596),
  (12742532797,12742532799),
  (12744337412,12744337414),
  (12744667979,12744667981),
  (12745805306,12745805308),
  (12746557187,12746557189),
  (12747617172,12747617174),
  (12748660693,12748660695),
  (12749317748,12749317750),
  (12750045870,12750045872),
  (12751170276,12751170278),
  (12751973217,12751973219),
  (12752746098,12752746100),
  (12753315587,12753315589),
  (12753958909,12753958911),
  (12755133478,12755133480),
  (12756539948,12756539950),
  (12757550661,12757550663),
  (12758143505,12758143507),
  (12758811601,12758811603),
  (12759708710,12759708712),
  (12760314194,12760314196),
  (12761623694,12761623696),
  (12762100887,12762100889),
  (12763121628,12763121630),
  (12763807110,12763807112),
  (12764958034,12764958036),
  (12765946752,12765946754),
  (12766500209,12766500211),
  (12767571149,12767571151),
  (12769102504,12769102506),
  (12769335627,12769335629),
  (12770127104,12770127106),
  (12770672980,12770672982),
  (12771824175,12771824177),
  (12772502799,12772502801),
  (12773234654,12773234656),
  (12774730876,12774730878),
  (12775413203,12775413205),
  (12776696053,12776696055),
  (12777180539,12777180541),
  (12777971841,12777971843),
  (12778683315,12778683317),
  (12779759668,12779759670),
  (12780522917,12780522919),
  (12781615122,12781615124),
  (12782307409,12782307411),
  (12782915105,12782915107),
  (12783510015,12783510017),
  (12785240017,12785240019),
  (12786238598,12786238600),
  (12786761267,12786761269),
  (12787623207,12787623209),
  (12788726075,12788726077),
  (12789101436,12789101438),
  (12790144595,12790144597),
  (12790654973,12790654975),
  (12791490301,12791490303),
  (12793126116,12793126118),
  (12793476318,12793476320),
  (12794750221,12794750223),
  (12795540945,12795540947),
  (12796109556,12796109558),
  (12797225557,12797225559),
  (12798128479,12798128481),
  (12799027122,12799027124),
  (12799913554,12799913556),
  (12800098039,12800098041),
  (12801301991,12801301993),
  (12802245973,12802245975),
  (12802859177,12802859179),
  (12804288379,12804288381),
  (12805522129,12805522131),
  (12806008980,12806008982),
  (12806896938,12806896940),
  (12807354788,12807354790),
  (12808100771,12808100773),
  (12809240086,12809240088),
  (12810330226,12810330228),
  (12810913872,12810913874),
  (12811562082,12811562084),
  (12812912066,12812912068),
  (12813856681,12813856683),
  (12814372848,12814372850),
  (12815689737,12815689739),
  (12816400960,12816400962),
  (12817115267,12817115269),
  (12818479530,12818479532),
  (12818572424,12818572426),
  (12819447454,12819447456),
  (12820247502,12820247504),
  (12821083028,12821083030),
  (12822797562,12822797564),
  (12823535783,12823535785),
  (12824290602,12824290604),
  (12824731842,12824731844),
  (12826311686,12826311688),
  (12826485345,12826485347),
  (12827349647,12827349649),
  (12828390812,12828390814),
  (12829369401,12829369403),
  (12830145557,12830145559),
  (12830827018,12830827020),
  (12831681341,12831681343),
  (12832852348,12832852350),
  (12833930913,12833930915)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G12148.ClosedWindow
