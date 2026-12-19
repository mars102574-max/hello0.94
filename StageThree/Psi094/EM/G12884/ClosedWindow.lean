import Psi094.EM.G12884.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G12884.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G12884.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G12884 Generated.Psi094.EM.G12884.Core Generated.Psi094.EM.G12884.Phase3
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


def anc := _root_.Psi094.Tail.anchor 19 4
open Generated.Psi094.EM.G12884.Stencil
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
  ⟨13510718078, 13510718080, v31, v31⟩,
  ⟨13511558890, 13511558892, v49, v49⟩,
  ⟨13512135371, 13512135373, v60, v60⟩,
  ⟨13513635353, 13513635355, v91, v91⟩,
  ⟨13513962514, 13513962516, v97, v97⟩,
  ⟨13514657137, 13514657139, v112, v112⟩,
  ⟨13515422486, 13515422488, v127, v127⟩,
  ⟨13516771617, 13516771619, v155, v155⟩,
  ⟨13518031244, 13518031246, v180, v180⟩,
  ⟨13518727661, 13518727663, v194, v194⟩]
def setOfPairs1 : List Pair := [
  ⟨13519484485, 13519484487, v210, v210⟩,
  ⟨13520191614, 13520191616, v224, v224⟩,
  ⟨13520889563, 13520889565, v238, v238⟩,
  ⟨13521769664, 13521769666, v256, v256⟩,
  ⟨13522593533, 13522593535, v273, v273⟩,
  ⟨13523368038, 13523368040, v289, v289⟩,
  ⟨13524676803, 13524676805, v315, v315⟩,
  ⟨13524988662, 13524988664, v322, v322⟩,
  ⟨13526633014, 13526633016, v355, v355⟩,
  ⟨13527334232, 13527334234, v369, v369⟩]
def setOfPairs2 : List Pair := [
  ⟨13527832041, 13527832043, v380, v380⟩,
  ⟨13528532246, 13528532248, v394, v394⟩,
  ⟨13530149141, 13530149143, v427, v427⟩,
  ⟨13530831584, 13530831586, v441, v441⟩,
  ⟨13531123748, 13531123750, v447, v447⟩,
  ⟨13532289969, 13532289971, v470, v470⟩,
  ⟨13532668180, 13532668182, v478, v478⟩,
  ⟨13533699381, 13533699383, v499, v499⟩,
  ⟨13534771314, 13534771316, v521, v521⟩,
  ⟨13535859208, 13535859210, v543, v543⟩]
def setOfPairs3 : List Pair := [
  ⟨13536890489, 13536890491, v564, v564⟩,
  ⟨13537806866, 13537806868, v583, v583⟩,
  ⟨13538482504, 13538482506, v596, v596⟩,
  ⟨13539005397, 13539005399, v607, v607⟩,
  ⟨13539955140, 13539955142, v626, v626⟩,
  ⟨13540692650, 13540692652, v641, v641⟩,
  ⟨13541637689, 13541637691, v660, v660⟩,
  ⟨13542738373, 13542738375, v683, v683⟩,
  ⟨13543368855, 13543368857, v696, v696⟩,
  ⟨13544322087, 13544322089, v715, v715⟩]
def setOfPairs4 : List Pair := [
  ⟨13544984315, 13544984317, v729, v729⟩,
  ⟨13546265614, 13546265616, v755, v755⟩,
  ⟨13547164489, 13547164491, v773, v773⟩,
  ⟨13548288761, 13548288763, v796, v796⟩,
  ⟨13548433939, 13548433941, v799, v799⟩,
  ⟨13549681946, 13549681948, v824, v824⟩,
  ⟨13550289538, 13550289540, v837, v837⟩,
  ⟨13551381540, 13551381542, v859, v859⟩,
  ⟨13551739515, 13551739517, v866, v866⟩,
  ⟨13552373887, 13552373889, v879, v879⟩]
def setOfPairs5 : List Pair := [
  ⟨13553950816, 13553950818, v911, v911⟩,
  ⟨13555323322, 13555323324, v939, v939⟩,
  ⟨13555731153, 13555731155, v947, v947⟩,
  ⟨13556344466, 13556344468, v960, v960⟩,
  ⟨13557405524, 13557405526, v981, v981⟩,
  ⟨13558252577, 13558252579, v999, v999⟩,
  ⟨13558738055, 13558738057, v1008, v1008⟩,
  ⟨13560207171, 13560207173, v1038, v1038⟩,
  ⟨13560765708, 13560765710, v1050, v1050⟩,
  ⟨13561266000, 13561266002, v1060, v1060⟩]
def setOfPairs6 : List Pair := [
  ⟨13562347808, 13562347810, v1082, v1082⟩,
  ⟨13563226670, 13563226672, v1100, v1100⟩,
  ⟨13564158370, 13564158372, v1119, v1119⟩,
  ⟨13565285012, 13565285014, v1142, v1142⟩,
  ⟨13566104445, 13566104447, v1158, v1158⟩,
  ⟨13567212286, 13567212288, v1181, v1181⟩,
  ⟨13567866348, 13567866350, v1194, v1194⟩,
  ⟨13568595897, 13568595899, v1209, v1209⟩,
  ⟨13568996185, 13568996187, v1217, v1217⟩,
  ⟨13569820195, 13569820197, v1234, v1234⟩]
def setOfPairs7 : List Pair := [
  ⟨13571237404, 13571237406, v1263, v1263⟩,
  ⟨13571882166, 13571882168, v1276, v1276⟩,
  ⟨13572650559, 13572650561, v1291, v1291⟩,
  ⟨13574042398, 13574042400, v1320, v1320⟩,
  ⟨13574747558, 13574747560, v1334, v1334⟩,
  ⟨13575492422, 13575492424, v1349, v1349⟩,
  ⟨13576420479, 13576420481, v1368, v1368⟩,
  ⟨13576974905, 13576974907, v1379, v1379⟩,
  ⟨13578192534, 13578192536, v1404, v1404⟩,
  ⟨13579238483, 13579238485, v1425, v1425⟩]
def setOfPairs8 : List Pair := [
  ⟨13579448096, 13579448098, v1430, v1430⟩,
  ⟨13580463056, 13580463058, v1450, v1450⟩,
  ⟨13581373774, 13581373776, v1469, v1469⟩,
  ⟨13581726459, 13581726461, v1476, v1476⟩,
  ⟨13583472051, 13583472053, v1512, v1512⟩,
  ⟨13584669339, 13584669341, v1536, v1536⟩,
  ⟨13585115427, 13585115429, v1545, v1545⟩,
  ⟨13585798411, 13585798413, v1559, v1559⟩,
  ⟨13586549034, 13586549036, v1574, v1574⟩,
  ⟨13587737360, 13587737362, v1598, v1598⟩]
def setOfPairs9 : List Pair := [
  ⟨13588164049, 13588164051, v1607, v1607⟩,
  ⟨13589030415, 13589030417, v1625, v1625⟩,
  ⟨13589876629, 13589876631, v1642, v1642⟩,
  ⟨13591060079, 13591060081, v1666, v1666⟩,
  ⟨13591904236, 13591904238, v1683, v1683⟩,
  ⟨13592694929, 13592694931, v1699, v1699⟩,
  ⟨13593658316, 13593658318, v1719, v1719⟩,
  ⟨13594308216, 13594308218, v1732, v1732⟩,
  ⟨13595749231, 13595749233, v1761, v1761⟩,
  ⟨13596288960, 13596288962, v1772, v1772⟩]
def setOfPairs10 : List Pair := [
  ⟨13597054163, 13597054165, v1788, v1788⟩,
  ⟨13597852791, 13597852793, v1804, v1804⟩,
  ⟨13598557011, 13598557013, v1819, v1819⟩,
  ⟨13599542318, 13599542320, v1839, v1839⟩,
  ⟨13599882852, 13599882854, v1845, v1845⟩,
  ⟨13601389026, 13601389028, v1876, v1876⟩,
  ⟨13602410763, 13602410765, v1897, v1897⟩,
  ⟨13603238506, 13603238508, v1914, v1914⟩,
  ⟨13604527520, 13604527522, v1940, v1940⟩,
  ⟨13604789110, 13604789112, v1945, v1945⟩]
def setOfPairs11 : List Pair := [
  ⟨13605414960, 13605414962, v1958, v1958⟩,
  ⟨13606287241, 13606287243, v1976, v1976⟩]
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

def raw : List (Nat × Nat) := [(13510718078,13510718080),
  (13511558890,13511558892),
  (13512135371,13512135373),
  (13513635353,13513635355),
  (13513962514,13513962516),
  (13514657137,13514657139),
  (13515422486,13515422488),
  (13516771617,13516771619),
  (13518031244,13518031246),
  (13518727661,13518727663),
  (13519484485,13519484487),
  (13520191614,13520191616),
  (13520889563,13520889565),
  (13521769664,13521769666),
  (13522593533,13522593535),
  (13523368038,13523368040),
  (13524676803,13524676805),
  (13524988662,13524988664),
  (13526633014,13526633016),
  (13527334232,13527334234),
  (13527832041,13527832043),
  (13528532246,13528532248),
  (13530149141,13530149143),
  (13530831584,13530831586),
  (13531123748,13531123750),
  (13532289969,13532289971),
  (13532668180,13532668182),
  (13533699381,13533699383),
  (13534771314,13534771316),
  (13535859208,13535859210),
  (13536890489,13536890491),
  (13537806866,13537806868),
  (13538482504,13538482506),
  (13539005397,13539005399),
  (13539955140,13539955142),
  (13540692650,13540692652),
  (13541637689,13541637691),
  (13542738373,13542738375),
  (13543368855,13543368857),
  (13544322087,13544322089),
  (13544984315,13544984317),
  (13546265614,13546265616),
  (13547164489,13547164491),
  (13548288761,13548288763),
  (13548433939,13548433941),
  (13549681946,13549681948),
  (13550289538,13550289540),
  (13551381540,13551381542),
  (13551739515,13551739517),
  (13552373887,13552373889),
  (13553950816,13553950818),
  (13555323322,13555323324),
  (13555731153,13555731155),
  (13556344466,13556344468),
  (13557405524,13557405526),
  (13558252577,13558252579),
  (13558738055,13558738057),
  (13560207171,13560207173),
  (13560765708,13560765710),
  (13561266000,13561266002),
  (13562347808,13562347810),
  (13563226670,13563226672),
  (13564158370,13564158372),
  (13565285012,13565285014),
  (13566104445,13566104447),
  (13567212286,13567212288),
  (13567866348,13567866350),
  (13568595897,13568595899),
  (13568996185,13568996187),
  (13569820195,13569820197),
  (13571237404,13571237406),
  (13571882166,13571882168),
  (13572650559,13572650561),
  (13574042398,13574042400),
  (13574747558,13574747560),
  (13575492422,13575492424),
  (13576420479,13576420481),
  (13576974905,13576974907),
  (13578192534,13578192536),
  (13579238483,13579238485),
  (13579448096,13579448098),
  (13580463056,13580463058),
  (13581373774,13581373776),
  (13581726459,13581726461),
  (13583472051,13583472053),
  (13584669339,13584669341),
  (13585115427,13585115429),
  (13585798411,13585798413),
  (13586549034,13586549036),
  (13587737360,13587737362),
  (13588164049,13588164051),
  (13589030415,13589030417),
  (13589876629,13589876631),
  (13591060079,13591060081),
  (13591904236,13591904238),
  (13592694929,13592694931),
  (13593658316,13593658318),
  (13594308216,13594308218),
  (13595749231,13595749233),
  (13596288960,13596288962),
  (13597054163,13597054165),
  (13597852791,13597852793),
  (13598557011,13598557013),
  (13599542318,13599542320),
  (13599882852,13599882854),
  (13601389026,13601389028),
  (13602410763,13602410765),
  (13603238506,13603238508),
  (13604527520,13604527522),
  (13604789110,13604789112),
  (13605414960,13605414962),
  (13606287241,13606287243)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G12884.ClosedWindow
