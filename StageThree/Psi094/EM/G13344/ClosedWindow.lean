import Psi094.EM.G13344.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G13344.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G13344.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G13344 Generated.Psi094.EM.G13344.Core Generated.Psi094.EM.G13344.Phase3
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


def anc := _root_.Psi094.Tail.anchor 8 11
open Generated.Psi094.EM.G13344.Stencil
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
  ⟨13993012440, 13993012442, v30, v30⟩,
  ⟨13993392087, 13993392089, v38, v38⟩,
  ⟨13994698593, 13994698595, v65, v65⟩,
  ⟨13994938118, 13994938120, v70, v70⟩,
  ⟨13995407378, 13995407380, v79, v79⟩,
  ⟨13996999784, 13996999786, v112, v112⟩,
  ⟨13997783575, 13997783577, v127, v127⟩,
  ⟨13998335947, 13998335949, v139, v139⟩,
  ⟨13999157642, 13999157644, v155, v155⟩,
  ⟨14000047955, 14000047957, v174, v174⟩]
def setOfPairs1 : List Pair := [
  ⟨14001129656, 14001129658, v196, v196⟩,
  ⟨14002208500, 14002208502, v217, v217⟩,
  ⟨14002676804, 14002676806, v227, v227⟩,
  ⟨14003916361, 14003916363, v252, v252⟩,
  ⟨14005011163, 14005011165, v275, v275⟩,
  ⟨14005519284, 14005519286, v285, v285⟩,
  ⟨14006071501, 14006071503, v296, v296⟩,
  ⟨14006774144, 14006774146, v310, v310⟩,
  ⟨14007904440, 14007904442, v333, v333⟩,
  ⟨14008383037, 14008383039, v343, v343⟩]
def setOfPairs2 : List Pair := [
  ⟨14009727137, 14009727139, v370, v370⟩,
  ⟨14010795881, 14010795883, v392, v392⟩,
  ⟨14011620179, 14011620181, v409, v409⟩,
  ⟨14012333663, 14012333665, v423, v423⟩,
  ⟨14013254032, 14013254034, v442, v442⟩,
  ⟨14014086194, 14014086196, v459, v459⟩,
  ⟨14014691668, 14014691670, v471, v471⟩,
  ⟨14015884023, 14015884025, v496, v496⟩,
  ⟨14016383743, 14016383745, v506, v506⟩,
  ⟨14017601366, 14017601368, v531, v531⟩]
def setOfPairs3 : List Pair := [
  ⟨14018150914, 14018150916, v542, v542⟩,
  ⟨14018856224, 14018856226, v556, v556⟩,
  ⟨14019536408, 14019536410, v570, v570⟩,
  ⟨14021315082, 14021315084, v606, v606⟩,
  ⟨14022268715, 14022268717, v626, v626⟩,
  ⟨14022629385, 14022629387, v633, v633⟩,
  ⟨14023527779, 14023527781, v651, v651⟩,
  ⟨14024215470, 14024215472, v665, v665⟩,
  ⟨14025313066, 14025313068, v688, v688⟩,
  ⟨14025797784, 14025797786, v697, v697⟩]
def setOfPairs4 : List Pair := [
  ⟨14026477771, 14026477773, v711, v711⟩,
  ⟨14027866441, 14027866443, v740, v740⟩,
  ⟨14028362051, 14028362053, v750, v750⟩,
  ⟨14029630417, 14029630419, v775, v775⟩,
  ⟨14030714595, 14030714597, v797, v797⟩,
  ⟨14031051548, 14031051550, v804, v804⟩,
  ⟨14032006042, 14032006044, v824, v824⟩,
  ⟨14033039836, 14033039838, v845, v845⟩,
  ⟨14033884837, 14033884839, v862, v862⟩,
  ⟨14034957145, 14034957147, v884, v884⟩]
def setOfPairs5 : List Pair := [
  ⟨14035537932, 14035537934, v896, v896⟩,
  ⟨14035841748, 14035841750, v902, v902⟩,
  ⟨14036922622, 14036922624, v924, v924⟩,
  ⟨14037814602, 14037814604, v942, v942⟩,
  ⟨14039087151, 14039087153, v968, v968⟩,
  ⟨14039744055, 14039744057, v981, v981⟩,
  ⟨14041233067, 14041233069, v1011, v1011⟩,
  ⟨14041715840, 14041715842, v1021, v1021⟩,
  ⟨14042348653, 14042348655, v1034, v1034⟩,
  ⟨14043281747, 14043281749, v1053, v1053⟩]
def setOfPairs6 : List Pair := [
  ⟨14043748563, 14043748565, v1063, v1063⟩,
  ⟨14044701019, 14044701021, v1082, v1082⟩,
  ⟨14046100660, 14046100662, v1110, v1110⟩,
  ⟨14046638782, 14046638784, v1121, v1121⟩,
  ⟨14047114393, 14047114395, v1131, v1131⟩,
  ⟨14048394523, 14048394525, v1157, v1157⟩,
  ⟨14049333109, 14049333111, v1176, v1176⟩,
  ⟨14050073751, 14050073753, v1191, v1191⟩,
  ⟨14051330077, 14051330079, v1217, v1217⟩,
  ⟨14051989950, 14051989952, v1230, v1230⟩]
def setOfPairs7 : List Pair := [
  ⟨14052756273, 14052756275, v1246, v1246⟩,
  ⟨14053467018, 14053467020, v1260, v1260⟩,
  ⟨14054486816, 14054486818, v1281, v1281⟩,
  ⟨14055076858, 14055076860, v1293, v1293⟩,
  ⟨14055807003, 14055807005, v1308, v1308⟩,
  ⟨14056417620, 14056417622, v1320, v1320⟩,
  ⟨14058161302, 14058161304, v1356, v1356⟩,
  ⟨14059184883, 14059184885, v1377, v1377⟩,
  ⟨14059665360, 14059665362, v1386, v1386⟩,
  ⟨14060414131, 14060414133, v1402, v1402⟩]
def setOfPairs8 : List Pair := [
  ⟨14061126267, 14061126269, v1416, v1416⟩,
  ⟨14062362066, 14062362068, v1441, v1441⟩,
  ⟨14062866688, 14062866690, v1452, v1452⟩,
  ⟨14063922529, 14063922531, v1473, v1473⟩,
  ⟨14064559713, 14064559715, v1486, v1486⟩,
  ⟨14065446806, 14065446808, v1504, v1504⟩,
  ⟨14066577660, 14066577662, v1527, v1527⟩,
  ⟨14066749399, 14066749401, v1531, v1531⟩,
  ⟨14068250986, 14068250988, v1561, v1561⟩,
  ⟨14069207143, 14069207145, v1581, v1581⟩]
def setOfPairs9 : List Pair := [
  ⟨14070171051, 14070171053, v1600, v1600⟩,
  ⟨14070968766, 14070968768, v1616, v1616⟩,
  ⟨14071886632, 14071886634, v1635, v1635⟩,
  ⟨14072275145, 14072275147, v1643, v1643⟩,
  ⟨14072943531, 14072943533, v1657, v1657⟩,
  ⟨14073909480, 14073909482, v1676, v1676⟩,
  ⟨14074966875, 14074966877, v1698, v1698⟩,
  ⟨14075773342, 14075773344, v1714, v1714⟩,
  ⟨14076901755, 14076901757, v1737, v1737⟩,
  ⟨14077473386, 14077473388, v1749, v1749⟩]
def setOfPairs10 : List Pair := [
  ⟨14078949810, 14078949812, v1779, v1779⟩,
  ⟨14079551647, 14079551649, v1791, v1791⟩,
  ⟨14079888348, 14079888350, v1798, v1798⟩,
  ⟨14080894250, 14080894252, v1818, v1818⟩,
  ⟨14082383140, 14082383142, v1849, v1849⟩,
  ⟨14082679659, 14082679661, v1855, v1855⟩,
  ⟨14083629456, 14083629458, v1874, v1874⟩,
  ⟨14084136858, 14084136860, v1884, v1884⟩,
  ⟨14085019034, 14085019036, v1902, v1902⟩,
  ⟨14085859705, 14085859707, v1919, v1919⟩]
def setOfPairs11 : List Pair := [
  ⟨14087421037, 14087421039, v1951, v1951⟩,
  ⟨14088288577, 14088288579, v1969, v1969⟩]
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

def raw : List (Nat × Nat) := [(13993012440,13993012442),
  (13993392087,13993392089),
  (13994698593,13994698595),
  (13994938118,13994938120),
  (13995407378,13995407380),
  (13996999784,13996999786),
  (13997783575,13997783577),
  (13998335947,13998335949),
  (13999157642,13999157644),
  (14000047955,14000047957),
  (14001129656,14001129658),
  (14002208500,14002208502),
  (14002676804,14002676806),
  (14003916361,14003916363),
  (14005011163,14005011165),
  (14005519284,14005519286),
  (14006071501,14006071503),
  (14006774144,14006774146),
  (14007904440,14007904442),
  (14008383037,14008383039),
  (14009727137,14009727139),
  (14010795881,14010795883),
  (14011620179,14011620181),
  (14012333663,14012333665),
  (14013254032,14013254034),
  (14014086194,14014086196),
  (14014691668,14014691670),
  (14015884023,14015884025),
  (14016383743,14016383745),
  (14017601366,14017601368),
  (14018150914,14018150916),
  (14018856224,14018856226),
  (14019536408,14019536410),
  (14021315082,14021315084),
  (14022268715,14022268717),
  (14022629385,14022629387),
  (14023527779,14023527781),
  (14024215470,14024215472),
  (14025313066,14025313068),
  (14025797784,14025797786),
  (14026477771,14026477773),
  (14027866441,14027866443),
  (14028362051,14028362053),
  (14029630417,14029630419),
  (14030714595,14030714597),
  (14031051548,14031051550),
  (14032006042,14032006044),
  (14033039836,14033039838),
  (14033884837,14033884839),
  (14034957145,14034957147),
  (14035537932,14035537934),
  (14035841748,14035841750),
  (14036922622,14036922624),
  (14037814602,14037814604),
  (14039087151,14039087153),
  (14039744055,14039744057),
  (14041233067,14041233069),
  (14041715840,14041715842),
  (14042348653,14042348655),
  (14043281747,14043281749),
  (14043748563,14043748565),
  (14044701019,14044701021),
  (14046100660,14046100662),
  (14046638782,14046638784),
  (14047114393,14047114395),
  (14048394523,14048394525),
  (14049333109,14049333111),
  (14050073751,14050073753),
  (14051330077,14051330079),
  (14051989950,14051989952),
  (14052756273,14052756275),
  (14053467018,14053467020),
  (14054486816,14054486818),
  (14055076858,14055076860),
  (14055807003,14055807005),
  (14056417620,14056417622),
  (14058161302,14058161304),
  (14059184883,14059184885),
  (14059665360,14059665362),
  (14060414131,14060414133),
  (14061126267,14061126269),
  (14062362066,14062362068),
  (14062866688,14062866690),
  (14063922529,14063922531),
  (14064559713,14064559715),
  (14065446806,14065446808),
  (14066577660,14066577662),
  (14066749399,14066749401),
  (14068250986,14068250988),
  (14069207143,14069207145),
  (14070171051,14070171053),
  (14070968766,14070968768),
  (14071886632,14071886634),
  (14072275145,14072275147),
  (14072943531,14072943533),
  (14073909480,14073909482),
  (14074966875,14074966877),
  (14075773342,14075773344),
  (14076901755,14076901757),
  (14077473386,14077473388),
  (14078949810,14078949812),
  (14079551647,14079551649),
  (14079888348,14079888350),
  (14080894250,14080894252),
  (14082383140,14082383142),
  (14082679659,14082679661),
  (14083629456,14083629458),
  (14084136858,14084136860),
  (14085019034,14085019036),
  (14085859705,14085859707),
  (14087421037,14087421039),
  (14088288577,14088288579)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G13344.ClosedWindow
