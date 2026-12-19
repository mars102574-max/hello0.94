import Psi094.EM.G11872.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G11872.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G11872.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G11872 Generated.Psi094.EM.G11872.Core Generated.Psi094.EM.G11872.Phase3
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


def anc := _root_.Psi094.Tail.anchor 14 7
open Generated.Psi094.EM.G11872.Stencil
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
  ⟨12448788771, 12448788773, v16, v16⟩,
  ⟨12450369928, 12450369930, v48, v48⟩,
  ⟨12450994774, 12450994776, v61, v61⟩,
  ⟨12451792218, 12451792220, v77, v77⟩,
  ⟨12453414756, 12453414758, v110, v110⟩,
  ⟨12453614724, 12453614726, v114, v114⟩,
  ⟨12454624787, 12454624789, v134, v134⟩,
  ⟨12455209926, 12455209928, v146, v146⟩,
  ⟨12456385931, 12456385933, v170, v170⟩,
  ⟨12457282901, 12457282903, v189, v189⟩]
def setOfPairs1 : List Pair := [
  ⟨12458277815, 12458277817, v209, v209⟩,
  ⟨12458658023, 12458658025, v217, v217⟩,
  ⟨12459282529, 12459282531, v229, v229⟩,
  ⟨12460353620, 12460353622, v251, v251⟩,
  ⟨12461739163, 12461739165, v279, v279⟩,
  ⟨12462665476, 12462665478, v298, v298⟩,
  ⟨12463730921, 12463730923, v320, v320⟩,
  ⟨12464284135, 12464284137, v331, v331⟩,
  ⟨12464858524, 12464858526, v343, v343⟩,
  ⟨12465929601, 12465929603, v364, v364⟩]
def setOfPairs2 : List Pair := [
  ⟨12466666501, 12466666503, v379, v379⟩,
  ⟨12467444975, 12467444977, v395, v395⟩,
  ⟨12468231343, 12468231345, v411, v411⟩,
  ⟨12469475954, 12469475956, v437, v437⟩,
  ⟨12470196908, 12470196910, v451, v451⟩,
  ⟨12471486052, 12471486054, v478, v478⟩,
  ⟨12471882909, 12471882911, v486, v486⟩,
  ⟨12472698998, 12472699000, v502, v502⟩,
  ⟨12474216155, 12474216157, v533, v533⟩,
  ⟨12474860148, 12474860150, v546, v546⟩]
def setOfPairs3 : List Pair := [
  ⟨12475527812, 12475527814, v560, v560⟩,
  ⟨12476108861, 12476108863, v572, v572⟩,
  ⟨12477243733, 12477243735, v595, v595⟩,
  ⟨12477963072, 12477963074, v609, v609⟩,
  ⟨12478535122, 12478535124, v621, v621⟩,
  ⟨12479698783, 12479698785, v645, v645⟩,
  ⟨12481135762, 12481135764, v674, v674⟩,
  ⟨12482016446, 12482016448, v692, v692⟩,
  ⟨12482572929, 12482572931, v703, v703⟩,
  ⟨12483463960, 12483463962, v721, v721⟩]
def setOfPairs4 : List Pair := [
  ⟨12484312902, 12484312904, v738, v738⟩,
  ⟨12484623349, 12484623351, v745, v745⟩,
  ⟨12486057057, 12486057059, v774, v774⟩,
  ⟨12486965446, 12486965448, v792, v792⟩,
  ⟨12487592487, 12487592489, v805, v805⟩,
  ⟨12488536648, 12488536650, v824, v824⟩,
  ⟨12489010339, 12489010341, v834, v834⟩,
  ⟨12490621291, 12490621293, v867, v867⟩,
  ⟨12491385475, 12491385477, v882, v882⟩,
  ⟨12492258277, 12492258279, v900, v900⟩]
def setOfPairs5 : List Pair := [
  ⟨12492982155, 12492982157, v915, v915⟩,
  ⟨12494145020, 12494145022, v939, v939⟩,
  ⟨12494864713, 12494864715, v953, v953⟩,
  ⟨12495500118, 12495500120, v966, v966⟩,
  ⟨12495842011, 12495842013, v973, v973⟩,
  ⟨12497093297, 12497093299, v999, v999⟩,
  ⟨12498030313, 12498030315, v1018, v1018⟩,
  ⟨12499402518, 12499402520, v1045, v1045⟩,
  ⟨12500187493, 12500187495, v1061, v1061⟩,
  ⟨12500807305, 12500807307, v1074, v1074⟩]
def setOfPairs6 : List Pair := [
  ⟨12501832036, 12501832038, v1095, v1095⟩,
  ⟨12502743345, 12502743347, v1113, v1113⟩,
  ⟨12503099377, 12503099379, v1121, v1121⟩,
  ⟨12504724503, 12504724505, v1154, v1154⟩,
  ⟨12505014423, 12505014425, v1160, v1160⟩,
  ⟨12505848355, 12505848357, v1177, v1177⟩,
  ⟨12506807627, 12506807629, v1196, v1196⟩,
  ⟨12507801617, 12507801619, v1216, v1216⟩,
  ⟨12508245703, 12508245705, v1225, v1225⟩,
  ⟨12509568598, 12509568600, v1252, v1252⟩]
def setOfPairs7 : List Pair := [
  ⟨12511059243, 12511059245, v1283, v1283⟩,
  ⟨12511627421, 12511627423, v1294, v1294⟩,
  ⟨12512115839, 12512115841, v1304, v1304⟩,
  ⟨12513051363, 12513051365, v1323, v1323⟩,
  ⟨12513644734, 12513644736, v1335, v1335⟩,
  ⟨12514591286, 12514591288, v1355, v1355⟩,
  ⟨12515806209, 12515806211, v1379, v1379⟩,
  ⟨12516104159, 12516104161, v1385, v1385⟩,
  ⟨12517291090, 12517291092, v1409, v1409⟩,
  ⟨12518525545, 12518525547, v1435, v1435⟩]
def setOfPairs8 : List Pair := [
  ⟨12519356512, 12519356514, v1451, v1451⟩,
  ⟨12520012158, 12520012160, v1465, v1465⟩,
  ⟨12520883241, 12520883243, v1483, v1483⟩,
  ⟨12521788223, 12521788225, v1501, v1501⟩,
  ⟨12522946084, 12522946086, v1524, v1524⟩,
  ⟨12523457938, 12523457940, v1535, v1535⟩,
  ⟨12524530001, 12524530003, v1557, v1557⟩,
  ⟨12525016625, 12525016627, v1567, v1567⟩,
  ⟨12525645707, 12525645709, v1579, v1579⟩,
  ⟨12526616341, 12526616343, v1599, v1599⟩]
def setOfPairs9 : List Pair := [
  ⟨12528260174, 12528260176, v1633, v1633⟩,
  ⟨12528995059, 12528995061, v1648, v1648⟩,
  ⟨12529733685, 12529733687, v1663, v1663⟩,
  ⟨12530750482, 12530750484, v1683, v1683⟩,
  ⟨12531353312, 12531353314, v1696, v1696⟩,
  ⟨12532382403, 12532382405, v1716, v1716⟩,
  ⟨12532800222, 12532800224, v1725, v1725⟩,
  ⟨12533587306, 12533587308, v1741, v1741⟩,
  ⟨12535119148, 12535119150, v1772, v1772⟩,
  ⟨12535750629, 12535750631, v1785, v1785⟩]
def setOfPairs10 : List Pair := [
  ⟨12536293500, 12536293502, v1796, v1796⟩,
  ⟨12537357094, 12537357096, v1818, v1818⟩,
  ⟨12538618859, 12538618861, v1843, v1843⟩,
  ⟨12539141872, 12539141874, v1854, v1854⟩,
  ⟨12540482443, 12540482445, v1881, v1881⟩,
  ⟨12541139306, 12541139308, v1895, v1895⟩,
  ⟨12541813995, 12541813997, v1908, v1908⟩,
  ⟨12542660977, 12542660979, v1926, v1926⟩,
  ⟨12543401236, 12543401238, v1941, v1941⟩,
  ⟨12544378723, 12544378725, v1961, v1961⟩]
def setOfPairs11 : List Pair := [
  ⟨12544769268, 12544769270, v1968, v1968⟩]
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

def raw : List (Nat × Nat) := [(12448788771,12448788773),
  (12450369928,12450369930),
  (12450994774,12450994776),
  (12451792218,12451792220),
  (12453414756,12453414758),
  (12453614724,12453614726),
  (12454624787,12454624789),
  (12455209926,12455209928),
  (12456385931,12456385933),
  (12457282901,12457282903),
  (12458277815,12458277817),
  (12458658023,12458658025),
  (12459282529,12459282531),
  (12460353620,12460353622),
  (12461739163,12461739165),
  (12462665476,12462665478),
  (12463730921,12463730923),
  (12464284135,12464284137),
  (12464858524,12464858526),
  (12465929601,12465929603),
  (12466666501,12466666503),
  (12467444975,12467444977),
  (12468231343,12468231345),
  (12469475954,12469475956),
  (12470196908,12470196910),
  (12471486052,12471486054),
  (12471882909,12471882911),
  (12472698998,12472699000),
  (12474216155,12474216157),
  (12474860148,12474860150),
  (12475527812,12475527814),
  (12476108861,12476108863),
  (12477243733,12477243735),
  (12477963072,12477963074),
  (12478535122,12478535124),
  (12479698783,12479698785),
  (12481135762,12481135764),
  (12482016446,12482016448),
  (12482572929,12482572931),
  (12483463960,12483463962),
  (12484312902,12484312904),
  (12484623349,12484623351),
  (12486057057,12486057059),
  (12486965446,12486965448),
  (12487592487,12487592489),
  (12488536648,12488536650),
  (12489010339,12489010341),
  (12490621291,12490621293),
  (12491385475,12491385477),
  (12492258277,12492258279),
  (12492982155,12492982157),
  (12494145020,12494145022),
  (12494864713,12494864715),
  (12495500118,12495500120),
  (12495842011,12495842013),
  (12497093297,12497093299),
  (12498030313,12498030315),
  (12499402518,12499402520),
  (12500187493,12500187495),
  (12500807305,12500807307),
  (12501832036,12501832038),
  (12502743345,12502743347),
  (12503099377,12503099379),
  (12504724503,12504724505),
  (12505014423,12505014425),
  (12505848355,12505848357),
  (12506807627,12506807629),
  (12507801617,12507801619),
  (12508245703,12508245705),
  (12509568598,12509568600),
  (12511059243,12511059245),
  (12511627421,12511627423),
  (12512115839,12512115841),
  (12513051363,12513051365),
  (12513644734,12513644736),
  (12514591286,12514591288),
  (12515806209,12515806211),
  (12516104159,12516104161),
  (12517291090,12517291092),
  (12518525545,12518525547),
  (12519356512,12519356514),
  (12520012158,12520012160),
  (12520883241,12520883243),
  (12521788223,12521788225),
  (12522946084,12522946086),
  (12523457938,12523457940),
  (12524530001,12524530003),
  (12525016625,12525016627),
  (12525645707,12525645709),
  (12526616341,12526616343),
  (12528260174,12528260176),
  (12528995059,12528995061),
  (12529733685,12529733687),
  (12530750482,12530750484),
  (12531353312,12531353314),
  (12532382403,12532382405),
  (12532800222,12532800224),
  (12533587306,12533587308),
  (12535119148,12535119150),
  (12535750629,12535750631),
  (12536293500,12536293502),
  (12537357094,12537357096),
  (12538618859,12538618861),
  (12539141872,12539141874),
  (12540482443,12540482445),
  (12541139306,12541139308),
  (12541813995,12541813997),
  (12542660977,12542660979),
  (12543401236,12543401238),
  (12544378723,12544378725),
  (12544769268,12544769270)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G11872.ClosedWindow
