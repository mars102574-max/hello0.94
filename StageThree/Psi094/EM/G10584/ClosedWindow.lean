import Psi094.EM.G10584.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G10584.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G10584.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G10584 Generated.Psi094.EM.G10584.Core Generated.Psi094.EM.G10584.Phase3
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


def anc := _root_.Psi094.Tail.anchor 20 3
open Generated.Psi094.EM.G10584.Stencil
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
  ⟨11098426195, 11098426197, v20, v20⟩,
  ⟨11099642102, 11099642104, v45, v45⟩,
  ⟨11099892975, 11099892977, v50, v50⟩,
  ⟨11101194581, 11101194583, v76, v76⟩,
  ⟨11102699463, 11102699465, v107, v107⟩,
  ⟨11103422303, 11103422305, v122, v122⟩,
  ⟨11104146977, 11104146979, v136, v136⟩,
  ⟨11104608724, 11104608726, v146, v146⟩,
  ⟨11105717589, 11105717591, v168, v168⟩,
  ⟨11106973300, 11106973302, v194, v194⟩]
def setOfPairs1 : List Pair := [
  ⟨11107582198, 11107582200, v206, v206⟩,
  ⟨11108282847, 11108282849, v220, v220⟩,
  ⟨11109119634, 11109119636, v237, v237⟩,
  ⟨11110172668, 11110172670, v259, v259⟩,
  ⟨11110614313, 11110614315, v268, v268⟩,
  ⟨11112200668, 11112200670, v300, v300⟩,
  ⟨11113104220, 11113104222, v319, v319⟩,
  ⟨11113999808, 11113999810, v337, v337⟩,
  ⟨11114948746, 11114948748, v356, v356⟩,
  ⟨11115559536, 11115559538, v368, v368⟩]
def setOfPairs2 : List Pair := [
  ⟨11116409148, 11116409150, v386, v386⟩,
  ⟨11116955875, 11116955877, v397, v397⟩,
  ⟨11117846215, 11117846217, v415, v415⟩,
  ⟨11119036438, 11119036440, v439, v439⟩,
  ⟨11120166666, 11120166668, v462, v462⟩,
  ⟨11120764998, 11120765000, v474, v474⟩,
  ⟨11121606639, 11121606641, v491, v491⟩,
  ⟨11123038986, 11123038988, v521, v521⟩,
  ⟨11123619182, 11123619184, v532, v532⟩,
  ⟨11124230371, 11124230373, v545, v545⟩]
def setOfPairs3 : List Pair := [
  ⟨11125473093, 11125473095, v570, v570⟩,
  ⟨11126280638, 11126280640, v587, v587⟩,
  ⟨11127003116, 11127003118, v601, v601⟩,
  ⟨11127861001, 11127861003, v619, v619⟩,
  ⟨11128620090, 11128620092, v634, v634⟩,
  ⟨11129028494, 11129028496, v642, v642⟩,
  ⟨11130892700, 11130892702, v680, v680⟩,
  ⟨11131853126, 11131853128, v700, v700⟩,
  ⟨11132664864, 11132664866, v716, v716⟩,
  ⟨11133461237, 11133461239, v733, v733⟩]
def setOfPairs4 : List Pair := [
  ⟨11133997441, 11133997443, v744, v744⟩,
  ⟨11134928633, 11134928635, v763, v763⟩,
  ⟨11135768880, 11135768882, v780, v780⟩,
  ⟨11136953529, 11136953531, v804, v804⟩,
  ⟨11137536030, 11137536032, v816, v816⟩,
  ⟨11138215030, 11138215032, v829, v829⟩,
  ⟨11139691753, 11139691755, v859, v859⟩,
  ⟨11140279717, 11140279719, v871, v871⟩,
  ⟨11141352003, 11141352005, v893, v893⟩,
  ⟨11141965558, 11141965560, v906, v906⟩]
def setOfPairs5 : List Pair := [
  ⟨11143529920, 11143529922, v938, v938⟩,
  ⟨11144283002, 11144283004, v953, v953⟩,
  ⟨11144549466, 11144549468, v958, v958⟩,
  ⟨11145658084, 11145658086, v981, v981⟩,
  ⟨11146163984, 11146163986, v991, v991⟩,
  ⟨11147247113, 11147247115, v1013, v1013⟩,
  ⟨11148086418, 11148086420, v1030, v1030⟩,
  ⟨11149183283, 11149183285, v1053, v1053⟩,
  ⟨11150474922, 11150474924, v1079, v1079⟩,
  ⟨11151365610, 11151365612, v1097, v1097⟩]
def setOfPairs6 : List Pair := [
  ⟨11151792022, 11151792024, v1106, v1106⟩,
  ⟨11152832518, 11152832520, v1127, v1127⟩,
  ⟨11153725720, 11153725722, v1145, v1145⟩,
  ⟨11154173630, 11154173632, v1154, v1154⟩,
  ⟨11155571749, 11155571751, v1183, v1183⟩,
  ⟨11156447626, 11156447628, v1200, v1200⟩,
  ⟨11157059868, 11157059870, v1213, v1213⟩,
  ⟨11157666137, 11157666139, v1225, v1225⟩,
  ⟨11158695255, 11158695257, v1246, v1246⟩,
  ⟨11160078722, 11160078724, v1274, v1274⟩]
def setOfPairs7 : List Pair := [
  ⟨11161240875, 11161240877, v1298, v1298⟩,
  ⟨11161768999, 11161769001, v1309, v1309⟩,
  ⟨11162429217, 11162429219, v1322, v1322⟩,
  ⟨11163536169, 11163536171, v1345, v1345⟩,
  ⟨11164448439, 11164448441, v1363, v1363⟩,
  ⟨11164907046, 11164907048, v1372, v1372⟩,
  ⟨11165435664, 11165435666, v1383, v1383⟩,
  ⟨11166981045, 11166981047, v1415, v1415⟩,
  ⟨11167754561, 11167754563, v1430, v1430⟩,
  ⟨11169045814, 11169045816, v1457, v1457⟩]
def setOfPairs8 : List Pair := [
  ⟨11169655731, 11169655733, v1469, v1469⟩,
  ⟨11170648855, 11170648857, v1489, v1489⟩,
  ⟨11171150043, 11171150045, v1499, v1499⟩,
  ⟨11172509823, 11172509825, v1527, v1527⟩,
  ⟨11173202527, 11173202529, v1541, v1541⟩,
  ⟨11174109050, 11174109052, v1560, v1560⟩,
  ⟨11174991557, 11174991559, v1578, v1578⟩,
  ⟨11175271924, 11175271926, v1583, v1583⟩,
  ⟨11176584252, 11176584254, v1610, v1610⟩,
  ⟨11177333155, 11177333157, v1625, v1625⟩]
def setOfPairs9 : List Pair := [
  ⟨11178424698, 11178424700, v1647, v1647⟩,
  ⟨11179759121, 11179759123, v1675, v1675⟩,
  ⟨11180603453, 11180603455, v1692, v1692⟩,
  ⟨11181441627, 11181441629, v1709, v1709⟩,
  ⟨11181910013, 11181910015, v1718, v1718⟩,
  ⟨11182437288, 11182437290, v1729, v1729⟩,
  ⟨11183698318, 11183698320, v1755, v1755⟩,
  ⟨11184679939, 11184679941, v1775, v1775⟩,
  ⟨11185440505, 11185440507, v1790, v1790⟩,
  ⟨11186317687, 11186317689, v1808, v1808⟩]
def setOfPairs10 : List Pair := [
  ⟨11187153569, 11187153571, v1825, v1825⟩,
  ⟨11188603443, 11188603445, v1855, v1855⟩,
  ⟨11188962405, 11188962407, v1862, v1862⟩,
  ⟨11190110972, 11190110974, v1885, v1885⟩,
  ⟨11190935051, 11190935053, v1902, v1902⟩,
  ⟨11192078920, 11192078922, v1925, v1925⟩,
  ⟨11192550197, 11192550199, v1935, v1935⟩,
  ⟨11193543401, 11193543403, v1955, v1955⟩,
  ⟨11194170301, 11194170303, v1968, v1968⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108]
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
private theorem signs : data.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by
  simp only [data,List.all_append,signsPart0,signsPart1,signsPart2,signsPart3,signsPart4,signsPart5,signsPart6,signsPart7,signsPart8,signsPart9,signsPart10,Bool.true_and]

def raw : List (Nat × Nat) := [(11098426195,11098426197),
  (11099642102,11099642104),
  (11099892975,11099892977),
  (11101194581,11101194583),
  (11102699463,11102699465),
  (11103422303,11103422305),
  (11104146977,11104146979),
  (11104608724,11104608726),
  (11105717589,11105717591),
  (11106973300,11106973302),
  (11107582198,11107582200),
  (11108282847,11108282849),
  (11109119634,11109119636),
  (11110172668,11110172670),
  (11110614313,11110614315),
  (11112200668,11112200670),
  (11113104220,11113104222),
  (11113999808,11113999810),
  (11114948746,11114948748),
  (11115559536,11115559538),
  (11116409148,11116409150),
  (11116955875,11116955877),
  (11117846215,11117846217),
  (11119036438,11119036440),
  (11120166666,11120166668),
  (11120764998,11120765000),
  (11121606639,11121606641),
  (11123038986,11123038988),
  (11123619182,11123619184),
  (11124230371,11124230373),
  (11125473093,11125473095),
  (11126280638,11126280640),
  (11127003116,11127003118),
  (11127861001,11127861003),
  (11128620090,11128620092),
  (11129028494,11129028496),
  (11130892700,11130892702),
  (11131853126,11131853128),
  (11132664864,11132664866),
  (11133461237,11133461239),
  (11133997441,11133997443),
  (11134928633,11134928635),
  (11135768880,11135768882),
  (11136953529,11136953531),
  (11137536030,11137536032),
  (11138215030,11138215032),
  (11139691753,11139691755),
  (11140279717,11140279719),
  (11141352003,11141352005),
  (11141965558,11141965560),
  (11143529920,11143529922),
  (11144283002,11144283004),
  (11144549466,11144549468),
  (11145658084,11145658086),
  (11146163984,11146163986),
  (11147247113,11147247115),
  (11148086418,11148086420),
  (11149183283,11149183285),
  (11150474922,11150474924),
  (11151365610,11151365612),
  (11151792022,11151792024),
  (11152832518,11152832520),
  (11153725720,11153725722),
  (11154173630,11154173632),
  (11155571749,11155571751),
  (11156447626,11156447628),
  (11157059868,11157059870),
  (11157666137,11157666139),
  (11158695255,11158695257),
  (11160078722,11160078724),
  (11161240875,11161240877),
  (11161768999,11161769001),
  (11162429217,11162429219),
  (11163536169,11163536171),
  (11164448439,11164448441),
  (11164907046,11164907048),
  (11165435664,11165435666),
  (11166981045,11166981047),
  (11167754561,11167754563),
  (11169045814,11169045816),
  (11169655731,11169655733),
  (11170648855,11170648857),
  (11171150043,11171150045),
  (11172509823,11172509825),
  (11173202527,11173202529),
  (11174109050,11174109052),
  (11174991557,11174991559),
  (11175271924,11175271926),
  (11176584252,11176584254),
  (11177333155,11177333157),
  (11178424698,11178424700),
  (11179759121,11179759123),
  (11180603453,11180603455),
  (11181441627,11181441629),
  (11181910013,11181910015),
  (11182437288,11182437290),
  (11183698318,11183698320),
  (11184679939,11184679941),
  (11185440505,11185440507),
  (11186317687,11186317689),
  (11187153569,11187153571),
  (11188603443,11188603445),
  (11188962405,11188962407),
  (11190110972,11190110974),
  (11190935051,11190935053),
  (11192078920,11192078922),
  (11192550197,11192550199),
  (11193543401,11193543403),
  (11194170301,11194170303)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G10584.ClosedWindow
