import Psi094.EM.G9940.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G9940.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G9940.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G9940 Generated.Psi094.EM.G9940.Core Generated.Psi094.EM.G9940.Phase3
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


def anc := _root_.Psi094.Tail.anchor 23 1
open Generated.Psi094.EM.G9940.Stencil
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
  ⟨10422905929, 10422905931, v15, v15⟩,
  ⟨10423679958, 10423679960, v31, v31⟩,
  ⟨10424418811, 10424418813, v46, v46⟩,
  ⟨10425453366, 10425453368, v67, v67⟩,
  ⟨10425883145, 10425883147, v76, v76⟩,
  ⟨10427245236, 10427245238, v103, v103⟩,
  ⟨10428261775, 10428261777, v124, v124⟩,
  ⟨10429230060, 10429230062, v144, v144⟩,
  ⟨10430253239, 10430253241, v165, v165⟩,
  ⟨10430805286, 10430805288, v176, v176⟩]
def setOfPairs1 : List Pair := [
  ⟨10432012137, 10432012139, v200, v200⟩,
  ⟨10432390626, 10432390628, v208, v208⟩,
  ⟨10433321670, 10433321672, v227, v227⟩,
  ⟨10433749419, 10433749421, v236, v236⟩,
  ⟨10435331216, 10435331218, v268, v268⟩,
  ⟨10436324226, 10436324228, v288, v288⟩,
  ⟨10437385815, 10437385817, v310, v310⟩,
  ⟨10437716957, 10437716959, v316, v316⟩,
  ⟨10439333283, 10439333285, v349, v349⟩,
  ⟨10439694311, 10439694313, v357, v357⟩]
def setOfPairs2 : List Pair := [
  ⟨10440472148, 10440472150, v372, v372⟩,
  ⟨10441728195, 10441728197, v398, v398⟩,
  ⟨10442401065, 10442401067, v412, v412⟩,
  ⟨10443306289, 10443306291, v430, v430⟩,
  ⟨10444126662, 10444126664, v447, v447⟩,
  ⟨10444715115, 10444715117, v459, v459⟩,
  ⟨10445673849, 10445673851, v478, v478⟩,
  ⟨10447305500, 10447305502, v511, v511⟩,
  ⟨10448174073, 10448174075, v529, v529⟩,
  ⟨10448890462, 10448890464, v544, v544⟩]
def setOfPairs3 : List Pair := [
  ⟨10449821197, 10449821199, v563, v563⟩,
  ⟨10450326747, 10450326749, v573, v573⟩,
  ⟨10451016842, 10451016844, v587, v587⟩,
  ⟨10452271076, 10452271078, v612, v612⟩,
  ⟨10453289136, 10453289138, v633, v633⟩,
  ⟨10453579860, 10453579862, v639, v639⟩,
  ⟨10454901309, 10454901311, v666, v666⟩,
  ⟨10456179683, 10456179685, v692, v692⟩,
  ⟨10456815462, 10456815464, v705, v705⟩,
  ⟨10457569904, 10457569906, v720, v720⟩]
def setOfPairs4 : List Pair := [
  ⟨10458484460, 10458484462, v739, v739⟩,
  ⟨10459739741, 10459739743, v764, v764⟩,
  ⟨10460674337, 10460674339, v783, v783⟩,
  ⟨10461177467, 10461177469, v794, v794⟩,
  ⟨10461597318, 10461597320, v802, v802⟩,
  ⟨10463040263, 10463040265, v832, v832⟩,
  ⟨10463346885, 10463346887, v838, v838⟩,
  ⟨10464672989, 10464672991, v865, v865⟩,
  ⟨10466182117, 10466182119, v896, v896⟩,
  ⟨10466708518, 10466708520, v906, v906⟩]
def setOfPairs5 : List Pair := [
  ⟨10467654104, 10467654106, v925, v925⟩,
  ⟨10468514083, 10468514085, v943, v943⟩,
  ⟨10469142909, 10469142911, v956, v956⟩,
  ⟨10470102269, 10470102271, v975, v975⟩,
  ⟨10470687212, 10470687214, v987, v987⟩,
  ⟨10472108759, 10472108761, v1016, v1016⟩,
  ⟨10472865063, 10472865065, v1031, v1031⟩,
  ⟨10473505440, 10473505442, v1045, v1045⟩,
  ⟨10474365421, 10474365423, v1062, v1062⟩,
  ⟨10475515761, 10475515763, v1085, v1085⟩]
def setOfPairs6 : List Pair := [
  ⟨10476790366, 10476790368, v1111, v1111⟩,
  ⟨10477636838, 10477636840, v1129, v1129⟩,
  ⟨10478142245, 10478142247, v1139, v1139⟩,
  ⟨10479119313, 10479119315, v1159, v1159⟩,
  ⟨10480118750, 10480118752, v1179, v1179⟩,
  ⟨10480716978, 10480716980, v1191, v1191⟩,
  ⟨10481436963, 10481436965, v1206, v1206⟩,
  ⟨10482149683, 10482149685, v1220, v1220⟩,
  ⟨10483762315, 10483762317, v1253, v1253⟩,
  ⟨10484554553, 10484554555, v1269, v1269⟩]
def setOfPairs7 : List Pair := [
  ⟨10485828519, 10485828521, v1295, v1295⟩,
  ⟨10486443510, 10486443512, v1308, v1308⟩,
  ⟨10486722779, 10486722781, v1313, v1313⟩,
  ⟨10488149832, 10488149834, v1342, v1342⟩,
  ⟨10488885099, 10488885101, v1357, v1357⟩,
  ⟨10490003643, 10490003645, v1380, v1380⟩,
  ⟨10490666710, 10490666712, v1394, v1394⟩,
  ⟨10491328285, 10491328287, v1407, v1407⟩,
  ⟨10492106775, 10492106777, v1423, v1423⟩,
  ⟨10493491020, 10493491022, v1451, v1451⟩]
def setOfPairs8 : List Pair := [
  ⟨10494184516, 10494184518, v1465, v1465⟩,
  ⟨10495301270, 10495301272, v1488, v1488⟩,
  ⟨10496661268, 10496661270, v1516, v1516⟩,
  ⟨10497146638, 10497146640, v1525, v1525⟩,
  ⟨10497872774, 10497872776, v1540, v1540⟩,
  ⟨10498446065, 10498446067, v1552, v1552⟩,
  ⟨10499426160, 10499426162, v1572, v1572⟩,
  ⟨10500268946, 10500268948, v1589, v1589⟩,
  ⟨10501546727, 10501546729, v1615, v1615⟩,
  ⟨10502129277, 10502129279, v1627, v1627⟩]
def setOfPairs9 : List Pair := [
  ⟨10503224566, 10503224568, v1649, v1649⟩,
  ⟨10504454648, 10504454650, v1674, v1674⟩,
  ⟨10505033593, 10505033595, v1686, v1686⟩,
  ⟨10505809981, 10505809983, v1702, v1702⟩,
  ⟨10507078861, 10507078863, v1728, v1728⟩,
  ⟨10507581382, 10507581384, v1738, v1738⟩,
  ⟨10508706175, 10508706177, v1761, v1761⟩,
  ⟨10509449402, 10509449404, v1776, v1776⟩,
  ⟨10510220856, 10510220858, v1791, v1791⟩,
  ⟨10510995805, 10510995807, v1807, v1807⟩]
def setOfPairs10 : List Pair := [
  ⟨10511490057, 10511490059, v1817, v1817⟩,
  ⟨10513582274, 10513582276, v1860, v1860⟩,
  ⟨10514422631, 10514422633, v1877, v1877⟩,
  ⟨10514798684, 10514798686, v1885, v1885⟩,
  ⟨10515762371, 10515762373, v1904, v1904⟩,
  ⟨10516620928, 10516620930, v1922, v1922⟩,
  ⟨10517643992, 10517643994, v1943, v1943⟩,
  ⟨10518001531, 10518001533, v1950, v1950⟩]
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

def raw : List (Nat × Nat) := [(10422905929,10422905931),
  (10423679958,10423679960),
  (10424418811,10424418813),
  (10425453366,10425453368),
  (10425883145,10425883147),
  (10427245236,10427245238),
  (10428261775,10428261777),
  (10429230060,10429230062),
  (10430253239,10430253241),
  (10430805286,10430805288),
  (10432012137,10432012139),
  (10432390626,10432390628),
  (10433321670,10433321672),
  (10433749419,10433749421),
  (10435331216,10435331218),
  (10436324226,10436324228),
  (10437385815,10437385817),
  (10437716957,10437716959),
  (10439333283,10439333285),
  (10439694311,10439694313),
  (10440472148,10440472150),
  (10441728195,10441728197),
  (10442401065,10442401067),
  (10443306289,10443306291),
  (10444126662,10444126664),
  (10444715115,10444715117),
  (10445673849,10445673851),
  (10447305500,10447305502),
  (10448174073,10448174075),
  (10448890462,10448890464),
  (10449821197,10449821199),
  (10450326747,10450326749),
  (10451016842,10451016844),
  (10452271076,10452271078),
  (10453289136,10453289138),
  (10453579860,10453579862),
  (10454901309,10454901311),
  (10456179683,10456179685),
  (10456815462,10456815464),
  (10457569904,10457569906),
  (10458484460,10458484462),
  (10459739741,10459739743),
  (10460674337,10460674339),
  (10461177467,10461177469),
  (10461597318,10461597320),
  (10463040263,10463040265),
  (10463346885,10463346887),
  (10464672989,10464672991),
  (10466182117,10466182119),
  (10466708518,10466708520),
  (10467654104,10467654106),
  (10468514083,10468514085),
  (10469142909,10469142911),
  (10470102269,10470102271),
  (10470687212,10470687214),
  (10472108759,10472108761),
  (10472865063,10472865065),
  (10473505440,10473505442),
  (10474365421,10474365423),
  (10475515761,10475515763),
  (10476790366,10476790368),
  (10477636838,10477636840),
  (10478142245,10478142247),
  (10479119313,10479119315),
  (10480118750,10480118752),
  (10480716978,10480716980),
  (10481436963,10481436965),
  (10482149683,10482149685),
  (10483762315,10483762317),
  (10484554553,10484554555),
  (10485828519,10485828521),
  (10486443510,10486443512),
  (10486722779,10486722781),
  (10488149832,10488149834),
  (10488885099,10488885101),
  (10490003643,10490003645),
  (10490666710,10490666712),
  (10491328285,10491328287),
  (10492106775,10492106777),
  (10493491020,10493491022),
  (10494184516,10494184518),
  (10495301270,10495301272),
  (10496661268,10496661270),
  (10497146638,10497146640),
  (10497872774,10497872776),
  (10498446065,10498446067),
  (10499426160,10499426162),
  (10500268946,10500268948),
  (10501546727,10501546729),
  (10502129277,10502129279),
  (10503224566,10503224568),
  (10504454648,10504454650),
  (10505033593,10505033595),
  (10505809981,10505809983),
  (10507078861,10507078863),
  (10507581382,10507581384),
  (10508706175,10508706177),
  (10509449402,10509449404),
  (10510220856,10510220858),
  (10510995805,10510995807),
  (10511490057,10511490059),
  (10513582274,10513582276),
  (10514422631,10514422633),
  (10514798684,10514798686),
  (10515762371,10515762373),
  (10516620928,10516620930),
  (10517643992,10517643994),
  (10518001531,10518001533)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G9940.ClosedWindow
