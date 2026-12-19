import Psi094.EM.G10768.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G10768.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G10768.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G10768 Generated.Psi094.EM.G10768.Core Generated.Psi094.EM.G10768.Phase3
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


def anc := _root_.Psi094.Tail.anchor 1 15
open Generated.Psi094.EM.G10768.Stencil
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
  ⟨11291547116, 11291547118, v24, v24⟩,
  ⟨11293234569, 11293234571, v58, v58⟩,
  ⟨11293501708, 11293501710, v63, v63⟩,
  ⟨11294757306, 11294757308, v89, v89⟩,
  ⟨11295594684, 11295594686, v106, v106⟩,
  ⟨11296311219, 11296311221, v121, v121⟩,
  ⟨11296691024, 11296691026, v128, v128⟩,
  ⟨11297622931, 11297622933, v147, v147⟩,
  ⟨11298946953, 11298946955, v174, v174⟩,
  ⟨11299992391, 11299992393, v195, v195⟩]
def setOfPairs1 : List Pair := [
  ⟨11300268089, 11300268091, v201, v201⟩,
  ⟨11301317181, 11301317183, v222, v222⟩,
  ⟨11302732976, 11302732978, v251, v251⟩,
  ⟨11303279394, 11303279396, v262, v262⟩,
  ⟨11304277509, 11304277511, v283, v283⟩,
  ⟨11305337801, 11305337803, v304, v304⟩,
  ⟨11305886687, 11305886689, v315, v315⟩,
  ⟨11307001325, 11307001327, v338, v338⟩,
  ⟨11307797407, 11307797409, v354, v354⟩,
  ⟨11308023810, 11308023812, v359, v359⟩]
def setOfPairs2 : List Pair := [
  ⟨11309299010, 11309299012, v385, v385⟩,
  ⟨11309928050, 11309928052, v398, v398⟩,
  ⟨11311609294, 11311609296, v432, v432⟩,
  ⟨11312601213, 11312601215, v452, v452⟩,
  ⟨11313225996, 11313225998, v465, v465⟩,
  ⟨11313804765, 11313804767, v476, v476⟩,
  ⟨11314553153, 11314553155, v492, v492⟩,
  ⟨11315938380, 11315938382, v520, v520⟩,
  ⟨11316449353, 11316449355, v530, v530⟩,
  ⟨11317269987, 11317269989, v547, v547⟩]
def setOfPairs3 : List Pair := [
  ⟨11318397802, 11318397804, v570, v570⟩,
  ⟨11318859378, 11318859380, v579, v579⟩,
  ⟨11320126752, 11320126754, v605, v605⟩,
  ⟨11320943333, 11320943335, v622, v622⟩,
  ⟨11321677396, 11321677398, v637, v637⟩,
  ⟨11323321370, 11323321372, v670, v670⟩,
  ⟨11324006775, 11324006777, v684, v684⟩,
  ⟨11324383113, 11324383115, v692, v692⟩,
  ⟨11325457452, 11325457454, v714, v714⟩,
  ⟨11326132061, 11326132063, v727, v727⟩]
def setOfPairs4 : List Pair := [
  ⟨11326840295, 11326840297, v742, v742⟩,
  ⟨11327757931, 11327757933, v760, v760⟩,
  ⟨11328918371, 11328918373, v784, v784⟩,
  ⟨11329881324, 11329881326, v804, v804⟩,
  ⟨11330822188, 11330822190, v823, v823⟩,
  ⟨11331906332, 11331906334, v845, v845⟩,
  ⟨11332562303, 11332562305, v858, v858⟩,
  ⟨11333337113, 11333337115, v874, v874⟩,
  ⟨11334108343, 11334108345, v890, v890⟩,
  ⟨11335160142, 11335160144, v911, v911⟩]
def setOfPairs5 : List Pair := [
  ⟨11336234674, 11336234676, v933, v933⟩,
  ⟨11336944478, 11336944480, v947, v947⟩,
  ⟨11337541721, 11337541723, v959, v959⟩,
  ⟨11338011516, 11338011518, v969, v969⟩,
  ⟨11339483345, 11339483347, v999, v999⟩,
  ⟨11341077235, 11341077237, v1031, v1031⟩,
  ⟨11341301270, 11341301272, v1036, v1036⟩,
  ⟨11342383409, 11342383411, v1058, v1058⟩,
  ⟨11343293256, 11343293258, v1076, v1076⟩,
  ⟨11343988735, 11343988737, v1091, v1091⟩]
def setOfPairs6 : List Pair := [
  ⟨11344665995, 11344665997, v1104, v1104⟩,
  ⟨11345464789, 11345464791, v1121, v1121⟩,
  ⟨11346469464, 11346469466, v1141, v1141⟩,
  ⟨11347411317, 11347411319, v1160, v1160⟩,
  ⟨11348365921, 11348365923, v1180, v1180⟩,
  ⟨11349603554, 11349603556, v1205, v1205⟩,
  ⟨11349979520, 11349979522, v1212, v1212⟩,
  ⟨11351236035, 11351236037, v1238, v1238⟩,
  ⟨11351777923, 11351777925, v1249, v1249⟩,
  ⟨11353263760, 11353263762, v1279, v1279⟩]
def setOfPairs7 : List Pair := [
  ⟨11353842929, 11353842931, v1291, v1291⟩,
  ⟨11354620332, 11354620334, v1307, v1307⟩,
  ⟨11354931022, 11354931024, v1313, v1313⟩,
  ⟨11356473731, 11356473733, v1345, v1345⟩,
  ⟨11356923564, 11356923566, v1354, v1354⟩,
  ⟨11357662388, 11357662390, v1369, v1369⟩,
  ⟨11359238422, 11359238424, v1401, v1401⟩,
  ⟨11360562734, 11360562736, v1428, v1428⟩,
  ⟨11360804117, 11360804119, v1433, v1433⟩,
  ⟨11361742136, 11361742138, v1452, v1452⟩]
def setOfPairs8 : List Pair := [
  ⟨11362533659, 11362533661, v1468, v1468⟩,
  ⟨11362999843, 11362999845, v1477, v1477⟩,
  ⟨11364443503, 11364443505, v1507, v1507⟩,
  ⟨11365209460, 11365209462, v1522, v1522⟩,
  ⟨11365885507, 11365885509, v1536, v1536⟩,
  ⟨11366830069, 11366830071, v1555, v1555⟩,
  ⟨11367721155, 11367721157, v1573, v1573⟩,
  ⟨11368643523, 11368643525, v1592, v1592⟩,
  ⟨11370000990, 11370000992, v1620, v1620⟩,
  ⟨11370552886, 11370552888, v1631, v1631⟩]
def setOfPairs9 : List Pair := [
  ⟨11371449734, 11371449736, v1649, v1649⟩,
  ⟨11372578883, 11372578885, v1672, v1672⟩,
  ⟨11373104793, 11373104795, v1683, v1683⟩,
  ⟨11374009214, 11374009216, v1701, v1701⟩,
  ⟨11374795856, 11374795858, v1717, v1717⟩,
  ⟨11374973494, 11374973496, v1721, v1721⟩,
  ⟨11376767834, 11376767836, v1757, v1757⟩,
  ⟨11377815207, 11377815209, v1779, v1779⟩,
  ⟨11378707710, 11378707712, v1797, v1797⟩,
  ⟨11379314855, 11379314857, v1809, v1809⟩]
def setOfPairs10 : List Pair := [
  ⟨11380315940, 11380315942, v1830, v1830⟩,
  ⟨11381335579, 11381335581, v1850, v1850⟩,
  ⟨11381738153, 11381738155, v1859, v1859⟩,
  ⟨11382819012, 11382819014, v1881, v1881⟩,
  ⟨11383913667, 11383913669, v1903, v1903⟩,
  ⟨11384468099, 11384468101, v1914, v1914⟩,
  ⟨11385514188, 11385514190, v1935, v1935⟩,
  ⟨11385924066, 11385924068, v1944, v1944⟩,
  ⟨11387256234, 11387256236, v1971, v1971⟩]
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

def raw : List (Nat × Nat) := [(11291547116,11291547118),
  (11293234569,11293234571),
  (11293501708,11293501710),
  (11294757306,11294757308),
  (11295594684,11295594686),
  (11296311219,11296311221),
  (11296691024,11296691026),
  (11297622931,11297622933),
  (11298946953,11298946955),
  (11299992391,11299992393),
  (11300268089,11300268091),
  (11301317181,11301317183),
  (11302732976,11302732978),
  (11303279394,11303279396),
  (11304277509,11304277511),
  (11305337801,11305337803),
  (11305886687,11305886689),
  (11307001325,11307001327),
  (11307797407,11307797409),
  (11308023810,11308023812),
  (11309299010,11309299012),
  (11309928050,11309928052),
  (11311609294,11311609296),
  (11312601213,11312601215),
  (11313225996,11313225998),
  (11313804765,11313804767),
  (11314553153,11314553155),
  (11315938380,11315938382),
  (11316449353,11316449355),
  (11317269987,11317269989),
  (11318397802,11318397804),
  (11318859378,11318859380),
  (11320126752,11320126754),
  (11320943333,11320943335),
  (11321677396,11321677398),
  (11323321370,11323321372),
  (11324006775,11324006777),
  (11324383113,11324383115),
  (11325457452,11325457454),
  (11326132061,11326132063),
  (11326840295,11326840297),
  (11327757931,11327757933),
  (11328918371,11328918373),
  (11329881324,11329881326),
  (11330822188,11330822190),
  (11331906332,11331906334),
  (11332562303,11332562305),
  (11333337113,11333337115),
  (11334108343,11334108345),
  (11335160142,11335160144),
  (11336234674,11336234676),
  (11336944478,11336944480),
  (11337541721,11337541723),
  (11338011516,11338011518),
  (11339483345,11339483347),
  (11341077235,11341077237),
  (11341301270,11341301272),
  (11342383409,11342383411),
  (11343293256,11343293258),
  (11343988735,11343988737),
  (11344665995,11344665997),
  (11345464789,11345464791),
  (11346469464,11346469466),
  (11347411317,11347411319),
  (11348365921,11348365923),
  (11349603554,11349603556),
  (11349979520,11349979522),
  (11351236035,11351236037),
  (11351777923,11351777925),
  (11353263760,11353263762),
  (11353842929,11353842931),
  (11354620332,11354620334),
  (11354931022,11354931024),
  (11356473731,11356473733),
  (11356923564,11356923566),
  (11357662388,11357662390),
  (11359238422,11359238424),
  (11360562734,11360562736),
  (11360804117,11360804119),
  (11361742136,11361742138),
  (11362533659,11362533661),
  (11362999843,11362999845),
  (11364443503,11364443505),
  (11365209460,11365209462),
  (11365885507,11365885509),
  (11366830069,11366830071),
  (11367721155,11367721157),
  (11368643523,11368643525),
  (11370000990,11370000992),
  (11370552886,11370552888),
  (11371449734,11371449736),
  (11372578883,11372578885),
  (11373104793,11373104795),
  (11374009214,11374009216),
  (11374795856,11374795858),
  (11374973494,11374973496),
  (11376767834,11376767836),
  (11377815207,11377815209),
  (11378707710,11378707712),
  (11379314855,11379314857),
  (11380315940,11380315942),
  (11381335579,11381335581),
  (11381738153,11381738155),
  (11382819012,11382819014),
  (11383913667,11383913669),
  (11384468099,11384468101),
  (11385514188,11385514190),
  (11385924066,11385924068),
  (11387256234,11387256236)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G10768.ClosedWindow
