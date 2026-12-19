import Psi094.EM.G15552.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G15552.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G15552.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G15552 Generated.Psi094.EM.G15552.Core Generated.Psi094.EM.G15552.Phase3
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


def anc := _root_.Psi094.Tail.anchor 10 10
open Generated.Psi094.EM.G15552.Stencil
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
  ⟨16307784422, 16307784424, v21, v21⟩,
  ⟨16308637599, 16308637601, v38, v38⟩,
  ⟨16309316971, 16309316973, v52, v52⟩,
  ⟨16310670916, 16310670918, v79, v79⟩,
  ⟨16311053974, 16311053976, v87, v87⟩,
  ⟨16312365724, 16312365726, v114, v114⟩,
  ⟨16313501027, 16313501029, v137, v137⟩,
  ⟨16314170990, 16314170992, v150, v150⟩,
  ⟨16314734816, 16314734818, v162, v162⟩,
  ⟨16315275198, 16315275200, v173, v173⟩]
def setOfPairs1 : List Pair := [
  ⟨16316270906, 16316270908, v193, v193⟩,
  ⟨16316935228, 16316935230, v207, v207⟩,
  ⟨16317950608, 16317950610, v227, v227⟩,
  ⟨16319005781, 16319005783, v249, v249⟩,
  ⟨16319565376, 16319565378, v260, v260⟩,
  ⟨16320772457, 16320772459, v285, v285⟩,
  ⟨16321662432, 16321662434, v303, v303⟩,
  ⟨16322327568, 16322327570, v316, v316⟩,
  ⟨16323096286, 16323096288, v332, v332⟩,
  ⟨16324177114, 16324177116, v354, v354⟩]
def setOfPairs2 : List Pair := [
  ⟨16324822743, 16324822745, v367, v367⟩,
  ⟨16325620155, 16325620157, v383, v383⟩,
  ⟨16326706588, 16326706590, v406, v406⟩,
  ⟨16327212494, 16327212496, v416, v416⟩,
  ⟨16327934802, 16327934804, v431, v431⟩,
  ⟨16328277146, 16328277148, v437, v437⟩,
  ⟨16330281440, 16330281442, v478, v478⟩,
  ⟨16331020982, 16331020984, v493, v493⟩,
  ⟨16331860761, 16331860763, v510, v510⟩,
  ⟨16332475540, 16332475542, v523, v523⟩]
def setOfPairs3 : List Pair := [
  ⟨16333162500, 16333162502, v537, v537⟩,
  ⟨16334192424, 16334192426, v558, v558⟩,
  ⟨16334936058, 16334936060, v573, v573⟩,
  ⟨16335428185, 16335428187, v583, v583⟩,
  ⟨16336447894, 16336447896, v604, v604⟩,
  ⟨16337761640, 16337761642, v630, v630⟩,
  ⟨16337963100, 16337963102, v635, v635⟩,
  ⟨16339122754, 16339122756, v658, v658⟩,
  ⟨16340156686, 16340156688, v679, v679⟩,
  ⟨16340728297, 16340728299, v691, v691⟩]
def setOfPairs4 : List Pair := [
  ⟨16341845551, 16341845553, v714, v714⟩,
  ⟨16342734157, 16342734159, v732, v732⟩,
  ⟨16343726689, 16343726691, v752, v752⟩,
  ⟨16344318420, 16344318422, v764, v764⟩,
  ⟨16344622981, 16344622983, v770, v770⟩,
  ⟨16345735404, 16345735406, v793, v793⟩,
  ⟨16346487780, 16346487782, v808, v808⟩,
  ⟨16347330528, 16347330530, v825, v825⟩,
  ⟨16348427311, 16348427313, v847, v847⟩,
  ⟨16349352997, 16349352999, v866, v866⟩]
def setOfPairs5 : List Pair := [
  ⟨16350661868, 16350661870, v893, v893⟩,
  ⟨16351185373, 16351185375, v904, v904⟩,
  ⟨16351645024, 16351645026, v913, v913⟩,
  ⟨16352649278, 16352649280, v933, v933⟩,
  ⟨16353064875, 16353064877, v942, v942⟩,
  ⟨16354720989, 16354720991, v975, v975⟩,
  ⟨16355134558, 16355134560, v984, v984⟩,
  ⟨16355893717, 16355893719, v999, v999⟩,
  ⟨16356464462, 16356464464, v1011, v1011⟩,
  ⟨16357667966, 16357667968, v1035, v1035⟩]
def setOfPairs6 : List Pair := [
  ⟨16358315341, 16358315343, v1049, v1049⟩,
  ⟨16359610909, 16359610911, v1075, v1075⟩,
  ⟨16360666692, 16360666694, v1096, v1096⟩,
  ⟨16361041423, 16361041425, v1104, v1104⟩,
  ⟨16362118851, 16362118853, v1126, v1126⟩,
  ⟨16362793086, 16362793088, v1140, v1140⟩,
  ⟨16363618167, 16363618169, v1156, v1156⟩,
  ⟨16364104493, 16364104495, v1166, v1166⟩,
  ⟨16365103799, 16365103801, v1187, v1187⟩,
  ⟨16365661789, 16365661791, v1198, v1198⟩]
def setOfPairs7 : List Pair := [
  ⟨16367092501, 16367092503, v1227, v1227⟩,
  ⟨16368168298, 16368168300, v1249, v1249⟩,
  ⟨16368829812, 16368829814, v1263, v1263⟩,
  ⟨16369253742, 16369253744, v1271, v1271⟩,
  ⟨16370431829, 16370431831, v1295, v1295⟩,
  ⟨16371533384, 16371533386, v1318, v1318⟩,
  ⟨16371819390, 16371819392, v1323, v1323⟩,
  ⟨16372916690, 16372916692, v1346, v1346⟩,
  ⟨16373809322, 16373809324, v1364, v1364⟩,
  ⟨16374305063, 16374305065, v1374, v1374⟩]
def setOfPairs8 : List Pair := [
  ⟨16375377812, 16375377814, v1396, v1396⟩,
  ⟨16375949787, 16375949789, v1407, v1407⟩,
  ⟨16376647888, 16376647890, v1422, v1422⟩,
  ⟨16378172178, 16378172180, v1453, v1453⟩,
  ⟨16379296465, 16379296467, v1475, v1475⟩,
  ⟨16379740545, 16379740547, v1485, v1485⟩,
  ⟨16380546908, 16380546910, v1501, v1501⟩,
  ⟨16381484122, 16381484124, v1520, v1520⟩,
  ⟨16381831089, 16381831091, v1527, v1527⟩,
  ⟨16382634036, 16382634038, v1543, v1543⟩]
def setOfPairs9 : List Pair := [
  ⟨16383853601, 16383853603, v1568, v1568⟩,
  ⟨16384655484, 16384655486, v1585, v1585⟩,
  ⟨16385409152, 16385409154, v1600, v1600⟩,
  ⟨16386044962, 16386044964, v1613, v1613⟩,
  ⟨16387458112, 16387458114, v1642, v1642⟩,
  ⟨16388296078, 16388296080, v1659, v1659⟩,
  ⟨16388851171, 16388851173, v1670, v1670⟩,
  ⟨16389512916, 16389512918, v1683, v1683⟩,
  ⟨16391018521, 16391018523, v1714, v1714⟩,
  ⟨16391423826, 16391423828, v1722, v1722⟩]
def setOfPairs10 : List Pair := [
  ⟨16392416252, 16392416254, v1742, v1742⟩,
  ⟨16392962546, 16392962548, v1754, v1754⟩,
  ⟨16393455774, 16393455776, v1764, v1764⟩,
  ⟨16394411997, 16394411999, v1783, v1783⟩,
  ⟨16395493211, 16395493213, v1805, v1805⟩,
  ⟨16396692199, 16396692201, v1829, v1829⟩,
  ⟨16397569347, 16397569349, v1847, v1847⟩,
  ⟨16398359152, 16398359154, v1863, v1863⟩,
  ⟨16399265529, 16399265531, v1882, v1882⟩,
  ⟨16399599348, 16399599350, v1889, v1889⟩]
def setOfPairs11 : List Pair := [
  ⟨16400682360, 16400682362, v1911, v1911⟩,
  ⟨16401413433, 16401413435, v1925, v1925⟩,
  ⟨16402286505, 16402286507, v1943, v1943⟩,
  ⟨16402983300, 16402983302, v1957, v1957⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111, 112, 112, 113, 113]
private theorem covered : covers (bank0 ++ bank1 ++ bank2 ++ bank3 ++ bank4 ++ bank5 ++ bank6 ++ bank7 ++ bank8 ++ bank9) keys (runs data) = true := by decide +kernel
private theorem samples : certified (sampleOK cert epsGrid48) (runs data) :=
  covers_sound covered (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append bank0_ok bank1_ok) bank2_ok) bank3_ok) bank4_ok) bank5_ok) bank6_ok) bank7_ok) bank8_ok) bank9_ok)
private theorem signsPart0 : setOfPairs0.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart1 : setOfPairs1.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart2 : setOfPairs2.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart3 : setOfPairs3.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart4 : setOfPairs4.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart5 : setOfPairs5.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart6 : setOfPairs6.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart7 : setOfPairs7.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart8 : setOfPairs8.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart9 : setOfPairs9.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart10 : setOfPairs10.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart11 : setOfPairs11.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signs : data.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by
  simp only [data,List.all_append,signsPart0,signsPart1,signsPart2,signsPart3,signsPart4,signsPart5,signsPart6,signsPart7,signsPart8,signsPart9,signsPart10,signsPart11,Bool.true_and]

def raw : List (Nat × Nat) := [(16307784422,16307784424),
  (16308637599,16308637601),
  (16309316971,16309316973),
  (16310670916,16310670918),
  (16311053974,16311053976),
  (16312365724,16312365726),
  (16313501027,16313501029),
  (16314170990,16314170992),
  (16314734816,16314734818),
  (16315275198,16315275200),
  (16316270906,16316270908),
  (16316935228,16316935230),
  (16317950608,16317950610),
  (16319005781,16319005783),
  (16319565376,16319565378),
  (16320772457,16320772459),
  (16321662432,16321662434),
  (16322327568,16322327570),
  (16323096286,16323096288),
  (16324177114,16324177116),
  (16324822743,16324822745),
  (16325620155,16325620157),
  (16326706588,16326706590),
  (16327212494,16327212496),
  (16327934802,16327934804),
  (16328277146,16328277148),
  (16330281440,16330281442),
  (16331020982,16331020984),
  (16331860761,16331860763),
  (16332475540,16332475542),
  (16333162500,16333162502),
  (16334192424,16334192426),
  (16334936058,16334936060),
  (16335428185,16335428187),
  (16336447894,16336447896),
  (16337761640,16337761642),
  (16337963100,16337963102),
  (16339122754,16339122756),
  (16340156686,16340156688),
  (16340728297,16340728299),
  (16341845551,16341845553),
  (16342734157,16342734159),
  (16343726689,16343726691),
  (16344318420,16344318422),
  (16344622981,16344622983),
  (16345735404,16345735406),
  (16346487780,16346487782),
  (16347330528,16347330530),
  (16348427311,16348427313),
  (16349352997,16349352999),
  (16350661868,16350661870),
  (16351185373,16351185375),
  (16351645024,16351645026),
  (16352649278,16352649280),
  (16353064875,16353064877),
  (16354720989,16354720991),
  (16355134558,16355134560),
  (16355893717,16355893719),
  (16356464462,16356464464),
  (16357667966,16357667968),
  (16358315341,16358315343),
  (16359610909,16359610911),
  (16360666692,16360666694),
  (16361041423,16361041425),
  (16362118851,16362118853),
  (16362793086,16362793088),
  (16363618167,16363618169),
  (16364104493,16364104495),
  (16365103799,16365103801),
  (16365661789,16365661791),
  (16367092501,16367092503),
  (16368168298,16368168300),
  (16368829812,16368829814),
  (16369253742,16369253744),
  (16370431829,16370431831),
  (16371533384,16371533386),
  (16371819390,16371819392),
  (16372916690,16372916692),
  (16373809322,16373809324),
  (16374305063,16374305065),
  (16375377812,16375377814),
  (16375949787,16375949789),
  (16376647888,16376647890),
  (16378172178,16378172180),
  (16379296465,16379296467),
  (16379740545,16379740547),
  (16380546908,16380546910),
  (16381484122,16381484124),
  (16381831089,16381831091),
  (16382634036,16382634038),
  (16383853601,16383853603),
  (16384655484,16384655486),
  (16385409152,16385409154),
  (16386044962,16386044964),
  (16387458112,16387458114),
  (16388296078,16388296080),
  (16388851171,16388851173),
  (16389512916,16389512918),
  (16391018521,16391018523),
  (16391423826,16391423828),
  (16392416252,16392416254),
  (16392962546,16392962548),
  (16393455774,16393455776),
  (16394411997,16394411999),
  (16395493211,16395493213),
  (16396692199,16396692201),
  (16397569347,16397569349),
  (16398359152,16398359154),
  (16399265529,16399265531),
  (16399599348,16399599350),
  (16400682360,16400682362),
  (16401413433,16401413435),
  (16402286505,16402286507),
  (16402983300,16402983302)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G15552.ClosedWindow
