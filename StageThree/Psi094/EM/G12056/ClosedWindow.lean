import Psi094.EM.G12056.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G12056.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G12056.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G12056 Generated.Psi094.EM.G12056.Core Generated.Psi094.EM.G12056.Phase3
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
open Generated.Psi094.EM.G12056.Stencil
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
  ⟨12642515571, 12642515573, v32, v32⟩,
  ⟨12643409425, 12643409427, v50, v50⟩,
  ⟨12644072544, 12644072546, v63, v63⟩,
  ⟨12644567504, 12644567506, v74, v74⟩,
  ⟨12645743237, 12645743239, v97, v97⟩,
  ⟨12646464237, 12646464239, v112, v112⟩,
  ⟨12647091951, 12647091953, v125, v125⟩,
  ⟨12648197224, 12648197226, v147, v147⟩,
  ⟨12648820361, 12648820363, v160, v160⟩,
  ⟨12650113711, 12650113713, v186, v186⟩]
def setOfPairs1 : List Pair := [
  ⟨12650724033, 12650724035, v199, v199⟩,
  ⟨12651692819, 12651692821, v219, v219⟩,
  ⟨12652335680, 12652335682, v232, v232⟩,
  ⟨12654063081, 12654063083, v267, v267⟩,
  ⟨12654350392, 12654350394, v273, v273⟩,
  ⟨12655281719, 12655281721, v292, v292⟩,
  ⟨12656249544, 12656249546, v311, v311⟩,
  ⟨12656723291, 12656723293, v321, v321⟩,
  ⟨12657540360, 12657540362, v337, v337⟩,
  ⟨12658517004, 12658517006, v357, v357⟩]
def setOfPairs2 : List Pair := [
  ⟨12659170641, 12659170643, v371, v371⟩,
  ⟨12660384953, 12660384955, v395, v395⟩,
  ⟨12661712080, 12661712082, v422, v422⟩,
  ⟨12662277415, 12662277417, v434, v434⟩,
  ⟨12663441843, 12663441845, v458, v458⟩,
  ⟨12663708658, 12663708660, v463, v463⟩,
  ⟨12664742941, 12664742943, v484, v484⟩,
  ⟨12665309371, 12665309373, v496, v496⟩,
  ⟨12666935800, 12666935802, v529, v529⟩,
  ⟨12667606662, 12667606664, v542, v542⟩]
def setOfPairs3 : List Pair := [
  ⟨12667770828, 12667770830, v546, v546⟩,
  ⟨12668721798, 12668721800, v565, v565⟩,
  ⟨12669932671, 12669932673, v590, v590⟩,
  ⟨12670938599, 12670938601, v610, v610⟩,
  ⟨12672060928, 12672060930, v633, v633⟩,
  ⟨12672693971, 12672693973, v646, v646⟩,
  ⟨12673759151, 12673759153, v667, v667⟩,
  ⟨12674569642, 12674569644, v684, v684⟩,
  ⟨12675240714, 12675240716, v698, v698⟩,
  ⟨12675708452, 12675708454, v707, v707⟩]
def setOfPairs4 : List Pair := [
  ⟨12676725669, 12676725671, v728, v728⟩,
  ⟨12677561921, 12677561923, v745, v745⟩,
  ⟨12678801789, 12678801791, v770, v770⟩,
  ⟨12679597770, 12679597772, v786, v786⟩,
  ⟨12680716048, 12680716050, v809, v809⟩,
  ⟨12681469935, 12681469937, v824, v824⟩,
  ⟨12682000869, 12682000871, v835, v835⟩,
  ⟨12683233926, 12683233928, v860, v860⟩,
  ⟨12684235621, 12684235623, v881, v881⟩,
  ⟨12684673879, 12684673881, v890, v890⟩]
def setOfPairs5 : List Pair := [
  ⟨12685636208, 12685636210, v909, v909⟩,
  ⟨12686436014, 12686436016, v925, v925⟩,
  ⟨12687496519, 12687496521, v947, v947⟩,
  ⟨12687859246, 12687859248, v954, v954⟩,
  ⟨12688724567, 12688724569, v972, v972⟩,
  ⟨12690516060, 12690516062, v1008, v1008⟩,
  ⟨12691272865, 12691272867, v1024, v1024⟩,
  ⟨12692123959, 12692123961, v1041, v1041⟩,
  ⟨12692690042, 12692690044, v1053, v1053⟩,
  ⟨12693156239, 12693156241, v1062, v1062⟩]
def setOfPairs6 : List Pair := [
  ⟨12694494165, 12694494167, v1089, v1089⟩,
  ⟨12695113269, 12695113271, v1102, v1102⟩,
  ⟨12695892927, 12695892929, v1118, v1118⟩,
  ⟨12697061977, 12697061979, v1142, v1142⟩,
  ⟨12697743329, 12697743331, v1155, v1155⟩,
  ⟨12698618976, 12698618978, v1173, v1173⟩,
  ⟨12699925716, 12699925718, v1200, v1200⟩,
  ⟨12700559429, 12700559431, v1213, v1213⟩,
  ⟨12701253163, 12701253165, v1227, v1227⟩,
  ⟨12702438748, 12702438750, v1251, v1251⟩]
def setOfPairs7 : List Pair := [
  ⟨12703483493, 12703483495, v1272, v1272⟩,
  ⟨12703869045, 12703869047, v1280, v1280⟩,
  ⟨12704929939, 12704929941, v1302, v1302⟩,
  ⟨12705392113, 12705392115, v1311, v1311⟩,
  ⟨12705976332, 12705976334, v1323, v1323⟩,
  ⟨12707360108, 12707360110, v1351, v1351⟩,
  ⟨12708790671, 12708790673, v1380, v1380⟩,
  ⟨12709120624, 12709120626, v1387, v1387⟩,
  ⟨12710303399, 12710303401, v1411, v1411⟩,
  ⟨12711383329, 12711383331, v1433, v1433⟩]
def setOfPairs8 : List Pair := [
  ⟨12711657204, 12711657206, v1438, v1438⟩,
  ⟨12712549186, 12712549188, v1457, v1457⟩,
  ⟨12713325546, 12713325548, v1472, v1472⟩,
  ⟨12714545225, 12714545227, v1497, v1497⟩,
  ⟨12715266626, 12715266628, v1512, v1512⟩,
  ⟨12716144273, 12716144275, v1530, v1530⟩,
  ⟨12716730207, 12716730209, v1542, v1542⟩,
  ⟨12717752590, 12717752592, v1563, v1563⟩,
  ⟨12718853973, 12718853975, v1585, v1585⟩,
  ⟨12719888889, 12719888891, v1606, v1606⟩]
def setOfPairs9 : List Pair := [
  ⟨12720944457, 12720944459, v1627, v1627⟩,
  ⟨12721614855, 12721614857, v1641, v1641⟩,
  ⟨12722041636, 12722041638, v1650, v1650⟩,
  ⟨12723159811, 12723159813, v1673, v1673⟩,
  ⟨12723774323, 12723774325, v1685, v1685⟩,
  ⟨12724725053, 12724725055, v1704, v1704⟩,
  ⟨12725474804, 12725474806, v1720, v1720⟩,
  ⟨12726299070, 12726299072, v1736, v1736⟩,
  ⟨12728118592, 12728118594, v1773, v1773⟩,
  ⟨12728727272, 12728727274, v1786, v1786⟩]
def setOfPairs10 : List Pair := [
  ⟨12728910249, 12728910251, v1790, v1790⟩,
  ⟨12730251876, 12730251878, v1817, v1817⟩,
  ⟨12730734957, 12730734959, v1827, v1827⟩,
  ⟨12732156818, 12732156820, v1856, v1856⟩,
  ⟨12732759450, 12732759452, v1868, v1868⟩,
  ⟨12733510823, 12733510825, v1883, v1883⟩,
  ⟨12734257914, 12734257916, v1898, v1898⟩,
  ⟨12735059594, 12735059596, v1915, v1915⟩,
  ⟨12736037733, 12736037735, v1935, v1935⟩,
  ⟨12736872749, 12736872751, v1952, v1952⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109]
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

def raw : List (Nat × Nat) := [(12642515571,12642515573),
  (12643409425,12643409427),
  (12644072544,12644072546),
  (12644567504,12644567506),
  (12645743237,12645743239),
  (12646464237,12646464239),
  (12647091951,12647091953),
  (12648197224,12648197226),
  (12648820361,12648820363),
  (12650113711,12650113713),
  (12650724033,12650724035),
  (12651692819,12651692821),
  (12652335680,12652335682),
  (12654063081,12654063083),
  (12654350392,12654350394),
  (12655281719,12655281721),
  (12656249544,12656249546),
  (12656723291,12656723293),
  (12657540360,12657540362),
  (12658517004,12658517006),
  (12659170641,12659170643),
  (12660384953,12660384955),
  (12661712080,12661712082),
  (12662277415,12662277417),
  (12663441843,12663441845),
  (12663708658,12663708660),
  (12664742941,12664742943),
  (12665309371,12665309373),
  (12666935800,12666935802),
  (12667606662,12667606664),
  (12667770828,12667770830),
  (12668721798,12668721800),
  (12669932671,12669932673),
  (12670938599,12670938601),
  (12672060928,12672060930),
  (12672693971,12672693973),
  (12673759151,12673759153),
  (12674569642,12674569644),
  (12675240714,12675240716),
  (12675708452,12675708454),
  (12676725669,12676725671),
  (12677561921,12677561923),
  (12678801789,12678801791),
  (12679597770,12679597772),
  (12680716048,12680716050),
  (12681469935,12681469937),
  (12682000869,12682000871),
  (12683233926,12683233928),
  (12684235621,12684235623),
  (12684673879,12684673881),
  (12685636208,12685636210),
  (12686436014,12686436016),
  (12687496519,12687496521),
  (12687859246,12687859248),
  (12688724567,12688724569),
  (12690516060,12690516062),
  (12691272865,12691272867),
  (12692123959,12692123961),
  (12692690042,12692690044),
  (12693156239,12693156241),
  (12694494165,12694494167),
  (12695113269,12695113271),
  (12695892927,12695892929),
  (12697061977,12697061979),
  (12697743329,12697743331),
  (12698618976,12698618978),
  (12699925716,12699925718),
  (12700559429,12700559431),
  (12701253163,12701253165),
  (12702438748,12702438750),
  (12703483493,12703483495),
  (12703869045,12703869047),
  (12704929939,12704929941),
  (12705392113,12705392115),
  (12705976332,12705976334),
  (12707360108,12707360110),
  (12708790671,12708790673),
  (12709120624,12709120626),
  (12710303399,12710303401),
  (12711383329,12711383331),
  (12711657204,12711657206),
  (12712549186,12712549188),
  (12713325546,12713325548),
  (12714545225,12714545227),
  (12715266626,12715266628),
  (12716144273,12716144275),
  (12716730207,12716730209),
  (12717752590,12717752592),
  (12718853973,12718853975),
  (12719888889,12719888891),
  (12720944457,12720944459),
  (12721614855,12721614857),
  (12722041636,12722041638),
  (12723159811,12723159813),
  (12723774323,12723774325),
  (12724725053,12724725055),
  (12725474804,12725474806),
  (12726299070,12726299072),
  (12728118592,12728118594),
  (12728727272,12728727274),
  (12728910249,12728910251),
  (12730251876,12730251878),
  (12730734957,12730734959),
  (12732156818,12732156820),
  (12732759450,12732759452),
  (12733510823,12733510825),
  (12734257914,12734257916),
  (12735059594,12735059596),
  (12736037733,12736037735),
  (12736872749,12736872751)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G12056.ClosedWindow
