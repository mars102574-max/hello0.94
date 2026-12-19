import Psi094.EM.G11136.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G11136.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G11136.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G11136 Generated.Psi094.EM.G11136.Core Generated.Psi094.EM.G11136.Phase3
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


def anc := _root_.Psi094.Tail.anchor 17 5
open Generated.Psi094.EM.G11136.Stencil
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
  ⟨11677774173, 11677774175, v31, v31⟩,
  ⟨11678260395, 11678260397, v41, v41⟩,
  ⟨11679287462, 11679287464, v62, v62⟩,
  ⟨11679772673, 11679772675, v71, v71⟩,
  ⟨11680926415, 11680926417, v95, v95⟩,
  ⟨11681725617, 11681725619, v111, v111⟩,
  ⟨11683458503, 11683458505, v146, v146⟩,
  ⟨11683827122, 11683827124, v154, v154⟩,
  ⟨11684879552, 11684879554, v175, v175⟩,
  ⟨11685684172, 11685684174, v192, v192⟩]
def setOfPairs1 : List Pair := [
  ⟨11686081051, 11686081053, v200, v200⟩,
  ⟨11686810739, 11686810741, v215, v215⟩,
  ⟨11688209085, 11688209087, v243, v243⟩,
  ⟨11689090508, 11689090510, v261, v261⟩,
  ⟨11689648199, 11689648201, v272, v272⟩,
  ⟨11690481295, 11690481297, v289, v289⟩,
  ⟨11691907422, 11691907424, v318, v318⟩,
  ⟨11692832136, 11692832138, v337, v337⟩,
  ⟨11693169271, 11693169273, v344, v344⟩,
  ⟨11694392786, 11694392788, v369, v369⟩]
def setOfPairs2 : List Pair := [
  ⟨11695425488, 11695425490, v390, v390⟩,
  ⟨11696299934, 11696299936, v408, v408⟩,
  ⟨11696786150, 11696786152, v418, v418⟩,
  ⟨11697642639, 11697642641, v435, v435⟩,
  ⟨11698395240, 11698395242, v450, v450⟩,
  ⟨11699057438, 11699057440, v464, v464⟩,
  ⟨11700543461, 11700543463, v494, v494⟩,
  ⟨11701716096, 11701716098, v518, v518⟩,
  ⟨11702458612, 11702458614, v533, v533⟩,
  ⟨11703254876, 11703254878, v549, v549⟩]
def setOfPairs3 : List Pair := [
  ⟨11703825002, 11703825004, v561, v561⟩,
  ⟨11704971694, 11704971696, v584, v584⟩,
  ⟨11705658949, 11705658951, v598, v598⟩,
  ⟨11706503311, 11706503313, v615, v615⟩,
  ⟨11707270679, 11707270681, v631, v631⟩,
  ⟨11708612010, 11708612012, v658, v658⟩,
  ⟨11709098608, 11709098610, v668, v668⟩,
  ⟨11709797865, 11709797867, v682, v682⟩,
  ⟨11710961572, 11710961574, v706, v706⟩,
  ⟨11712137905, 11712137907, v730, v730⟩]
def setOfPairs4 : List Pair := [
  ⟨11713222681, 11713222683, v752, v752⟩,
  ⟨11713891219, 11713891221, v766, v766⟩,
  ⟨11714462539, 11714462541, v777, v777⟩,
  ⟨11715214173, 11715214175, v792, v792⟩,
  ⟨11716458925, 11716458927, v818, v818⟩,
  ⟨11716825747, 11716825749, v825, v825⟩,
  ⟨11717570746, 11717570748, v840, v840⟩,
  ⟨11719095788, 11719095790, v871, v871⟩,
  ⟨11719751020, 11719751022, v885, v885⟩,
  ⟨11721214874, 11721214876, v915, v915⟩]
def setOfPairs5 : List Pair := [
  ⟨11721624515, 11721624517, v923, v923⟩,
  ⟨11722591840, 11722591842, v943, v943⟩,
  ⟨11723058018, 11723058020, v952, v952⟩,
  ⟨11724200854, 11724200856, v975, v975⟩,
  ⟨11725504202, 11725504204, v1002, v1002⟩,
  ⟨11725938598, 11725938600, v1011, v1011⟩,
  ⟨11726644236, 11726644238, v1025, v1025⟩,
  ⟨11727418325, 11727418327, v1041, v1041⟩,
  ⟨11728241409, 11728241411, v1058, v1058⟩,
  ⟨11729709367, 11729709369, v1087, v1087⟩]
def setOfPairs6 : List Pair := [
  ⟨11730589861, 11730589863, v1105, v1105⟩,
  ⟨11731336402, 11731336404, v1120, v1120⟩,
  ⟨11732797583, 11732797585, v1150, v1150⟩,
  ⟨11732896926, 11732896928, v1152, v1152⟩,
  ⟨11733893773, 11733893775, v1173, v1173⟩,
  ⟨11734583857, 11734583859, v1187, v1187⟩,
  ⟨11735203340, 11735203342, v1199, v1199⟩,
  ⟨11736672586, 11736672588, v1229, v1229⟩,
  ⟨11737244953, 11737244955, v1241, v1241⟩,
  ⟨11738308685, 11738308687, v1262, v1262⟩]
def setOfPairs7 : List Pair := [
  ⟨11739361989, 11739361991, v1284, v1284⟩,
  ⟨11740045606, 11740045608, v1298, v1298⟩,
  ⟨11740953416, 11740953418, v1316, v1316⟩,
  ⟨11742151225, 11742151227, v1341, v1341⟩,
  ⟨11742679983, 11742679985, v1351, v1351⟩,
  ⟨11743771444, 11743771446, v1373, v1373⟩,
  ⟨11744374755, 11744374757, v1386, v1386⟩,
  ⟨11745161699, 11745161701, v1402, v1402⟩,
  ⟨11746258983, 11746258985, v1424, v1424⟩,
  ⟨11746702652, 11746702654, v1433, v1433⟩]
def setOfPairs8 : List Pair := [
  ⟨11747473964, 11747473966, v1449, v1449⟩,
  ⟨11749565497, 11749565499, v1491, v1491⟩,
  ⟨11750057694, 11750057696, v1501, v1501⟩,
  ⟨11750834423, 11750834425, v1517, v1517⟩,
  ⟨11751247376, 11751247378, v1526, v1526⟩,
  ⟨11752545257, 11752545259, v1552, v1552⟩,
  ⟨11753024841, 11753024843, v1562, v1562⟩,
  ⟨11754098197, 11754098199, v1584, v1584⟩,
  ⟨11755068190, 11755068192, v1603, v1603⟩,
  ⟨11755712256, 11755712258, v1616, v1616⟩]
def setOfPairs9 : List Pair := [
  ⟨11756573222, 11756573224, v1634, v1634⟩,
  ⟨11757850239, 11757850241, v1660, v1660⟩,
  ⟨11758368722, 11758368724, v1670, v1670⟩,
  ⟨11759620476, 11759620478, v1696, v1696⟩,
  ⟨11760412638, 11760412640, v1712, v1712⟩,
  ⟨11761462359, 11761462361, v1733, v1733⟩,
  ⟨11762171386, 11762171388, v1748, v1748⟩,
  ⟨11763227237, 11763227239, v1769, v1769⟩,
  ⟨11763634460, 11763634462, v1778, v1778⟩,
  ⟨11764037298, 11764037300, v1786, v1786⟩]
def setOfPairs10 : List Pair := [
  ⟨11765416435, 11765416437, v1814, v1814⟩,
  ⟨11766388630, 11766388632, v1834, v1834⟩,
  ⟨11767635993, 11767635995, v1859, v1859⟩,
  ⟨11768220755, 11768220757, v1871, v1871⟩,
  ⟨11769421121, 11769421123, v1895, v1895⟩,
  ⟨11770249470, 11770249472, v1912, v1912⟩,
  ⟨11770717516, 11770717518, v1922, v1922⟩,
  ⟨11771549630, 11771549632, v1939, v1939⟩,
  ⟨11772588129, 11772588131, v1960, v1960⟩]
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

def raw : List (Nat × Nat) := [(11677774173,11677774175),
  (11678260395,11678260397),
  (11679287462,11679287464),
  (11679772673,11679772675),
  (11680926415,11680926417),
  (11681725617,11681725619),
  (11683458503,11683458505),
  (11683827122,11683827124),
  (11684879552,11684879554),
  (11685684172,11685684174),
  (11686081051,11686081053),
  (11686810739,11686810741),
  (11688209085,11688209087),
  (11689090508,11689090510),
  (11689648199,11689648201),
  (11690481295,11690481297),
  (11691907422,11691907424),
  (11692832136,11692832138),
  (11693169271,11693169273),
  (11694392786,11694392788),
  (11695425488,11695425490),
  (11696299934,11696299936),
  (11696786150,11696786152),
  (11697642639,11697642641),
  (11698395240,11698395242),
  (11699057438,11699057440),
  (11700543461,11700543463),
  (11701716096,11701716098),
  (11702458612,11702458614),
  (11703254876,11703254878),
  (11703825002,11703825004),
  (11704971694,11704971696),
  (11705658949,11705658951),
  (11706503311,11706503313),
  (11707270679,11707270681),
  (11708612010,11708612012),
  (11709098608,11709098610),
  (11709797865,11709797867),
  (11710961572,11710961574),
  (11712137905,11712137907),
  (11713222681,11713222683),
  (11713891219,11713891221),
  (11714462539,11714462541),
  (11715214173,11715214175),
  (11716458925,11716458927),
  (11716825747,11716825749),
  (11717570746,11717570748),
  (11719095788,11719095790),
  (11719751020,11719751022),
  (11721214874,11721214876),
  (11721624515,11721624517),
  (11722591840,11722591842),
  (11723058018,11723058020),
  (11724200854,11724200856),
  (11725504202,11725504204),
  (11725938598,11725938600),
  (11726644236,11726644238),
  (11727418325,11727418327),
  (11728241409,11728241411),
  (11729709367,11729709369),
  (11730589861,11730589863),
  (11731336402,11731336404),
  (11732797583,11732797585),
  (11732896926,11732896928),
  (11733893773,11733893775),
  (11734583857,11734583859),
  (11735203340,11735203342),
  (11736672586,11736672588),
  (11737244953,11737244955),
  (11738308685,11738308687),
  (11739361989,11739361991),
  (11740045606,11740045608),
  (11740953416,11740953418),
  (11742151225,11742151227),
  (11742679983,11742679985),
  (11743771444,11743771446),
  (11744374755,11744374757),
  (11745161699,11745161701),
  (11746258983,11746258985),
  (11746702652,11746702654),
  (11747473964,11747473966),
  (11749565497,11749565499),
  (11750057694,11750057696),
  (11750834423,11750834425),
  (11751247376,11751247378),
  (11752545257,11752545259),
  (11753024841,11753024843),
  (11754098197,11754098199),
  (11755068190,11755068192),
  (11755712256,11755712258),
  (11756573222,11756573224),
  (11757850239,11757850241),
  (11758368722,11758368724),
  (11759620476,11759620478),
  (11760412638,11760412640),
  (11761462359,11761462361),
  (11762171386,11762171388),
  (11763227237,11763227239),
  (11763634460,11763634462),
  (11764037298,11764037300),
  (11765416435,11765416437),
  (11766388630,11766388632),
  (11767635993,11767635995),
  (11768220755,11768220757),
  (11769421121,11769421123),
  (11770249470,11770249472),
  (11770717516,11770717518),
  (11771549630,11771549632),
  (11772588129,11772588131)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G11136.ClosedWindow
