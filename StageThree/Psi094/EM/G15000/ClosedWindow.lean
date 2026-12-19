import Psi094.EM.G15000.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G15000.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G15000.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G15000 Generated.Psi094.EM.G15000.Core Generated.Psi094.EM.G15000.Phase3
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


def anc := _root_.Psi094.Tail.anchor 21 3
open Generated.Psi094.EM.G15000.Stencil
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
  ⟨15728649209, 15728649211, v14, v14⟩,
  ⟨15729403597, 15729403599, v29, v29⟩,
  ⟨15730946615, 15730946617, v61, v61⟩,
  ⟨15731960893, 15731960895, v81, v81⟩,
  ⟨15732674717, 15732674719, v96, v96⟩,
  ⟨15733628993, 15733628995, v115, v115⟩,
  ⟨15734050680, 15734050682, v124, v124⟩,
  ⟨15734831866, 15734831868, v140, v140⟩,
  ⟨15735669674, 15735669676, v157, v157⟩,
  ⟨15736925376, 15736925378, v182, v182⟩]
def setOfPairs1 : List Pair := [
  ⟨15737509251, 15737509253, v194, v194⟩,
  ⟨15738269380, 15738269382, v210, v210⟩,
  ⟨15739204083, 15739204085, v229, v229⟩,
  ⟨15739506159, 15739506161, v235, v235⟩,
  ⟨15741276648, 15741276650, v271, v271⟩,
  ⟨15741971579, 15741971581, v285, v285⟩,
  ⟨15742592395, 15742592397, v298, v298⟩,
  ⟨15743706129, 15743706131, v320, v320⟩,
  ⟨15744712881, 15744712883, v341, v341⟩,
  ⟨15745161827, 15745161829, v350, v350⟩]
def setOfPairs2 : List Pair := [
  ⟨15745767630, 15745767632, v362, v362⟩,
  ⟨15746732666, 15746732668, v382, v382⟩,
  ⟨15747126843, 15747126845, v390, v390⟩,
  ⟨15748607922, 15748607924, v420, v420⟩,
  ⟨15749464178, 15749464180, v438, v438⟩,
  ⟨15750351663, 15750351665, v456, v456⟩,
  ⟨15751382065, 15751382067, v477, v477⟩,
  ⟨15751900089, 15751900091, v487, v487⟩,
  ⟨15752921747, 15752921749, v508, v508⟩,
  ⟨15753551465, 15753551467, v521, v521⟩]
def setOfPairs3 : List Pair := [
  ⟨15754546645, 15754546647, v541, v541⟩,
  ⟨15755616619, 15755616621, v563, v563⟩,
  ⟨15755883708, 15755883710, v568, v568⟩,
  ⟨15756885000, 15756885002, v588, v588⟩,
  ⟨15757950167, 15757950169, v610, v610⟩,
  ⟨15758271535, 15758271537, v617, v617⟩,
  ⟨15759268915, 15759268917, v637, v637⟩,
  ⟨15760742092, 15760742094, v667, v667⟩,
  ⟨15761903221, 15761903223, v691, v691⟩,
  ⟨15762317048, 15762317050, v699, v699⟩]
def setOfPairs4 : List Pair := [
  ⟨15762790387, 15762790389, v709, v709⟩,
  ⟨15763650122, 15763650124, v726, v726⟩,
  ⟨15764681804, 15764681806, v747, v747⟩,
  ⟨15765227777, 15765227779, v758, v758⟩,
  ⟨15766276860, 15766276862, v780, v780⟩,
  ⟨15767136331, 15767136333, v797, v797⟩,
  ⟨15767685974, 15767685976, v808, v808⟩,
  ⟨15769309428, 15769309430, v841, v841⟩,
  ⟨15769711982, 15769711984, v849, v849⟩,
  ⟨15770544761, 15770544763, v866, v866⟩]
def setOfPairs5 : List Pair := [
  ⟨15771434589, 15771434591, v884, v884⟩,
  ⟨15772489790, 15772489792, v906, v906⟩,
  ⟨15773154751, 15773154753, v919, v919⟩,
  ⟨15774153343, 15774153345, v940, v940⟩,
  ⟨15774995044, 15774995046, v957, v957⟩,
  ⟨15775265646, 15775265648, v962, v962⟩,
  ⟨15776097166, 15776097168, v979, v979⟩,
  ⟨15776987630, 15776987632, v997, v997⟩,
  ⟨15778284012, 15778284014, v1024, v1024⟩,
  ⟨15779394817, 15779394819, v1046, v1046⟩]
def setOfPairs6 : List Pair := [
  ⟨15780039226, 15780039228, v1060, v1060⟩,
  ⟨15780882936, 15780882938, v1077, v1077⟩,
  ⟨15781733699, 15781733701, v1094, v1094⟩,
  ⟨15782523971, 15782523973, v1110, v1110⟩,
  ⟨15783277088, 15783277090, v1125, v1125⟩,
  ⟨15783487226, 15783487228, v1130, v1130⟩,
  ⟨15785377684, 15785377686, v1168, v1168⟩,
  ⟨15785636984, 15785636986, v1173, v1173⟩,
  ⟨15786689943, 15786689945, v1195, v1195⟩,
  ⟨15787049087, 15787049089, v1202, v1202⟩]
def setOfPairs7 : List Pair := [
  ⟨15788462865, 15788462867, v1231, v1231⟩,
  ⟨15789191900, 15789191902, v1246, v1246⟩,
  ⟨15790396916, 15790396918, v1270, v1270⟩,
  ⟨15791041684, 15791041686, v1283, v1283⟩,
  ⟨15792011623, 15792011625, v1303, v1303⟩,
  ⟨15792461723, 15792461725, v1312, v1312⟩,
  ⟨15793491884, 15793491886, v1333, v1333⟩,
  ⟨15794005153, 15794005155, v1344, v1344⟩,
  ⟨15794932905, 15794932907, v1363, v1363⟩,
  ⟨15795668696, 15795668698, v1378, v1378⟩]
def setOfPairs8 : List Pair := [
  ⟨15796579864, 15796579866, v1396, v1396⟩,
  ⟨15798181068, 15798181070, v1429, v1429⟩,
  ⟨15798654353, 15798654355, v1438, v1438⟩,
  ⟨15799749658, 15799749660, v1461, v1461⟩,
  ⟨15800073072, 15800073074, v1467, v1467⟩,
  ⟨15800661661, 15800661663, v1479, v1479⟩,
  ⟨15802209891, 15802209893, v1511, v1511⟩,
  ⟨15802916162, 15802916164, v1525, v1525⟩,
  ⟨15803416616, 15803416618, v1535, v1535⟩,
  ⟨15804311553, 15804311555, v1553, v1553⟩]
def setOfPairs9 : List Pair := [
  ⟨15805038495, 15805038497, v1568, v1568⟩,
  ⟨15806079174, 15806079176, v1589, v1589⟩,
  ⟨15806716263, 15806716265, v1602, v1602⟩,
  ⟨15807968083, 15807968085, v1628, v1628⟩,
  ⟨15808932349, 15808932351, v1647, v1647⟩,
  ⟨15809840054, 15809840056, v1666, v1666⟩,
  ⟨15810642856, 15810642858, v1682, v1682⟩,
  ⟨15811176154, 15811176156, v1693, v1693⟩,
  ⟨15811914148, 15811914150, v1708, v1708⟩,
  ⟨15812608699, 15812608701, v1722, v1722⟩]
def setOfPairs10 : List Pair := [
  ⟨15813619589, 15813619591, v1743, v1743⟩,
  ⟨15814284495, 15814284497, v1756, v1756⟩,
  ⟨15815743719, 15815743721, v1786, v1786⟩,
  ⟨15816251196, 15816251198, v1796, v1796⟩,
  ⟨15816987753, 15816987755, v1811, v1811⟩,
  ⟨15818313988, 15818313990, v1838, v1838⟩,
  ⟨15819002418, 15819002420, v1852, v1852⟩,
  ⟨15819546445, 15819546447, v1863, v1863⟩,
  ⟨15820631453, 15820631455, v1885, v1885⟩,
  ⟨15821377400, 15821377402, v1901, v1901⟩]
def setOfPairs11 : List Pair := [
  ⟨15822299370, 15822299372, v1919, v1919⟩,
  ⟨15823186934, 15823186936, v1937, v1937⟩,
  ⟨15823670434, 15823670436, v1947, v1947⟩,
  ⟨15824180509, 15824180511, v1958, v1958⟩]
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

def raw : List (Nat × Nat) := [(15728649209,15728649211),
  (15729403597,15729403599),
  (15730946615,15730946617),
  (15731960893,15731960895),
  (15732674717,15732674719),
  (15733628993,15733628995),
  (15734050680,15734050682),
  (15734831866,15734831868),
  (15735669674,15735669676),
  (15736925376,15736925378),
  (15737509251,15737509253),
  (15738269380,15738269382),
  (15739204083,15739204085),
  (15739506159,15739506161),
  (15741276648,15741276650),
  (15741971579,15741971581),
  (15742592395,15742592397),
  (15743706129,15743706131),
  (15744712881,15744712883),
  (15745161827,15745161829),
  (15745767630,15745767632),
  (15746732666,15746732668),
  (15747126843,15747126845),
  (15748607922,15748607924),
  (15749464178,15749464180),
  (15750351663,15750351665),
  (15751382065,15751382067),
  (15751900089,15751900091),
  (15752921747,15752921749),
  (15753551465,15753551467),
  (15754546645,15754546647),
  (15755616619,15755616621),
  (15755883708,15755883710),
  (15756885000,15756885002),
  (15757950167,15757950169),
  (15758271535,15758271537),
  (15759268915,15759268917),
  (15760742092,15760742094),
  (15761903221,15761903223),
  (15762317048,15762317050),
  (15762790387,15762790389),
  (15763650122,15763650124),
  (15764681804,15764681806),
  (15765227777,15765227779),
  (15766276860,15766276862),
  (15767136331,15767136333),
  (15767685974,15767685976),
  (15769309428,15769309430),
  (15769711982,15769711984),
  (15770544761,15770544763),
  (15771434589,15771434591),
  (15772489790,15772489792),
  (15773154751,15773154753),
  (15774153343,15774153345),
  (15774995044,15774995046),
  (15775265646,15775265648),
  (15776097166,15776097168),
  (15776987630,15776987632),
  (15778284012,15778284014),
  (15779394817,15779394819),
  (15780039226,15780039228),
  (15780882936,15780882938),
  (15781733699,15781733701),
  (15782523971,15782523973),
  (15783277088,15783277090),
  (15783487226,15783487228),
  (15785377684,15785377686),
  (15785636984,15785636986),
  (15786689943,15786689945),
  (15787049087,15787049089),
  (15788462865,15788462867),
  (15789191900,15789191902),
  (15790396916,15790396918),
  (15791041684,15791041686),
  (15792011623,15792011625),
  (15792461723,15792461725),
  (15793491884,15793491886),
  (15794005153,15794005155),
  (15794932905,15794932907),
  (15795668696,15795668698),
  (15796579864,15796579866),
  (15798181068,15798181070),
  (15798654353,15798654355),
  (15799749658,15799749660),
  (15800073072,15800073074),
  (15800661661,15800661663),
  (15802209891,15802209893),
  (15802916162,15802916164),
  (15803416616,15803416618),
  (15804311553,15804311555),
  (15805038495,15805038497),
  (15806079174,15806079176),
  (15806716263,15806716265),
  (15807968083,15807968085),
  (15808932349,15808932351),
  (15809840054,15809840056),
  (15810642856,15810642858),
  (15811176154,15811176156),
  (15811914148,15811914150),
  (15812608699,15812608701),
  (15813619589,15813619591),
  (15814284495,15814284497),
  (15815743719,15815743721),
  (15816251196,15816251198),
  (15816987753,15816987755),
  (15818313988,15818313990),
  (15819002418,15819002420),
  (15819546445,15819546447),
  (15820631453,15820631455),
  (15821377400,15821377402),
  (15822299370,15822299372),
  (15823186934,15823186936),
  (15823670434,15823670436),
  (15824180509,15824180511)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G15000.ClosedWindow
