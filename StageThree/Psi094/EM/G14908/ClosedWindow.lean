import Psi094.EM.G14908.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G14908.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G14908.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G14908 Generated.Psi094.EM.G14908.Core Generated.Psi094.EM.G14908.Phase3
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
open Generated.Psi094.EM.G14908.Stencil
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
  ⟨15632281611, 15632281613, v16, v16⟩,
  ⟨15632869871, 15632869873, v28, v28⟩,
  ⟨15634094837, 15634094839, v53, v53⟩,
  ⟨15634895766, 15634895768, v69, v69⟩,
  ⟨15636060231, 15636060233, v93, v93⟩,
  ⟨15636932051, 15636932053, v111, v111⟩,
  ⟨15637667022, 15637667024, v126, v126⟩,
  ⟨15638385558, 15638385560, v140, v140⟩,
  ⟨15639505243, 15639505245, v163, v163⟩,
  ⟨15639876455, 15639876457, v171, v171⟩]
def setOfPairs1 : List Pair := [
  ⟨15641068061, 15641068063, v195, v195⟩,
  ⟨15641671597, 15641671599, v207, v207⟩,
  ⟨15642780195, 15642780197, v230, v230⟩,
  ⟨15643428099, 15643428101, v243, v243⟩,
  ⟨15644014793, 15644014795, v255, v255⟩,
  ⟨15644592757, 15644592759, v267, v267⟩,
  ⟨15646606127, 15646606129, v308, v308⟩,
  ⟨15647039416, 15647039418, v316, v316⟩,
  ⟨15648089092, 15648089094, v338, v338⟩,
  ⟨15648653773, 15648653775, v349, v349⟩]
def setOfPairs2 : List Pair := [
  ⟨15649255368, 15649255370, v361, v361⟩,
  ⟨15650336571, 15650336573, v383, v383⟩,
  ⟨15651136601, 15651136603, v400, v400⟩,
  ⟨15651497331, 15651497333, v407, v407⟩,
  ⟨15652683778, 15652683780, v431, v431⟩,
  ⟨15653678742, 15653678744, v451, v451⟩,
  ⟨15654491981, 15654491983, v468, v468⟩,
  ⟨15655492745, 15655492747, v488, v488⟩,
  ⟨15656335471, 15656335473, v505, v505⟩,
  ⟨15657248186, 15657248188, v524, v524⟩]
def setOfPairs3 : List Pair := [
  ⟨15657547781, 15657547783, v530, v530⟩,
  ⟨15659337010, 15659337012, v567, v567⟩,
  ⟨15659607792, 15659607794, v572, v572⟩,
  ⟨15660491921, 15660491923, v590, v590⟩,
  ⟨15660974112, 15660974114, v600, v600⟩,
  ⟨15661929815, 15661929817, v619, v619⟩,
  ⟨15662644570, 15662644572, v634, v634⟩,
  ⟨15663690691, 15663690693, v655, v655⟩,
  ⟨15664907903, 15664907905, v680, v680⟩,
  ⟨15665601123, 15665601125, v694, v694⟩]
def setOfPairs4 : List Pair := [
  ⟨15666912301, 15666912303, v721, v721⟩,
  ⟨15667395783, 15667395785, v730, v730⟩,
  ⟨15668149633, 15668149635, v746, v746⟩,
  ⟨15668439434, 15668439436, v752, v752⟩,
  ⟨15669685330, 15669685332, v777, v777⟩,
  ⟨15670604914, 15670604916, v796, v796⟩,
  ⟨15671604988, 15671604990, v816, v816⟩,
  ⟨15672082639, 15672082641, v826, v826⟩,
  ⟨15672974706, 15672974708, v844, v844⟩,
  ⟨15673908153, 15673908155, v863, v863⟩]
def setOfPairs5 : List Pair := [
  ⟨15674975363, 15674975365, v885, v885⟩,
  ⟨15675780605, 15675780607, v901, v901⟩,
  ⟨15676944313, 15676944315, v925, v925⟩,
  ⟨15677451989, 15677451991, v935, v935⟩,
  ⟨15678241443, 15678241445, v951, v951⟩,
  ⟨15679212790, 15679212792, v971, v971⟩,
  ⟨15679766104, 15679766106, v982, v982⟩,
  ⟨15680689820, 15680689822, v1001, v1001⟩,
  ⟨15681133981, 15681133983, v1010, v1010⟩,
  ⟨15682111964, 15682111966, v1030, v1030⟩]
def setOfPairs6 : List Pair := [
  ⟨15683835293, 15683835295, v1065, v1065⟩,
  ⟨15684495467, 15684495469, v1078, v1078⟩,
  ⟨15685081258, 15685081260, v1090, v1090⟩,
  ⟨15685704889, 15685704891, v1103, v1103⟩,
  ⟨15686875140, 15686875142, v1127, v1127⟩,
  ⟨15687511947, 15687511949, v1140, v1140⟩,
  ⟨15688539639, 15688539641, v1161, v1161⟩,
  ⟨15689043813, 15689043815, v1171, v1171⟩,
  ⟨15690240774, 15690240776, v1195, v1195⟩,
  ⟨15690760922, 15690760924, v1206, v1206⟩]
def setOfPairs7 : List Pair := [
  ⟨15691485469, 15691485471, v1221, v1221⟩,
  ⟨15692703263, 15692703265, v1245, v1245⟩,
  ⟨15693180092, 15693180094, v1255, v1255⟩,
  ⟨15694776711, 15694776713, v1288, v1288⟩,
  ⟨15695569820, 15695569822, v1304, v1304⟩,
  ⟨15696023950, 15696023952, v1313, v1313⟩,
  ⟨15697208423, 15697208425, v1337, v1337⟩,
  ⟨15697690637, 15697690639, v1347, v1347⟩,
  ⟨15698161517, 15698161519, v1356, v1356⟩,
  ⟨15699062591, 15699062593, v1375, v1375⟩]
def setOfPairs8 : List Pair := [
  ⟨15700378908, 15700378910, v1402, v1402⟩,
  ⟨15701047056, 15701047058, v1415, v1415⟩,
  ⟨15701759696, 15701759698, v1430, v1430⟩,
  ⟨15702944289, 15702944291, v1454, v1454⟩,
  ⟨15704134695, 15704134697, v1478, v1478⟩,
  ⟨15704452532, 15704452534, v1484, v1484⟩,
  ⟨15705281686, 15705281688, v1501, v1501⟩,
  ⟨15706153331, 15706153333, v1519, v1519⟩,
  ⟨15707159615, 15707159617, v1539, v1539⟩,
  ⟨15708273328, 15708273330, v1562, v1562⟩]
def setOfPairs9 : List Pair := [
  ⟨15708643530, 15708643532, v1570, v1570⟩,
  ⟨15709251040, 15709251042, v1582, v1582⟩,
  ⟨15710037555, 15710037557, v1598, v1598⟩,
  ⟨15711033296, 15711033298, v1618, v1618⟩,
  ⟨15712207799, 15712207801, v1642, v1642⟩,
  ⟨15713442005, 15713442007, v1667, v1667⟩,
  ⟨15714169537, 15714169539, v1682, v1682⟩,
  ⟨15714585205, 15714585207, v1691, v1691⟩,
  ⟨15715760861, 15715760863, v1714, v1714⟩,
  ⟨15716161219, 15716161221, v1723, v1723⟩]
def setOfPairs10 : List Pair := [
  ⟨15717103176, 15717103178, v1742, v1742⟩,
  ⟨15718091310, 15718091312, v1762, v1762⟩,
  ⟨15718484516, 15718484518, v1770, v1770⟩,
  ⟨15719854034, 15719854036, v1798, v1798⟩,
  ⟨15720546675, 15720546677, v1812, v1812⟩,
  ⟨15721543562, 15721543564, v1832, v1832⟩,
  ⟨15722218996, 15722218998, v1846, v1846⟩,
  ⟨15723076797, 15723076799, v1863, v1863⟩,
  ⟨15724246831, 15724246833, v1887, v1887⟩,
  ⟨15725313603, 15725313605, v1909, v1909⟩]
def setOfPairs11 : List Pair := [
  ⟨15725681962, 15725681964, v1916, v1916⟩,
  ⟨15726389344, 15726389346, v1931, v1931⟩,
  ⟨15727195565, 15727195567, v1947, v1947⟩,
  ⟨15728409725, 15728409727, v1972, v1972⟩]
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

def raw : List (Nat × Nat) := [(15632281611,15632281613),
  (15632869871,15632869873),
  (15634094837,15634094839),
  (15634895766,15634895768),
  (15636060231,15636060233),
  (15636932051,15636932053),
  (15637667022,15637667024),
  (15638385558,15638385560),
  (15639505243,15639505245),
  (15639876455,15639876457),
  (15641068061,15641068063),
  (15641671597,15641671599),
  (15642780195,15642780197),
  (15643428099,15643428101),
  (15644014793,15644014795),
  (15644592757,15644592759),
  (15646606127,15646606129),
  (15647039416,15647039418),
  (15648089092,15648089094),
  (15648653773,15648653775),
  (15649255368,15649255370),
  (15650336571,15650336573),
  (15651136601,15651136603),
  (15651497331,15651497333),
  (15652683778,15652683780),
  (15653678742,15653678744),
  (15654491981,15654491983),
  (15655492745,15655492747),
  (15656335471,15656335473),
  (15657248186,15657248188),
  (15657547781,15657547783),
  (15659337010,15659337012),
  (15659607792,15659607794),
  (15660491921,15660491923),
  (15660974112,15660974114),
  (15661929815,15661929817),
  (15662644570,15662644572),
  (15663690691,15663690693),
  (15664907903,15664907905),
  (15665601123,15665601125),
  (15666912301,15666912303),
  (15667395783,15667395785),
  (15668149633,15668149635),
  (15668439434,15668439436),
  (15669685330,15669685332),
  (15670604914,15670604916),
  (15671604988,15671604990),
  (15672082639,15672082641),
  (15672974706,15672974708),
  (15673908153,15673908155),
  (15674975363,15674975365),
  (15675780605,15675780607),
  (15676944313,15676944315),
  (15677451989,15677451991),
  (15678241443,15678241445),
  (15679212790,15679212792),
  (15679766104,15679766106),
  (15680689820,15680689822),
  (15681133981,15681133983),
  (15682111964,15682111966),
  (15683835293,15683835295),
  (15684495467,15684495469),
  (15685081258,15685081260),
  (15685704889,15685704891),
  (15686875140,15686875142),
  (15687511947,15687511949),
  (15688539639,15688539641),
  (15689043813,15689043815),
  (15690240774,15690240776),
  (15690760922,15690760924),
  (15691485469,15691485471),
  (15692703263,15692703265),
  (15693180092,15693180094),
  (15694776711,15694776713),
  (15695569820,15695569822),
  (15696023950,15696023952),
  (15697208423,15697208425),
  (15697690637,15697690639),
  (15698161517,15698161519),
  (15699062591,15699062593),
  (15700378908,15700378910),
  (15701047056,15701047058),
  (15701759696,15701759698),
  (15702944289,15702944291),
  (15704134695,15704134697),
  (15704452532,15704452534),
  (15705281686,15705281688),
  (15706153331,15706153333),
  (15707159615,15707159617),
  (15708273328,15708273330),
  (15708643530,15708643532),
  (15709251040,15709251042),
  (15710037555,15710037557),
  (15711033296,15711033298),
  (15712207799,15712207801),
  (15713442005,15713442007),
  (15714169537,15714169539),
  (15714585205,15714585207),
  (15715760861,15715760863),
  (15716161219,15716161221),
  (15717103176,15717103178),
  (15718091310,15718091312),
  (15718484516,15718484518),
  (15719854034,15719854036),
  (15720546675,15720546677),
  (15721543562,15721543564),
  (15722218996,15722218998),
  (15723076797,15723076799),
  (15724246831,15724246833),
  (15725313603,15725313605),
  (15725681962,15725681964),
  (15726389344,15726389346),
  (15727195565,15727195567),
  (15728409725,15728409727)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G14908.ClosedWindow
