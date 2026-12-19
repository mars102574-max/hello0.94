import Psi094.EM.G9020.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G9020.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G9020.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G9020 Generated.Psi094.EM.G9020.Core Generated.Psi094.EM.G9020.Phase3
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


def anc := _root_.Psi094.Tail.anchor 10 9
open Generated.Psi094.EM.G9020.Stencil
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
  ⟨9458231534, 9458231536, v15, v15⟩,
  ⟨9458832917, 9458832919, v28, v28⟩,
  ⟨9459473618, 9459473620, v41, v41⟩,
  ⟨9461034840, 9461034842, v72, v72⟩,
  ⟨9461265059, 9461265061, v77, v77⟩,
  ⟨9461893896, 9461893898, v90, v90⟩,
  ⟨9463049481, 9463049483, v113, v113⟩,
  ⟨9464057491, 9464057493, v134, v134⟩,
  ⟨9464994032, 9464994034, v153, v153⟩,
  ⟨9465738301, 9465738303, v168, v168⟩]
def setOfPairs1 : List Pair := [
  ⟨9466656153, 9466656155, v187, v187⟩,
  ⟨9467579157, 9467579159, v206, v206⟩,
  ⟨9468796082, 9468796084, v230, v230⟩,
  ⟨9469724434, 9469724436, v249, v249⟩,
  ⟨9470895444, 9470895446, v273, v273⟩,
  ⟨9471204270, 9471204272, v279, v279⟩,
  ⟨9472327779, 9472327781, v302, v302⟩,
  ⟨9472682527, 9472682529, v309, v309⟩,
  ⟨9474061315, 9474061317, v337, v337⟩,
  ⟨9474669604, 9474669606, v350, v350⟩]
def setOfPairs2 : List Pair := [
  ⟨9475382896, 9475382898, v364, v364⟩,
  ⟨9477346778, 9477346780, v404, v404⟩,
  ⟨9477810865, 9477810867, v414, v414⟩,
  ⟨9478889200, 9478889202, v436, v436⟩,
  ⟨9479274059, 9479274061, v443, v443⟩,
  ⟨9480149916, 9480149918, v461, v461⟩,
  ⟨9481553303, 9481553305, v490, v490⟩,
  ⟨9482293132, 9482293134, v505, v505⟩,
  ⟨9482913209, 9482913211, v518, v518⟩,
  ⟨9483969438, 9483969440, v539, v539⟩]
def setOfPairs3 : List Pair := [
  ⟨9484483785, 9484483787, v549, v549⟩,
  ⟨9485748828, 9485748830, v575, v575⟩,
  ⟨9486654660, 9486654662, v594, v594⟩,
  ⟨9488132791, 9488132793, v624, v624⟩,
  ⟨9488656432, 9488656434, v634, v634⟩,
  ⟨9489605160, 9489605162, v654, v654⟩,
  ⟨9490537859, 9490537861, v673, v673⟩,
  ⟨9491110699, 9491110701, v684, v684⟩,
  ⟨9491945188, 9491945190, v701, v701⟩,
  ⟨9492502063, 9492502065, v713, v713⟩]
def setOfPairs4 : List Pair := [
  ⟨9494226645, 9494226647, v748, v748⟩,
  ⟨9494783604, 9494783606, v759, v759⟩,
  ⟨9495804893, 9495804895, v780, v780⟩,
  ⟨9496727756, 9496727758, v799, v799⟩,
  ⟨9497928309, 9497928311, v823, v823⟩,
  ⟨9498371273, 9498371275, v832, v832⟩,
  ⟨9499778955, 9499778957, v861, v861⟩,
  ⟨9499995327, 9499995329, v865, v865⟩,
  ⟨9501420824, 9501420826, v894, v894⟩,
  ⟨9502206590, 9502206592, v910, v910⟩]
def setOfPairs5 : List Pair := [
  ⟨9502779391, 9502779393, v922, v922⟩,
  ⟨9503313480, 9503313482, v933, v933⟩,
  ⟨9504710875, 9504710877, v961, v961⟩,
  ⟨9506050743, 9506050745, v988, v988⟩,
  ⟨9507140730, 9507140732, v1010, v1010⟩,
  ⟨9507799636, 9507799638, v1024, v1024⟩,
  ⟨9508372550, 9508372552, v1036, v1036⟩,
  ⟨9509229104, 9509229106, v1053, v1053⟩,
  ⟨9510219272, 9510219274, v1073, v1073⟩,
  ⟨9511024533, 9511024535, v1089, v1089⟩]
def setOfPairs6 : List Pair := [
  ⟨9512141743, 9512141745, v1112, v1112⟩,
  ⟨9512753708, 9512753710, v1125, v1125⟩,
  ⟨9513678124, 9513678126, v1143, v1143⟩,
  ⟨9515178709, 9515178711, v1174, v1174⟩,
  ⟨9515690628, 9515690630, v1184, v1184⟩,
  ⟨9516393221, 9516393223, v1199, v1199⟩,
  ⟨9517825095, 9517825097, v1228, v1228⟩,
  ⟨9518911264, 9518911266, v1250, v1250⟩,
  ⟨9519380627, 9519380629, v1259, v1259⟩,
  ⟨9519900989, 9519900991, v1270, v1270⟩]
def setOfPairs7 : List Pair := [
  ⟨9521026662, 9521026664, v1293, v1293⟩,
  ⟨9521699517, 9521699519, v1307, v1307⟩,
  ⟨9522669188, 9522669190, v1326, v1326⟩,
  ⟨9523888084, 9523888086, v1351, v1351⟩,
  ⟨9525073211, 9525073213, v1375, v1375⟩,
  ⟨9526018508, 9526018510, v1395, v1395⟩,
  ⟨9526587676, 9526587678, v1406, v1406⟩,
  ⟨9527588857, 9527588859, v1426, v1426⟩,
  ⟨9528257087, 9528257089, v1440, v1440⟩,
  ⟨9529060217, 9529060219, v1456, v1456⟩]
def setOfPairs8 : List Pair := [
  ⟨9530411831, 9530411833, v1484, v1484⟩,
  ⟨9530953955, 9530953957, v1495, v1495⟩,
  ⟨9532079067, 9532079069, v1518, v1518⟩,
  ⟨9532556146, 9532556148, v1528, v1528⟩,
  ⟨9533420612, 9533420614, v1545, v1545⟩,
  ⟨9535283045, 9535283047, v1583, v1583⟩,
  ⟨9535834715, 9535834717, v1594, v1594⟩,
  ⟨9536607811, 9536607813, v1610, v1610⟩,
  ⟨9537540359, 9537540361, v1629, v1629⟩,
  ⟨9538488593, 9538488595, v1648, v1648⟩]
def setOfPairs9 : List Pair := [
  ⟨9539067996, 9539067998, v1660, v1660⟩,
  ⟨9540041037, 9540041039, v1680, v1680⟩,
  ⟨9540502334, 9540502336, v1689, v1689⟩,
  ⟨9541870299, 9541870301, v1717, v1717⟩,
  ⟨9543134608, 9543134610, v1743, v1743⟩,
  ⟨9544018428, 9544018430, v1761, v1761⟩,
  ⟨9544660398, 9544660400, v1774, v1774⟩,
  ⟨9545705100, 9545705102, v1795, v1795⟩,
  ⟨9546438547, 9546438549, v1810, v1810⟩,
  ⟨9547363039, 9547363041, v1829, v1829⟩]
def setOfPairs10 : List Pair := [
  ⟨9548830249, 9548830251, v1859, v1859⟩,
  ⟨9549072582, 9549072584, v1864, v1864⟩,
  ⟨9549582122, 9549582124, v1874, v1874⟩,
  ⟨9551073659, 9551073661, v1904, v1904⟩,
  ⟨9551503918, 9551503920, v1913, v1913⟩,
  ⟨9552768937, 9552768939, v1939, v1939⟩,
  ⟨9553969240, 9553969242, v1963, v1963⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106]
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

def raw : List (Nat × Nat) := [(9458231534,9458231536),
  (9458832917,9458832919),
  (9459473618,9459473620),
  (9461034840,9461034842),
  (9461265059,9461265061),
  (9461893896,9461893898),
  (9463049481,9463049483),
  (9464057491,9464057493),
  (9464994032,9464994034),
  (9465738301,9465738303),
  (9466656153,9466656155),
  (9467579157,9467579159),
  (9468796082,9468796084),
  (9469724434,9469724436),
  (9470895444,9470895446),
  (9471204270,9471204272),
  (9472327779,9472327781),
  (9472682527,9472682529),
  (9474061315,9474061317),
  (9474669604,9474669606),
  (9475382896,9475382898),
  (9477346778,9477346780),
  (9477810865,9477810867),
  (9478889200,9478889202),
  (9479274059,9479274061),
  (9480149916,9480149918),
  (9481553303,9481553305),
  (9482293132,9482293134),
  (9482913209,9482913211),
  (9483969438,9483969440),
  (9484483785,9484483787),
  (9485748828,9485748830),
  (9486654660,9486654662),
  (9488132791,9488132793),
  (9488656432,9488656434),
  (9489605160,9489605162),
  (9490537859,9490537861),
  (9491110699,9491110701),
  (9491945188,9491945190),
  (9492502063,9492502065),
  (9494226645,9494226647),
  (9494783604,9494783606),
  (9495804893,9495804895),
  (9496727756,9496727758),
  (9497928309,9497928311),
  (9498371273,9498371275),
  (9499778955,9499778957),
  (9499995327,9499995329),
  (9501420824,9501420826),
  (9502206590,9502206592),
  (9502779391,9502779393),
  (9503313480,9503313482),
  (9504710875,9504710877),
  (9506050743,9506050745),
  (9507140730,9507140732),
  (9507799636,9507799638),
  (9508372550,9508372552),
  (9509229104,9509229106),
  (9510219272,9510219274),
  (9511024533,9511024535),
  (9512141743,9512141745),
  (9512753708,9512753710),
  (9513678124,9513678126),
  (9515178709,9515178711),
  (9515690628,9515690630),
  (9516393221,9516393223),
  (9517825095,9517825097),
  (9518911264,9518911266),
  (9519380627,9519380629),
  (9519900989,9519900991),
  (9521026662,9521026664),
  (9521699517,9521699519),
  (9522669188,9522669190),
  (9523888084,9523888086),
  (9525073211,9525073213),
  (9526018508,9526018510),
  (9526587676,9526587678),
  (9527588857,9527588859),
  (9528257087,9528257089),
  (9529060217,9529060219),
  (9530411831,9530411833),
  (9530953955,9530953957),
  (9532079067,9532079069),
  (9532556146,9532556148),
  (9533420612,9533420614),
  (9535283045,9535283047),
  (9535834715,9535834717),
  (9536607811,9536607813),
  (9537540359,9537540361),
  (9538488593,9538488595),
  (9539067996,9539067998),
  (9540041037,9540041039),
  (9540502334,9540502336),
  (9541870299,9541870301),
  (9543134608,9543134610),
  (9544018428,9544018430),
  (9544660398,9544660400),
  (9545705100,9545705102),
  (9546438547,9546438549),
  (9547363039,9547363041),
  (9548830249,9548830251),
  (9549072582,9549072584),
  (9549582122,9549582124),
  (9551073659,9551073661),
  (9551503918,9551503920),
  (9552768937,9552768939),
  (9553969240,9553969242)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G9020.ClosedWindow
