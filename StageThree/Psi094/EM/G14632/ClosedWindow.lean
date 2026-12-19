import Psi094.EM.G14632.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G14632.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G14632.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G14632 Generated.Psi094.EM.G14632.Core Generated.Psi094.EM.G14632.Phase3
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


def anc := _root_.Psi094.Tail.anchor 13 8
open Generated.Psi094.EM.G14632.Stencil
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
  ⟨15343521201, 15343521203, v29, v29⟩,
  ⟨15343968927, 15343968929, v38, v38⟩,
  ⟨15344537319, 15344537321, v50, v50⟩,
  ⟨15345708176, 15345708178, v74, v74⟩,
  ⟨15346198393, 15346198395, v84, v84⟩,
  ⟨15347210799, 15347210801, v104, v104⟩,
  ⟨15348562285, 15348562287, v132, v132⟩,
  ⟨15348881809, 15348881811, v138, v138⟩,
  ⟨15349271740, 15349271742, v146, v146⟩,
  ⟨15350462475, 15350462477, v170, v170⟩]
def setOfPairs1 : List Pair := [
  ⟨15351808462, 15351808464, v198, v198⟩,
  ⟨15352696160, 15352696162, v216, v216⟩,
  ⟨15353457352, 15353457354, v231, v231⟩,
  ⟨15354137725, 15354137727, v245, v245⟩,
  ⟨15355044814, 15355044816, v264, v264⟩,
  ⟨15355900002, 15355900004, v281, v281⟩,
  ⟨15356466528, 15356466530, v293, v293⟩,
  ⟨15357150176, 15357150178, v307, v307⟩,
  ⟨15357955730, 15357955732, v323, v323⟩,
  ⟨15359222018, 15359222020, v349, v349⟩]
def setOfPairs2 : List Pair := [
  ⟨15360217862, 15360217864, v369, v369⟩,
  ⟨15361066265, 15361066267, v386, v386⟩,
  ⟨15361942447, 15361942449, v404, v404⟩,
  ⟨15362583637, 15362583639, v417, v417⟩,
  ⟨15363303793, 15363303795, v432, v432⟩,
  ⟨15364384006, 15364384008, v454, v454⟩,
  ⟨15365528134, 15365528136, v477, v477⟩,
  ⟨15365820013, 15365820015, v483, v483⟩,
  ⟨15366754976, 15366754978, v502, v502⟩,
  ⟨15367292650, 15367292652, v513, v513⟩]
def setOfPairs3 : List Pair := [
  ⟨15368595632, 15368595634, v539, v539⟩,
  ⟨15369038539, 15369038541, v548, v548⟩,
  ⟨15370166285, 15370166287, v571, v571⟩,
  ⟨15371566042, 15371566044, v600, v600⟩,
  ⟨15372219988, 15372219990, v613, v613⟩,
  ⟨15373061726, 15373061728, v630, v630⟩,
  ⟨15373705121, 15373705123, v643, v643⟩,
  ⟨15374162948, 15374162950, v653, v653⟩,
  ⟨15375022541, 15375022543, v670, v670⟩,
  ⟨15376227482, 15376227484, v695, v695⟩]
def setOfPairs4 : List Pair := [
  ⟨15377098053, 15377098055, v712, v712⟩,
  ⟨15377537758, 15377537760, v721, v721⟩,
  ⟨15378719963, 15378719965, v745, v745⟩,
  ⟨15379840476, 15379840478, v768, v768⟩,
  ⟨15380285753, 15380285755, v777, v777⟩,
  ⟨15381572084, 15381572086, v803, v803⟩,
  ⟨15382140000, 15382140002, v815, v815⟩,
  ⟨15382984261, 15382984263, v832, v832⟩,
  ⟨15384184546, 15384184548, v857, v857⟩,
  ⟨15384543178, 15384543180, v864, v864⟩]
def setOfPairs5 : List Pair := [
  ⟨15385636943, 15385636945, v886, v886⟩,
  ⟨15386070678, 15386070680, v895, v895⟩,
  ⟨15386757740, 15386757742, v909, v909⟩,
  ⟨15387697200, 15387697202, v928, v928⟩,
  ⟨15389492065, 15389492067, v965, v965⟩,
  ⟨15390076498, 15390076500, v976, v976⟩,
  ⟨15390705779, 15390705781, v989, v989⟩,
  ⟨15391351053, 15391351055, v1002, v1002⟩,
  ⟨15392669915, 15392669917, v1029, v1029⟩,
  ⟨15393142210, 15393142212, v1039, v1039⟩]
def setOfPairs6 : List Pair := [
  ⟨15393633487, 15393633489, v1049, v1049⟩,
  ⟨15394910913, 15394910915, v1075, v1075⟩,
  ⟨15395627506, 15395627508, v1089, v1089⟩,
  ⟨15396571775, 15396571777, v1109, v1109⟩,
  ⟨15397315389, 15397315391, v1124, v1124⟩,
  ⟨15398063873, 15398063875, v1139, v1139⟩,
  ⟨15399157262, 15399157264, v1161, v1161⟩,
  ⟨15400098528, 15400098530, v1180, v1180⟩,
  ⟨15401116146, 15401116148, v1201, v1201⟩,
  ⟨15401989115, 15401989117, v1219, v1219⟩]
def setOfPairs7 : List Pair := [
  ⟨15402595526, 15402595528, v1231, v1231⟩,
  ⟨15403245442, 15403245444, v1244, v1244⟩,
  ⟨15403987749, 15403987751, v1259, v1259⟩,
  ⟨15404906623, 15404906625, v1278, v1278⟩,
  ⟨15405539742, 15405539744, v1291, v1291⟩,
  ⟨15406992688, 15406992690, v1321, v1321⟩,
  ⟨15407217906, 15407217908, v1325, v1325⟩,
  ⟨15409034982, 15409034984, v1362, v1362⟩,
  ⟨15409516673, 15409516675, v1372, v1372⟩,
  ⟨15410288620, 15410288622, v1388, v1388⟩]
def setOfPairs8 : List Pair := [
  ⟨15410820891, 15410820893, v1398, v1398⟩,
  ⟨15411600804, 15411600806, v1414, v1414⟩,
  ⟨15413114167, 15413114169, v1445, v1445⟩,
  ⟨15413544224, 15413544226, v1454, v1454⟩,
  ⟨15414302945, 15414302947, v1469, v1469⟩,
  ⟨15415202222, 15415202224, v1488, v1488⟩,
  ⟨15415603694, 15415603696, v1496, v1496⟩,
  ⟨15416798621, 15416798623, v1520, v1520⟩,
  ⟨15418041015, 15418041017, v1545, v1545⟩,
  ⟨15418709895, 15418709897, v1559, v1559⟩]
def setOfPairs9 : List Pair := [
  ⟨15419972777, 15419972779, v1585, v1585⟩,
  ⟨15420550526, 15420550528, v1596, v1596⟩,
  ⟨15421097365, 15421097367, v1608, v1608⟩,
  ⟨15422068903, 15422068905, v1627, v1627⟩,
  ⟨15422889006, 15422889008, v1644, v1644⟩,
  ⟨15423370186, 15423370188, v1654, v1654⟩,
  ⟨15424211398, 15424211400, v1671, v1671⟩,
  ⟨15425651888, 15425651890, v1700, v1700⟩,
  ⟨15426336509, 15426336511, v1714, v1714⟩,
  ⟨15427174761, 15427174763, v1731, v1731⟩]
def setOfPairs10 : List Pair := [
  ⟨15428117208, 15428117210, v1750, v1750⟩,
  ⟨15428749111, 15428749113, v1763, v1763⟩,
  ⟨15429928822, 15429928824, v1787, v1787⟩,
  ⟨15430731072, 15430731074, v1804, v1804⟩,
  ⟨15431397789, 15431397791, v1817, v1817⟩,
  ⟨15432117653, 15432117655, v1832, v1832⟩,
  ⟨15433133868, 15433133870, v1852, v1852⟩,
  ⟨15433927986, 15433927988, v1869, v1869⟩,
  ⟨15434464086, 15434464088, v1879, v1879⟩,
  ⟨15435062558, 15435062560, v1892, v1892⟩]
def setOfPairs11 : List Pair := [
  ⟨15436680010, 15436680012, v1925, v1925⟩,
  ⟨15437950231, 15437950233, v1950, v1950⟩,
  ⟨15438226516, 15438226518, v1956, v1956⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111, 112, 112]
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

def raw : List (Nat × Nat) := [(15343521201,15343521203),
  (15343968927,15343968929),
  (15344537319,15344537321),
  (15345708176,15345708178),
  (15346198393,15346198395),
  (15347210799,15347210801),
  (15348562285,15348562287),
  (15348881809,15348881811),
  (15349271740,15349271742),
  (15350462475,15350462477),
  (15351808462,15351808464),
  (15352696160,15352696162),
  (15353457352,15353457354),
  (15354137725,15354137727),
  (15355044814,15355044816),
  (15355900002,15355900004),
  (15356466528,15356466530),
  (15357150176,15357150178),
  (15357955730,15357955732),
  (15359222018,15359222020),
  (15360217862,15360217864),
  (15361066265,15361066267),
  (15361942447,15361942449),
  (15362583637,15362583639),
  (15363303793,15363303795),
  (15364384006,15364384008),
  (15365528134,15365528136),
  (15365820013,15365820015),
  (15366754976,15366754978),
  (15367292650,15367292652),
  (15368595632,15368595634),
  (15369038539,15369038541),
  (15370166285,15370166287),
  (15371566042,15371566044),
  (15372219988,15372219990),
  (15373061726,15373061728),
  (15373705121,15373705123),
  (15374162948,15374162950),
  (15375022541,15375022543),
  (15376227482,15376227484),
  (15377098053,15377098055),
  (15377537758,15377537760),
  (15378719963,15378719965),
  (15379840476,15379840478),
  (15380285753,15380285755),
  (15381572084,15381572086),
  (15382140000,15382140002),
  (15382984261,15382984263),
  (15384184546,15384184548),
  (15384543178,15384543180),
  (15385636943,15385636945),
  (15386070678,15386070680),
  (15386757740,15386757742),
  (15387697200,15387697202),
  (15389492065,15389492067),
  (15390076498,15390076500),
  (15390705779,15390705781),
  (15391351053,15391351055),
  (15392669915,15392669917),
  (15393142210,15393142212),
  (15393633487,15393633489),
  (15394910913,15394910915),
  (15395627506,15395627508),
  (15396571775,15396571777),
  (15397315389,15397315391),
  (15398063873,15398063875),
  (15399157262,15399157264),
  (15400098528,15400098530),
  (15401116146,15401116148),
  (15401989115,15401989117),
  (15402595526,15402595528),
  (15403245442,15403245444),
  (15403987749,15403987751),
  (15404906623,15404906625),
  (15405539742,15405539744),
  (15406992688,15406992690),
  (15407217906,15407217908),
  (15409034982,15409034984),
  (15409516673,15409516675),
  (15410288620,15410288622),
  (15410820891,15410820893),
  (15411600804,15411600806),
  (15413114167,15413114169),
  (15413544224,15413544226),
  (15414302945,15414302947),
  (15415202222,15415202224),
  (15415603694,15415603696),
  (15416798621,15416798623),
  (15418041015,15418041017),
  (15418709895,15418709897),
  (15419972777,15419972779),
  (15420550526,15420550528),
  (15421097365,15421097367),
  (15422068903,15422068905),
  (15422889006,15422889008),
  (15423370186,15423370188),
  (15424211398,15424211400),
  (15425651888,15425651890),
  (15426336509,15426336511),
  (15427174761,15427174763),
  (15428117208,15428117210),
  (15428749111,15428749113),
  (15429928822,15429928824),
  (15430731072,15430731074),
  (15431397789,15431397791),
  (15432117653,15432117655),
  (15433133868,15433133870),
  (15433927986,15433927988),
  (15434464086,15434464088),
  (15435062558,15435062560),
  (15436680010,15436680012),
  (15437950231,15437950233),
  (15438226516,15438226518)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G14632.ClosedWindow
