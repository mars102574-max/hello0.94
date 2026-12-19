import Psi094.EM.G14540.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G14540.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G14540.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G14540 Generated.Psi094.EM.G14540.Core Generated.Psi094.EM.G14540.Phase3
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
open Generated.Psi094.EM.G14540.Stencil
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
  ⟨15246299461, 15246299463, v14, v14⟩,
  ⟨15247387504, 15247387506, v36, v36⟩,
  ⟨15247768998, 15247769000, v44, v44⟩,
  ⟨15248599327, 15248599329, v61, v61⟩,
  ⟨15249597842, 15249597844, v81, v81⟩,
  ⟨15250668576, 15250668578, v103, v103⟩,
  ⟨15251157606, 15251157608, v113, v113⟩,
  ⟨15251937409, 15251937411, v129, v129⟩,
  ⟨15252904524, 15252904526, v148, v148⟩,
  ⟨15253926506, 15253926508, v169, v169⟩]
def setOfPairs1 : List Pair := [
  ⟨15254141075, 15254141077, v173, v173⟩,
  ⟨15255192513, 15255192515, v195, v195⟩,
  ⟨15256379157, 15256379159, v219, v219⟩,
  ⟨15257924519, 15257924521, v250, v250⟩,
  ⟨15258251201, 15258251203, v257, v257⟩,
  ⟨15258893803, 15258893805, v270, v270⟩,
  ⟨15259614925, 15259614927, v285, v285⟩,
  ⟨15260533680, 15260533682, v304, v304⟩,
  ⟨15261401502, 15261401504, v321, v321⟩,
  ⟨15261905490, 15261905492, v331, v331⟩]
def setOfPairs2 : List Pair := [
  ⟨15263218334, 15263218336, v358, v358⟩,
  ⟨15263916181, 15263916183, v372, v372⟩,
  ⟨15264643073, 15264643075, v387, v387⟩,
  ⟨15265927045, 15265927047, v413, v413⟩,
  ⟨15266809752, 15266809754, v431, v431⟩,
  ⟨15267286297, 15267286299, v441, v441⟩,
  ⟨15268217362, 15268217364, v460, v460⟩,
  ⟨15269280414, 15269280416, v481, v481⟩,
  ⟨15270201514, 15270201516, v500, v500⟩,
  ⟨15270793665, 15270793667, v512, v512⟩]
def setOfPairs3 : List Pair := [
  ⟨15271593115, 15271593117, v529, v529⟩,
  ⟨15272190211, 15272190213, v541, v541⟩,
  ⟨15272666506, 15272666508, v550, v550⟩,
  ⟨15274433416, 15274433418, v586, v586⟩,
  ⟨15275118980, 15275118982, v600, v600⟩,
  ⟨15276167716, 15276167718, v622, v622⟩,
  ⟨15276973986, 15276973988, v638, v638⟩,
  ⟨15277724884, 15277724886, v653, v653⟩,
  ⟨15278580835, 15278580837, v671, v671⟩,
  ⟨15279078525, 15279078527, v681, v681⟩]
def setOfPairs4 : List Pair := [
  ⟨15279858528, 15279858530, v697, v697⟩,
  ⟨15281111169, 15281111171, v722, v722⟩,
  ⟨15281797118, 15281797120, v736, v736⟩,
  ⟨15282564204, 15282564206, v752, v752⟩,
  ⟨15283525277, 15283525279, v771, v771⟩,
  ⟨15284172832, 15284172834, v784, v784⟩,
  ⟨15285350154, 15285350156, v808, v808⟩,
  ⟨15286198872, 15286198874, v826, v826⟩,
  ⟨15287422420, 15287422422, v851, v851⟩,
  ⟨15287936158, 15287936160, v861, v861⟩]
def setOfPairs5 : List Pair := [
  ⟨15288693675, 15288693677, v876, v876⟩,
  ⟨15289238420, 15289238422, v888, v888⟩,
  ⟨15290334222, 15290334224, v910, v910⟩,
  ⟨15291013444, 15291013446, v924, v924⟩,
  ⟨15291826407, 15291826409, v940, v940⟩,
  ⟨15292431792, 15292431794, v952, v952⟩,
  ⟨15294194259, 15294194261, v988, v988⟩,
  ⟨15295046152, 15295046154, v1006, v1006⟩,
  ⟨15295490033, 15295490035, v1015, v1015⟩,
  ⟨15296175713, 15296175715, v1029, v1029⟩]
def setOfPairs6 : List Pair := [
  ⟨15297225684, 15297225686, v1050, v1050⟩,
  ⟨15297798911, 15297798913, v1062, v1062⟩,
  ⟨15299129327, 15299129329, v1089, v1089⟩,
  ⟨15299929927, 15299929929, v1105, v1105⟩,
  ⟨15300082575, 15300082577, v1108, v1108⟩,
  ⟨15301306515, 15301306517, v1133, v1133⟩,
  ⟨15302088919, 15302088921, v1149, v1149⟩,
  ⟨15302790377, 15302790379, v1163, v1163⟩,
  ⟨15304144829, 15304144831, v1191, v1191⟩,
  ⟨15305273012, 15305273014, v1214, v1214⟩]
def setOfPairs7 : List Pair := [
  ⟨15305588250, 15305588252, v1220, v1220⟩,
  ⟨15306808831, 15306808833, v1245, v1245⟩,
  ⟨15307526671, 15307526673, v1260, v1260⟩,
  ⟨15308182373, 15308182375, v1273, v1273⟩,
  ⟨15308666241, 15308666243, v1283, v1283⟩,
  ⟨15309461884, 15309461886, v1299, v1299⟩,
  ⟨15310864290, 15310864292, v1327, v1327⟩,
  ⟨15311513661, 15311513663, v1341, v1341⟩,
  ⟨15312613994, 15312613996, v1363, v1363⟩,
  ⟨15313157325, 15313157327, v1374, v1374⟩]
def setOfPairs8 : List Pair := [
  ⟨15314371245, 15314371247, v1399, v1399⟩,
  ⟨15315249271, 15315249273, v1417, v1417⟩,
  ⟨15315760484, 15315760486, v1427, v1427⟩,
  ⟨15316740381, 15316740383, v1447, v1447⟩,
  ⟨15317552641, 15317552643, v1464, v1464⟩,
  ⟨15318837134, 15318837136, v1490, v1490⟩,
  ⟨15318943568, 15318943570, v1492, v1492⟩,
  ⟨15319806766, 15319806768, v1509, v1509⟩,
  ⟨15320724470, 15320724472, v1528, v1528⟩,
  ⟨15321352354, 15321352356, v1541, v1541⟩]
def setOfPairs9 : List Pair := [
  ⟨15323004243, 15323004245, v1574, v1574⟩,
  ⟨15323861191, 15323861193, v1592, v1592⟩,
  ⟨15324677827, 15324677829, v1609, v1609⟩,
  ⟨15325329008, 15325329010, v1622, v1622⟩,
  ⟨15325829158, 15325829160, v1632, v1632⟩,
  ⟨15326784406, 15326784408, v1651, v1651⟩,
  ⟨15327772888, 15327772890, v1672, v1672⟩,
  ⟨15328468076, 15328468078, v1686, v1686⟩,
  ⟨15329355837, 15329355839, v1704, v1704⟩,
  ⟨15330115542, 15330115544, v1719, v1719⟩]
def setOfPairs10 : List Pair := [
  ⟨15331060172, 15331060174, v1738, v1738⟩,
  ⟨15332310863, 15332310865, v1764, v1764⟩,
  ⟨15332931180, 15332931182, v1776, v1776⟩,
  ⟨15333324456, 15333324458, v1784, v1784⟩,
  ⟨15335035699, 15335035701, v1819, v1819⟩,
  ⟨15335659792, 15335659794, v1832, v1832⟩,
  ⟨15336375596, 15336375598, v1847, v1847⟩,
  ⟨15336846826, 15336846828, v1856, v1856⟩,
  ⟨15337981697, 15337981699, v1879, v1879⟩,
  ⟨15338376423, 15338376425, v1887, v1887⟩]
def setOfPairs11 : List Pair := [
  ⟨15339400073, 15339400075, v1908, v1908⟩,
  ⟨15340272219, 15340272221, v1926, v1926⟩,
  ⟨15341764146, 15341764148, v1956, v1956⟩,
  ⟨15342194380, 15342194382, v1965, v1965⟩]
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

def raw : List (Nat × Nat) := [(15246299461,15246299463),
  (15247387504,15247387506),
  (15247768998,15247769000),
  (15248599327,15248599329),
  (15249597842,15249597844),
  (15250668576,15250668578),
  (15251157606,15251157608),
  (15251937409,15251937411),
  (15252904524,15252904526),
  (15253926506,15253926508),
  (15254141075,15254141077),
  (15255192513,15255192515),
  (15256379157,15256379159),
  (15257924519,15257924521),
  (15258251201,15258251203),
  (15258893803,15258893805),
  (15259614925,15259614927),
  (15260533680,15260533682),
  (15261401502,15261401504),
  (15261905490,15261905492),
  (15263218334,15263218336),
  (15263916181,15263916183),
  (15264643073,15264643075),
  (15265927045,15265927047),
  (15266809752,15266809754),
  (15267286297,15267286299),
  (15268217362,15268217364),
  (15269280414,15269280416),
  (15270201514,15270201516),
  (15270793665,15270793667),
  (15271593115,15271593117),
  (15272190211,15272190213),
  (15272666506,15272666508),
  (15274433416,15274433418),
  (15275118980,15275118982),
  (15276167716,15276167718),
  (15276973986,15276973988),
  (15277724884,15277724886),
  (15278580835,15278580837),
  (15279078525,15279078527),
  (15279858528,15279858530),
  (15281111169,15281111171),
  (15281797118,15281797120),
  (15282564204,15282564206),
  (15283525277,15283525279),
  (15284172832,15284172834),
  (15285350154,15285350156),
  (15286198872,15286198874),
  (15287422420,15287422422),
  (15287936158,15287936160),
  (15288693675,15288693677),
  (15289238420,15289238422),
  (15290334222,15290334224),
  (15291013444,15291013446),
  (15291826407,15291826409),
  (15292431792,15292431794),
  (15294194259,15294194261),
  (15295046152,15295046154),
  (15295490033,15295490035),
  (15296175713,15296175715),
  (15297225684,15297225686),
  (15297798911,15297798913),
  (15299129327,15299129329),
  (15299929927,15299929929),
  (15300082575,15300082577),
  (15301306515,15301306517),
  (15302088919,15302088921),
  (15302790377,15302790379),
  (15304144829,15304144831),
  (15305273012,15305273014),
  (15305588250,15305588252),
  (15306808831,15306808833),
  (15307526671,15307526673),
  (15308182373,15308182375),
  (15308666241,15308666243),
  (15309461884,15309461886),
  (15310864290,15310864292),
  (15311513661,15311513663),
  (15312613994,15312613996),
  (15313157325,15313157327),
  (15314371245,15314371247),
  (15315249271,15315249273),
  (15315760484,15315760486),
  (15316740381,15316740383),
  (15317552641,15317552643),
  (15318837134,15318837136),
  (15318943568,15318943570),
  (15319806766,15319806768),
  (15320724470,15320724472),
  (15321352354,15321352356),
  (15323004243,15323004245),
  (15323861191,15323861193),
  (15324677827,15324677829),
  (15325329008,15325329010),
  (15325829158,15325829160),
  (15326784406,15326784408),
  (15327772888,15327772890),
  (15328468076,15328468078),
  (15329355837,15329355839),
  (15330115542,15330115544),
  (15331060172,15331060174),
  (15332310863,15332310865),
  (15332931180,15332931182),
  (15333324456,15333324458),
  (15335035699,15335035701),
  (15335659792,15335659794),
  (15336375596,15336375598),
  (15336846826,15336846828),
  (15337981697,15337981699),
  (15338376423,15338376425),
  (15339400073,15339400075),
  (15340272219,15340272221),
  (15341764146,15341764148),
  (15342194380,15342194382)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G14540.ClosedWindow
