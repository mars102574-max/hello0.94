import Psi094.EM.G8284.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G8284.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G8284.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G8284 Generated.Psi094.EM.G8284.Core Generated.Psi094.EM.G8284.Phase3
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


def anc := _root_.Psi094.Tail.anchor 5 12
open Generated.Psi094.EM.G8284.Stencil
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
  ⟨8687281303, 8687281305, v32, v32⟩,
  ⟨8688664801, 8688664803, v60, v60⟩,
  ⟨8689199179, 8689199181, v71, v71⟩,
  ⟨8690321600, 8690321602, v94, v94⟩,
  ⟨8691625949, 8691625951, v120, v120⟩,
  ⟨8692053312, 8692053314, v129, v129⟩,
  ⟨8692881714, 8692881716, v146, v146⟩,
  ⟨8693682060, 8693682062, v162, v162⟩,
  ⟨8694121724, 8694121726, v171, v171⟩,
  ⟨8695801912, 8695801914, v205, v205⟩]
def setOfPairs1 : List Pair := [
  ⟨8696457508, 8696457510, v218, v218⟩,
  ⟨8697777343, 8697777345, v245, v245⟩,
  ⟨8698534053, 8698534055, v261, v261⟩,
  ⟨8699713934, 8699713936, v285, v285⟩,
  ⟨8700262571, 8700262573, v296, v296⟩,
  ⟨8700923252, 8700923254, v309, v309⟩,
  ⟨8702229668, 8702229670, v336, v336⟩,
  ⟨8703193838, 8703193840, v355, v355⟩,
  ⟨8703743224, 8703743226, v367, v367⟩,
  ⟨8704759419, 8704759421, v387, v387⟩]
def setOfPairs2 : List Pair := [
  ⟨8705533257, 8705533259, v403, v403⟩,
  ⟨8706255864, 8706255866, v418, v418⟩,
  ⟨8707994377, 8707994379, v453, v453⟩,
  ⟨8709039859, 8709039861, v474, v474⟩,
  ⟨8709622114, 8709622116, v486, v486⟩,
  ⟨8710231419, 8710231421, v499, v499⟩,
  ⟨8711319755, 8711319757, v521, v521⟩,
  ⟨8712012592, 8712012594, v535, v535⟩,
  ⟨8712986751, 8712986753, v555, v555⟩,
  ⟨8713816113, 8713816115, v572, v572⟩]
def setOfPairs3 : List Pair := [
  ⟨8714605314, 8714605316, v588, v588⟩,
  ⟨8716275299, 8716275301, v622, v622⟩,
  ⟨8716963504, 8716963506, v636, v636⟩,
  ⟨8717425584, 8717425586, v645, v645⟩,
  ⟨8718843079, 8718843081, v674, v674⟩,
  ⟨8719443096, 8719443098, v686, v686⟩,
  ⟨8720997885, 8720997887, v718, v718⟩,
  ⟨8721151328, 8721151330, v721, v721⟩,
  ⟨8722282794, 8722282796, v744, v744⟩,
  ⟨8722851409, 8722851411, v755, v755⟩]
def setOfPairs4 : List Pair := [
  ⟨8723887487, 8723887489, v776, v776⟩,
  ⟨8724638347, 8724638349, v792, v792⟩,
  ⟨8726140090, 8726140092, v822, v822⟩,
  ⟨8727293815, 8727293817, v846, v846⟩,
  ⟨8727831550, 8727831552, v857, v857⟩,
  ⟨8729034939, 8729034941, v881, v881⟩,
  ⟨8729710440, 8729710442, v895, v895⟩,
  ⟨8730138427, 8730138429, v904, v904⟩,
  ⟨8731093618, 8731093620, v923, v923⟩,
  ⟨8732623986, 8732623988, v954, v954⟩]
def setOfPairs5 : List Pair := [
  ⟨8733291277, 8733291279, v968, v968⟩,
  ⟨8733874024, 8733874026, v980, v980⟩,
  ⟨8734860428, 8734860430, v1000, v1000⟩,
  ⟨8736308988, 8736308990, v1029, v1029⟩,
  ⟨8737011081, 8737011083, v1043, v1043⟩,
  ⟨8738033017, 8738033019, v1064, v1064⟩,
  ⟨8738887671, 8738887673, v1082, v1082⟩,
  ⟨8739920063, 8739920065, v1103, v1103⟩,
  ⟨8740537779, 8740537781, v1115, v1115⟩,
  ⟨8741413861, 8741413863, v1133, v1133⟩]
def setOfPairs6 : List Pair := [
  ⟨8742057846, 8742057848, v1146, v1146⟩,
  ⟨8742891731, 8742891733, v1163, v1163⟩,
  ⟨8744345251, 8744345253, v1193, v1193⟩,
  ⟨8745536678, 8745536680, v1217, v1217⟩,
  ⟨8746467647, 8746467649, v1236, v1236⟩,
  ⟨8747142328, 8747142330, v1250, v1250⟩,
  ⟨8747588321, 8747588323, v1259, v1259⟩,
  ⟨8748950199, 8748950201, v1286, v1286⟩,
  ⟨8750011921, 8750011923, v1308, v1308⟩,
  ⟨8750422302, 8750422304, v1316, v1316⟩]
def setOfPairs7 : List Pair := [
  ⟨8751502445, 8751502447, v1338, v1338⟩,
  ⟨8752425560, 8752425562, v1357, v1357⟩,
  ⟨8753208461, 8753208463, v1373, v1373⟩,
  ⟨8754296320, 8754296322, v1395, v1395⟩,
  ⟨8755121989, 8755121991, v1412, v1412⟩,
  ⟨8756799126, 8756799128, v1446, v1446⟩,
  ⟨8757351858, 8757351860, v1457, v1457⟩,
  ⟨8758144133, 8758144135, v1473, v1473⟩,
  ⟨8758711364, 8758711366, v1485, v1485⟩,
  ⟨8759642012, 8759642014, v1504, v1504⟩]
def setOfPairs8 : List Pair := [
  ⟨8760767072, 8760767074, v1527, v1527⟩,
  ⟨8761134456, 8761134458, v1534, v1534⟩,
  ⟨8762849011, 8762849013, v1569, v1569⟩,
  ⟨8763282524, 8763282526, v1578, v1578⟩,
  ⟨8764647722, 8764647724, v1606, v1606⟩,
  ⟨8765737173, 8765737175, v1628, v1628⟩,
  ⟨8766064705, 8766064707, v1635, v1635⟩,
  ⟨8767221137, 8767221139, v1658, v1658⟩,
  ⟨8768039523, 8768039525, v1675, v1675⟩,
  ⟨8769146998, 8769147000, v1697, v1697⟩]
def setOfPairs9 : List Pair := [
  ⟨8770181224, 8770181226, v1718, v1718⟩,
  ⟨8770573107, 8770573109, v1726, v1726⟩,
  ⟨8771256088, 8771256090, v1740, v1740⟩,
  ⟨8772221624, 8772221626, v1760, v1760⟩,
  ⟨8774033292, 8774033294, v1797, v1797⟩,
  ⟨8774798719, 8774798721, v1812, v1812⟩,
  ⟨8775453053, 8775453055, v1826, v1826⟩,
  ⟨8776560689, 8776560691, v1848, v1848⟩,
  ⟨8777392989, 8777392991, v1865, v1865⟩,
  ⟨8777952702, 8777952704, v1876, v1876⟩]
def setOfPairs10 : List Pair := [
  ⟨8778770099, 8778770101, v1893, v1893⟩,
  ⟨8779881455, 8779881457, v1916, v1916⟩,
  ⟨8780855598, 8780855600, v1935, v1935⟩,
  ⟨8781789933, 8781789935, v1954, v1954⟩,
  ⟨8782708552, 8782708554, v1973, v1973⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104]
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

def raw : List (Nat × Nat) := [(8687281303,8687281305),
  (8688664801,8688664803),
  (8689199179,8689199181),
  (8690321600,8690321602),
  (8691625949,8691625951),
  (8692053312,8692053314),
  (8692881714,8692881716),
  (8693682060,8693682062),
  (8694121724,8694121726),
  (8695801912,8695801914),
  (8696457508,8696457510),
  (8697777343,8697777345),
  (8698534053,8698534055),
  (8699713934,8699713936),
  (8700262571,8700262573),
  (8700923252,8700923254),
  (8702229668,8702229670),
  (8703193838,8703193840),
  (8703743224,8703743226),
  (8704759419,8704759421),
  (8705533257,8705533259),
  (8706255864,8706255866),
  (8707994377,8707994379),
  (8709039859,8709039861),
  (8709622114,8709622116),
  (8710231419,8710231421),
  (8711319755,8711319757),
  (8712012592,8712012594),
  (8712986751,8712986753),
  (8713816113,8713816115),
  (8714605314,8714605316),
  (8716275299,8716275301),
  (8716963504,8716963506),
  (8717425584,8717425586),
  (8718843079,8718843081),
  (8719443096,8719443098),
  (8720997885,8720997887),
  (8721151328,8721151330),
  (8722282794,8722282796),
  (8722851409,8722851411),
  (8723887487,8723887489),
  (8724638347,8724638349),
  (8726140090,8726140092),
  (8727293815,8727293817),
  (8727831550,8727831552),
  (8729034939,8729034941),
  (8729710440,8729710442),
  (8730138427,8730138429),
  (8731093618,8731093620),
  (8732623986,8732623988),
  (8733291277,8733291279),
  (8733874024,8733874026),
  (8734860428,8734860430),
  (8736308988,8736308990),
  (8737011081,8737011083),
  (8738033017,8738033019),
  (8738887671,8738887673),
  (8739920063,8739920065),
  (8740537779,8740537781),
  (8741413861,8741413863),
  (8742057846,8742057848),
  (8742891731,8742891733),
  (8744345251,8744345253),
  (8745536678,8745536680),
  (8746467647,8746467649),
  (8747142328,8747142330),
  (8747588321,8747588323),
  (8748950199,8748950201),
  (8750011921,8750011923),
  (8750422302,8750422304),
  (8751502445,8751502447),
  (8752425560,8752425562),
  (8753208461,8753208463),
  (8754296320,8754296322),
  (8755121989,8755121991),
  (8756799126,8756799128),
  (8757351858,8757351860),
  (8758144133,8758144135),
  (8758711364,8758711366),
  (8759642012,8759642014),
  (8760767072,8760767074),
  (8761134456,8761134458),
  (8762849011,8762849013),
  (8763282524,8763282526),
  (8764647722,8764647724),
  (8765737173,8765737175),
  (8766064705,8766064707),
  (8767221137,8767221139),
  (8768039523,8768039525),
  (8769146998,8769147000),
  (8770181224,8770181226),
  (8770573107,8770573109),
  (8771256088,8771256090),
  (8772221624,8772221626),
  (8774033292,8774033294),
  (8774798719,8774798721),
  (8775453053,8775453055),
  (8776560689,8776560691),
  (8777392989,8777392991),
  (8777952702,8777952704),
  (8778770099,8778770101),
  (8779881455,8779881457),
  (8780855598,8780855600),
  (8781789933,8781789935),
  (8782708552,8782708554)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G8284.ClosedWindow
