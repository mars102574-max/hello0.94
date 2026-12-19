import Psi094.EM.G12424.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G12424.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G12424.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G12424 Generated.Psi094.EM.G12424.Core Generated.Psi094.EM.G12424.Phase3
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


def anc := _root_.Psi094.Tail.anchor 3 14
open Generated.Psi094.EM.G12424.Stencil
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
  ⟨13028253815, 13028253817, v29, v29⟩,
  ⟨13028723068, 13028723070, v39, v39⟩,
  ⟨13030071213, 13030071215, v66, v66⟩,
  ⟨13030309045, 13030309047, v71, v71⟩,
  ⟨13032128592, 13032128594, v108, v108⟩,
  ⟨13033050371, 13033050373, v127, v127⟩,
  ⟨13033534664, 13033534666, v136, v136⟩,
  ⟨13034606366, 13034606368, v158, v158⟩,
  ⟨13035370761, 13035370763, v174, v174⟩,
  ⟨13035930277, 13035930279, v185, v185⟩]
def setOfPairs1 : List Pair := [
  ⟨13036920792, 13036920794, v205, v205⟩,
  ⟨13037428630, 13037428632, v216, v216⟩,
  ⟨13039025662, 13039025664, v248, v248⟩,
  ⟨13039524936, 13039524938, v258, v258⟩,
  ⟨13040192429, 13040192431, v272, v272⟩,
  ⟨13041309886, 13041309888, v295, v295⟩,
  ⟨13042128360, 13042128362, v311, v311⟩,
  ⟨13043531781, 13043531783, v340, v340⟩,
  ⟨13044058990, 13044058992, v351, v351⟩,
  ⟨13044837046, 13044837048, v366, v366⟩]
def setOfPairs2 : List Pair := [
  ⟨13045650128, 13045650130, v383, v383⟩,
  ⟨13046784245, 13046784247, v406, v406⟩,
  ⟨13047173094, 13047173096, v414, v414⟩,
  ⟨13047820945, 13047820947, v427, v427⟩,
  ⟨13048849774, 13048849776, v448, v448⟩,
  ⟨13049876062, 13049876064, v469, v469⟩,
  ⟨13051314337, 13051314339, v498, v498⟩,
  ⟨13052009295, 13052009297, v512, v512⟩,
  ⟨13052881634, 13052881636, v530, v530⟩,
  ⟨13053285994, 13053285996, v538, v538⟩]
def setOfPairs3 : List Pair := [
  ⟨13054233154, 13054233156, v558, v558⟩,
  ⟨13055206341, 13055206343, v577, v577⟩,
  ⟨13056153805, 13056153807, v597, v597⟩,
  ⟨13057186388, 13057186390, v618, v618⟩,
  ⟨13057511447, 13057511449, v624, v624⟩,
  ⟨13058237240, 13058237242, v639, v639⟩,
  ⟨13059609088, 13059609090, v667, v667⟩,
  ⟨13060520040, 13060520042, v685, v685⟩,
  ⟨13061104894, 13061104896, v697, v697⟩,
  ⟨13062644262, 13062644264, v729, v729⟩]
def setOfPairs4 : List Pair := [
  ⟨13063267092, 13063267094, v741, v741⟩,
  ⟨13064151613, 13064151615, v759, v759⟩,
  ⟨13064585556, 13064585558, v768, v768⟩,
  ⟨13065467495, 13065467497, v786, v786⟩,
  ⟨13066099643, 13066099645, v799, v799⟩,
  ⟨13067210813, 13067210815, v822, v822⟩,
  ⟨13068278750, 13068278752, v843, v843⟩,
  ⟨13068929678, 13068929680, v857, v857⟩,
  ⟨13070419153, 13070419155, v887, v887⟩,
  ⟨13070734062, 13070734064, v893, v893⟩]
def setOfPairs5 : List Pair := [
  ⟨13071890468, 13071890470, v917, v917⟩,
  ⟨13072550269, 13072550271, v930, v930⟩,
  ⟨13073450431, 13073450433, v949, v949⟩,
  ⟨13074438811, 13074438813, v969, v969⟩,
  ⟨13075075669, 13075075671, v982, v982⟩,
  ⟨13076095618, 13076095620, v1002, v1002⟩,
  ⟨13077008577, 13077008579, v1021, v1021⟩,
  ⟨13077258720, 13077258722, v1026, v1026⟩,
  ⟨13078082488, 13078082490, v1043, v1043⟩,
  ⟨13079958247, 13079958249, v1081, v1081⟩]
def setOfPairs6 : List Pair := [
  ⟨13080822394, 13080822396, v1099, v1099⟩,
  ⟨13081428263, 13081428265, v1111, v1111⟩,
  ⟨13082045183, 13082045185, v1123, v1123⟩,
  ⟨13083057307, 13083057309, v1144, v1144⟩,
  ⟨13083831737, 13083831739, v1160, v1160⟩,
  ⟨13084523771, 13084523773, v1174, v1174⟩,
  ⟨13085399081, 13085399083, v1192, v1192⟩,
  ⟨13086267216, 13086267218, v1209, v1209⟩,
  ⟨13087313819, 13087313821, v1231, v1231⟩,
  ⟨13088354651, 13088354653, v1252, v1252⟩]
def setOfPairs7 : List Pair := [
  ⟨13088868762, 13088868764, v1262, v1262⟩,
  ⟨13090230006, 13090230008, v1290, v1290⟩,
  ⟨13090683235, 13090683237, v1299, v1299⟩,
  ⟨13091692915, 13091692917, v1320, v1320⟩,
  ⟨13093055355, 13093055357, v1347, v1347⟩,
  ⟨13093487802, 13093487804, v1356, v1356⟩,
  ⟨13093982545, 13093982547, v1366, v1366⟩,
  ⟨13094872133, 13094872135, v1384, v1384⟩,
  ⟨13095805380, 13095805382, v1403, v1403⟩,
  ⟨13096491008, 13096491010, v1417, v1417⟩]
def setOfPairs8 : List Pair := [
  ⟨13097801765, 13097801767, v1444, v1444⟩,
  ⟨13098709749, 13098709751, v1462, v1462⟩,
  ⟨13099838013, 13099838015, v1485, v1485⟩,
  ⟨13100607279, 13100607281, v1501, v1501⟩,
  ⟨13101413244, 13101413246, v1517, v1517⟩,
  ⟨13101804489, 13101804491, v1525, v1525⟩,
  ⟨13102528325, 13102528327, v1540, v1540⟩,
  ⟨13104079413, 13104079415, v1572, v1572⟩,
  ⟨13104788160, 13104788162, v1586, v1586⟩,
  ⟨13105178713, 13105178715, v1594, v1594⟩]
def setOfPairs9 : List Pair := [
  ⟨13106430944, 13106430946, v1620, v1620⟩,
  ⟨13106854939, 13106854941, v1628, v1628⟩,
  ⟨13108334815, 13108334817, v1658, v1658⟩,
  ⟨13109053632, 13109053634, v1673, v1673⟩,
  ⟨13110294871, 13110294873, v1698, v1698⟩,
  ⟨13110787412, 13110787414, v1708, v1708⟩,
  ⟨13111801644, 13111801646, v1729, v1729⟩,
  ⟨13112374378, 13112374380, v1740, v1740⟩,
  ⟨13113328152, 13113328154, v1760, v1760⟩,
  ⟨13114059028, 13114059030, v1775, v1775⟩]
def setOfPairs10 : List Pair := [
  ⟨13114543507, 13114543509, v1785, v1785⟩,
  ⟨13115716333, 13115716335, v1808, v1808⟩,
  ⟨13117164704, 13117164706, v1838, v1838⟩,
  ⟨13118001958, 13118001960, v1855, v1855⟩,
  ⟨13118684874, 13118684876, v1869, v1869⟩,
  ⟨13119157259, 13119157261, v1878, v1878⟩,
  ⟨13120428345, 13120428347, v1904, v1904⟩,
  ⟨13121319861, 13121319863, v1922, v1922⟩,
  ⟨13121946085, 13121946087, v1935, v1935⟩,
  ⟨13122801123, 13122801125, v1953, v1953⟩]
def setOfPairs11 : List Pair := [
  ⟨13123836997, 13123836999, v1974, v1974⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110]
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
private theorem signsPart11 : setOfPairs11.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signs : data.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by
  simp only [data,List.all_append,signsPart0,signsPart1,signsPart2,signsPart3,signsPart4,signsPart5,signsPart6,signsPart7,signsPart8,signsPart9,signsPart10,signsPart11,Bool.true_and]

def raw : List (Nat × Nat) := [(13028253815,13028253817),
  (13028723068,13028723070),
  (13030071213,13030071215),
  (13030309045,13030309047),
  (13032128592,13032128594),
  (13033050371,13033050373),
  (13033534664,13033534666),
  (13034606366,13034606368),
  (13035370761,13035370763),
  (13035930277,13035930279),
  (13036920792,13036920794),
  (13037428630,13037428632),
  (13039025662,13039025664),
  (13039524936,13039524938),
  (13040192429,13040192431),
  (13041309886,13041309888),
  (13042128360,13042128362),
  (13043531781,13043531783),
  (13044058990,13044058992),
  (13044837046,13044837048),
  (13045650128,13045650130),
  (13046784245,13046784247),
  (13047173094,13047173096),
  (13047820945,13047820947),
  (13048849774,13048849776),
  (13049876062,13049876064),
  (13051314337,13051314339),
  (13052009295,13052009297),
  (13052881634,13052881636),
  (13053285994,13053285996),
  (13054233154,13054233156),
  (13055206341,13055206343),
  (13056153805,13056153807),
  (13057186388,13057186390),
  (13057511447,13057511449),
  (13058237240,13058237242),
  (13059609088,13059609090),
  (13060520040,13060520042),
  (13061104894,13061104896),
  (13062644262,13062644264),
  (13063267092,13063267094),
  (13064151613,13064151615),
  (13064585556,13064585558),
  (13065467495,13065467497),
  (13066099643,13066099645),
  (13067210813,13067210815),
  (13068278750,13068278752),
  (13068929678,13068929680),
  (13070419153,13070419155),
  (13070734062,13070734064),
  (13071890468,13071890470),
  (13072550269,13072550271),
  (13073450431,13073450433),
  (13074438811,13074438813),
  (13075075669,13075075671),
  (13076095618,13076095620),
  (13077008577,13077008579),
  (13077258720,13077258722),
  (13078082488,13078082490),
  (13079958247,13079958249),
  (13080822394,13080822396),
  (13081428263,13081428265),
  (13082045183,13082045185),
  (13083057307,13083057309),
  (13083831737,13083831739),
  (13084523771,13084523773),
  (13085399081,13085399083),
  (13086267216,13086267218),
  (13087313819,13087313821),
  (13088354651,13088354653),
  (13088868762,13088868764),
  (13090230006,13090230008),
  (13090683235,13090683237),
  (13091692915,13091692917),
  (13093055355,13093055357),
  (13093487802,13093487804),
  (13093982545,13093982547),
  (13094872133,13094872135),
  (13095805380,13095805382),
  (13096491008,13096491010),
  (13097801765,13097801767),
  (13098709749,13098709751),
  (13099838013,13099838015),
  (13100607279,13100607281),
  (13101413244,13101413246),
  (13101804489,13101804491),
  (13102528325,13102528327),
  (13104079413,13104079415),
  (13104788160,13104788162),
  (13105178713,13105178715),
  (13106430944,13106430946),
  (13106854939,13106854941),
  (13108334815,13108334817),
  (13109053632,13109053634),
  (13110294871,13110294873),
  (13110787412,13110787414),
  (13111801644,13111801646),
  (13112374378,13112374380),
  (13113328152,13113328154),
  (13114059028,13114059030),
  (13114543507,13114543509),
  (13115716333,13115716335),
  (13117164704,13117164706),
  (13118001958,13118001960),
  (13118684874,13118684876),
  (13119157259,13119157261),
  (13120428345,13120428347),
  (13121319861,13121319863),
  (13121946085,13121946087),
  (13122801123,13122801125),
  (13123836997,13123836999)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G12424.ClosedWindow
