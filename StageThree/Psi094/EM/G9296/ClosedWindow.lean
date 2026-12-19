import Psi094.EM.G9296.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G9296.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G9296.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G9296 Generated.Psi094.EM.G9296.Core Generated.Psi094.EM.G9296.Phase3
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


def anc := _root_.Psi094.Tail.anchor 18 4
open Generated.Psi094.EM.G9296.Stencil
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
  ⟨9748199030, 9748199032, v27, v27⟩,
  ⟨9748955631, 9748955633, v42, v42⟩,
  ⟨9749440932, 9749440934, v52, v52⟩,
  ⟨9750095669, 9750095671, v65, v65⟩,
  ⟨9751939571, 9751939573, v103, v103⟩,
  ⟨9752905519, 9752905521, v123, v123⟩,
  ⟨9753466689, 9753466691, v134, v134⟩,
  ⟨9754652095, 9754652097, v158, v158⟩,
  ⟨9755152982, 9755152984, v168, v168⟩,
  ⟨9756452500, 9756452502, v195, v195⟩]
def setOfPairs1 : List Pair := [
  ⟨9756734619, 9756734621, v200, v200⟩,
  ⟨9758051322, 9758051324, v227, v227⟩,
  ⟨9758895608, 9758895610, v244, v244⟩,
  ⟨9759622319, 9759622321, v259, v259⟩,
  ⟨9760562413, 9760562415, v278, v278⟩,
  ⟨9761256171, 9761256173, v292, v292⟩,
  ⟨9762551032, 9762551034, v319, v319⟩,
  ⟨9763704550, 9763704552, v342, v342⟩,
  ⟨9764640747, 9764640749, v361, v361⟩,
  ⟨9765532058, 9765532060, v379, v379⟩]
def setOfPairs2 : List Pair := [
  ⟨9766061517, 9766061519, v390, v390⟩,
  ⟨9766637946, 9766637948, v402, v402⟩,
  ⟨9767755738, 9767755740, v425, v425⟩,
  ⟨9768630477, 9768630479, v442, v442⟩,
  ⟨9769814828, 9769814830, v467, v467⟩,
  ⟨9770128757, 9770128759, v473, v473⟩,
  ⟨9772034057, 9772034059, v512, v512⟩,
  ⟨9772547749, 9772547751, v522, v522⟩,
  ⟨9773350034, 9773350036, v538, v538⟩,
  ⟨9774149179, 9774149181, v555, v555⟩]
def setOfPairs3 : List Pair := [
  ⟨9775035038, 9775035040, v573, v573⟩,
  ⟨9776482120, 9776482122, v602, v602⟩,
  ⟨9776963143, 9776963145, v612, v612⟩,
  ⟨9777617282, 9777617284, v625, v625⟩,
  ⟨9778348572, 9778348574, v640, v640⟩,
  ⟨9779540491, 9779540493, v664, v664⟩,
  ⟨9780099116, 9780099118, v676, v676⟩,
  ⟨9782099732, 9782099734, v716, v716⟩,
  ⟨9782412904, 9782412906, v723, v723⟩,
  ⟨9783455943, 9783455945, v744, v744⟩]
def setOfPairs4 : List Pair := [
  ⟨9784180692, 9784180694, v759, v759⟩,
  ⟨9785181038, 9785181040, v779, v779⟩,
  ⟨9785883267, 9785883269, v793, v793⟩,
  ⟨9786349508, 9786349510, v803, v803⟩,
  ⟨9787729141, 9787729143, v831, v831⟩,
  ⟨9788673479, 9788673481, v850, v850⟩,
  ⟨9789538577, 9789538579, v868, v868⟩,
  ⟨9790518895, 9790518897, v888, v888⟩,
  ⟨9791115630, 9791115632, v900, v900⟩,
  ⟨9792620364, 9792620366, v931, v931⟩]
def setOfPairs5 : List Pair := [
  ⟨9793421135, 9793421137, v947, v947⟩,
  ⟨9794052166, 9794052168, v960, v960⟩,
  ⟨9795105793, 9795105795, v981, v981⟩,
  ⟨9795796545, 9795796547, v995, v995⟩,
  ⟨9796765773, 9796765775, v1015, v1015⟩,
  ⟨9797347585, 9797347587, v1027, v1027⟩,
  ⟨9798093272, 9798093274, v1042, v1042⟩,
  ⟨9799439676, 9799439678, v1069, v1069⟩,
  ⟨9800945107, 9800945109, v1100, v1100⟩,
  ⟨9801407802, 9801407804, v1109, v1109⟩]
def setOfPairs6 : List Pair := [
  ⟨9802520621, 9802520623, v1132, v1132⟩,
  ⟨9802977051, 9802977053, v1141, v1141⟩,
  ⟨9803697146, 9803697148, v1156, v1156⟩,
  ⟨9804921514, 9804921516, v1181, v1181⟩,
  ⟨9805905396, 9805905398, v1201, v1201⟩,
  ⟨9806701828, 9806701830, v1217, v1217⟩,
  ⟨9807346482, 9807346484, v1230, v1230⟩,
  ⟨9808110950, 9808110952, v1246, v1246⟩,
  ⟨9809675006, 9809675008, v1278, v1278⟩,
  ⟨9810288496, 9810288498, v1290, v1290⟩]
def setOfPairs7 : List Pair := [
  ⟨9811182782, 9811182784, v1308, v1308⟩,
  ⟨9812543289, 9812543291, v1336, v1336⟩,
  ⟨9813453622, 9813453624, v1354, v1354⟩,
  ⟨9813703422, 9813703424, v1359, v1359⟩,
  ⟨9814697634, 9814697636, v1380, v1380⟩,
  ⟨9815386817, 9815386819, v1394, v1394⟩,
  ⟨9816272590, 9816272592, v1412, v1412⟩,
  ⟨9817448213, 9817448215, v1436, v1436⟩,
  ⟨9818540622, 9818540624, v1458, v1458⟩,
  ⟨9819423949, 9819423951, v1476, v1476⟩]
def setOfPairs8 : List Pair := [
  ⟨9820507273, 9820507275, v1498, v1498⟩,
  ⟨9821239099, 9821239101, v1513, v1513⟩,
  ⟨9821860870, 9821860872, v1525, v1525⟩,
  ⟨9823054327, 9823054329, v1550, v1550⟩,
  ⟨9824004648, 9824004650, v1569, v1569⟩,
  ⟨9824386285, 9824386287, v1577, v1577⟩,
  ⟨9825957567, 9825957569, v1609, v1609⟩,
  ⟨9826393112, 9826393114, v1618, v1618⟩,
  ⟨9826821838, 9826821840, v1626, v1626⟩,
  ⟨9828077143, 9828077145, v1652, v1652⟩]
def setOfPairs9 : List Pair := [
  ⟨9829749369, 9829749371, v1686, v1686⟩,
  ⟨9830579091, 9830579093, v1703, v1703⟩,
  ⟨9831172315, 9831172317, v1715, v1715⟩,
  ⟨9831792644, 9831792646, v1728, v1728⟩,
  ⟨9832969693, 9832969695, v1751, v1751⟩,
  ⟨9833528638, 9833528640, v1763, v1763⟩,
  ⟨9834613637, 9834613639, v1785, v1785⟩,
  ⟨9835112660, 9835112662, v1795, v1795⟩,
  ⟨9836475316, 9836475318, v1823, v1823⟩,
  ⟨9837400125, 9837400127, v1842, v1842⟩]
def setOfPairs10 : List Pair := [
  ⟨9838327696, 9838327698, v1860, v1860⟩,
  ⟨9839384591, 9839384593, v1882, v1882⟩,
  ⟨9839932028, 9839932030, v1893, v1893⟩,
  ⟨9841001479, 9841001481, v1915, v1915⟩,
  ⟨9842180660, 9842180662, v1939, v1939⟩,
  ⟨9842866112, 9842866114, v1953, v1953⟩,
  ⟨9843752390, 9843752392, v1971, v1971⟩]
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

def raw : List (Nat × Nat) := [(9748199030,9748199032),
  (9748955631,9748955633),
  (9749440932,9749440934),
  (9750095669,9750095671),
  (9751939571,9751939573),
  (9752905519,9752905521),
  (9753466689,9753466691),
  (9754652095,9754652097),
  (9755152982,9755152984),
  (9756452500,9756452502),
  (9756734619,9756734621),
  (9758051322,9758051324),
  (9758895608,9758895610),
  (9759622319,9759622321),
  (9760562413,9760562415),
  (9761256171,9761256173),
  (9762551032,9762551034),
  (9763704550,9763704552),
  (9764640747,9764640749),
  (9765532058,9765532060),
  (9766061517,9766061519),
  (9766637946,9766637948),
  (9767755738,9767755740),
  (9768630477,9768630479),
  (9769814828,9769814830),
  (9770128757,9770128759),
  (9772034057,9772034059),
  (9772547749,9772547751),
  (9773350034,9773350036),
  (9774149179,9774149181),
  (9775035038,9775035040),
  (9776482120,9776482122),
  (9776963143,9776963145),
  (9777617282,9777617284),
  (9778348572,9778348574),
  (9779540491,9779540493),
  (9780099116,9780099118),
  (9782099732,9782099734),
  (9782412904,9782412906),
  (9783455943,9783455945),
  (9784180692,9784180694),
  (9785181038,9785181040),
  (9785883267,9785883269),
  (9786349508,9786349510),
  (9787729141,9787729143),
  (9788673479,9788673481),
  (9789538577,9789538579),
  (9790518895,9790518897),
  (9791115630,9791115632),
  (9792620364,9792620366),
  (9793421135,9793421137),
  (9794052166,9794052168),
  (9795105793,9795105795),
  (9795796545,9795796547),
  (9796765773,9796765775),
  (9797347585,9797347587),
  (9798093272,9798093274),
  (9799439676,9799439678),
  (9800945107,9800945109),
  (9801407802,9801407804),
  (9802520621,9802520623),
  (9802977051,9802977053),
  (9803697146,9803697148),
  (9804921514,9804921516),
  (9805905396,9805905398),
  (9806701828,9806701830),
  (9807346482,9807346484),
  (9808110950,9808110952),
  (9809675006,9809675008),
  (9810288496,9810288498),
  (9811182782,9811182784),
  (9812543289,9812543291),
  (9813453622,9813453624),
  (9813703422,9813703424),
  (9814697634,9814697636),
  (9815386817,9815386819),
  (9816272590,9816272592),
  (9817448213,9817448215),
  (9818540622,9818540624),
  (9819423949,9819423951),
  (9820507273,9820507275),
  (9821239099,9821239101),
  (9821860870,9821860872),
  (9823054327,9823054329),
  (9824004648,9824004650),
  (9824386285,9824386287),
  (9825957567,9825957569),
  (9826393112,9826393114),
  (9826821838,9826821840),
  (9828077143,9828077145),
  (9829749369,9829749371),
  (9830579091,9830579093),
  (9831172315,9831172317),
  (9831792644,9831792646),
  (9832969693,9832969695),
  (9833528638,9833528640),
  (9834613637,9834613639),
  (9835112660,9835112662),
  (9836475316,9836475318),
  (9837400125,9837400127),
  (9838327696,9838327698),
  (9839384591,9839384593),
  (9839932028,9839932030),
  (9841001479,9841001481),
  (9842180660,9842180662),
  (9842866112,9842866114),
  (9843752390,9843752392)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G9296.ClosedWindow
