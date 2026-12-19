import Psi094.EM.G12976.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G12976.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G12976.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G12976 Generated.Psi094.EM.G12976.Core Generated.Psi094.EM.G12976.Phase3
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


def anc := _root_.Psi094.Tail.anchor 19 4
open Generated.Psi094.EM.G12976.Stencil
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
  ⟨13607373969, 13607373971, v35, v35⟩,
  ⟨13608386478, 13608386480, v56, v56⟩,
  ⟨13609188645, 13609188647, v72, v72⟩,
  ⟨13609716766, 13609716768, v83, v83⟩,
  ⟨13610335065, 13610335067, v95, v95⟩,
  ⟨13612068774, 13612068776, v131, v131⟩,
  ⟨13612591927, 13612591929, v141, v141⟩,
  ⟨13613482842, 13613482844, v160, v160⟩,
  ⟨13614671630, 13614671632, v184, v184⟩,
  ⟨13615232475, 13615232477, v195, v195⟩]
def setOfPairs1 : List Pair := [
  ⟨13616120994, 13616120996, v213, v213⟩,
  ⟨13616818163, 13616818165, v227, v227⟩,
  ⟨13617374554, 13617374556, v239, v239⟩,
  ⟨13618391241, 13618391243, v259, v259⟩,
  ⟨13619068320, 13619068322, v273, v273⟩,
  ⟨13620601589, 13620601591, v304, v304⟩,
  ⟨13621421054, 13621421056, v321, v321⟩,
  ⟨13622188782, 13622188784, v337, v337⟩,
  ⟨13623165030, 13623165032, v357, v357⟩,
  ⟨13623455788, 13623455790, v362, v362⟩]
def setOfPairs2 : List Pair := [
  ⟨13624869794, 13624869796, v391, v391⟩,
  ⟨13625598768, 13625598770, v406, v406⟩,
  ⟨13626353969, 13626353971, v421, v421⟩,
  ⟨13627009779, 13627009781, v435, v435⟩,
  ⟨13628166575, 13628166577, v458, v458⟩,
  ⟨13628719072, 13628719074, v469, v469⟩,
  ⟨13629654350, 13629654352, v489, v489⟩,
  ⟨13630317995, 13630317997, v502, v502⟩,
  ⟨13632223684, 13632223686, v541, v541⟩,
  ⟨13632720432, 13632720434, v551, v551⟩]
def setOfPairs3 : List Pair := [
  ⟨13633297795, 13633297797, v563, v563⟩,
  ⟨13634328708, 13634328710, v584, v584⟩,
  ⟨13634770585, 13634770587, v593, v593⟩,
  ⟨13635713237, 13635713239, v612, v612⟩,
  ⟨13636484172, 13636484174, v627, v627⟩,
  ⟨13637633391, 13637633393, v651, v651⟩,
  ⟨13638206120, 13638206122, v663, v663⟩,
  ⟨13639310651, 13639310653, v685, v685⟩,
  ⟨13640341925, 13640341927, v706, v706⟩,
  ⟨13641125254, 13641125256, v722, v722⟩]
def setOfPairs4 : List Pair := [
  ⟨13642125934, 13642125936, v742, v742⟩,
  ⟨13642662405, 13642662407, v753, v753⟩,
  ⟨13643651064, 13643651066, v773, v773⟩,
  ⟨13644667691, 13644667693, v794, v794⟩,
  ⟨13645755187, 13645755189, v816, v816⟩,
  ⟨13646127764, 13646127766, v824, v824⟩,
  ⟨13646429221, 13646429223, v830, v830⟩,
  ⟨13647613905, 13647613907, v854, v854⟩,
  ⟨13648647635, 13648647637, v875, v875⟩,
  ⟨13650030180, 13650030182, v903, v903⟩]
def setOfPairs5 : List Pair := [
  ⟨13650848139, 13650848141, v920, v920⟩,
  ⟨13651396846, 13651396848, v931, v931⟩,
  ⟨13652528407, 13652528409, v954, v954⟩,
  ⟨13653230013, 13653230015, v968, v968⟩,
  ⟨13653857680, 13653857682, v981, v981⟩,
  ⟨13654434592, 13654434594, v993, v993⟩,
  ⟨13655795379, 13655795381, v1020, v1020⟩,
  ⟨13656600644, 13656600646, v1037, v1037⟩,
  ⟨13657233413, 13657233415, v1050, v1050⟩,
  ⟨13658214061, 13658214063, v1070, v1070⟩]
def setOfPairs6 : List Pair := [
  ⟨13659234867, 13659234869, v1090, v1090⟩,
  ⟨13659851249, 13659851251, v1103, v1103⟩,
  ⟨13661170178, 13661170180, v1130, v1130⟩,
  ⟨13662020404, 13662020406, v1147, v1147⟩,
  ⟨13662976095, 13662976097, v1166, v1166⟩,
  ⟨13663335944, 13663335946, v1174, v1174⟩,
  ⟨13664067910, 13664067912, v1189, v1189⟩,
  ⟨13665374349, 13665374351, v1215, v1215⟩,
  ⟨13665638398, 13665638400, v1221, v1221⟩,
  ⟨13666646235, 13666646237, v1241, v1241⟩]
def setOfPairs7 : List Pair := [
  ⟨13667514513, 13667514515, v1259, v1259⟩,
  ⟨13669100740, 13669100742, v1291, v1291⟩,
  ⟨13669967877, 13669967879, v1309, v1309⟩,
  ⟨13670438334, 13670438336, v1318, v1318⟩,
  ⟨13671086475, 13671086477, v1331, v1331⟩,
  ⟨13671951821, 13671951823, v1349, v1349⟩,
  ⟨13673057249, 13673057251, v1372, v1372⟩,
  ⟨13674003600, 13674003602, v1391, v1391⟩,
  ⟨13674535419, 13674535421, v1402, v1402⟩,
  ⟨13675459395, 13675459397, v1420, v1420⟩]
def setOfPairs8 : List Pair := [
  ⟨13676282883, 13676282885, v1437, v1437⟩,
  ⟨13676890711, 13676890713, v1450, v1450⟩,
  ⟨13678148103, 13678148105, v1475, v1475⟩,
  ⟨13679420240, 13679420242, v1501, v1501⟩,
  ⟨13679792630, 13679792632, v1509, v1509⟩,
  ⟨13681231904, 13681231906, v1538, v1538⟩,
  ⟨13681635886, 13681635888, v1546, v1546⟩,
  ⟨13682395024, 13682395026, v1562, v1562⟩,
  ⟨13683338866, 13683338868, v1581, v1581⟩,
  ⟨13683845024, 13683845026, v1591, v1591⟩]
def setOfPairs9 : List Pair := [
  ⟨13684479925, 13684479927, v1604, v1604⟩,
  ⟨13686295717, 13686295719, v1641, v1641⟩,
  ⟨13686626999, 13686627001, v1648, v1648⟩,
  ⟨13687599842, 13687599844, v1667, v1667⟩,
  ⟨13688608871, 13688608873, v1688, v1688⟩,
  ⟨13689593862, 13689593864, v1708, v1708⟩,
  ⟨13690317860, 13690317862, v1723, v1723⟩,
  ⟨13690892572, 13690892574, v1734, v1734⟩,
  ⟨13692174711, 13692174713, v1761, v1761⟩,
  ⟨13692757113, 13692757115, v1772, v1772⟩]
def setOfPairs10 : List Pair := [
  ⟨13693690791, 13693690793, v1791, v1791⟩,
  ⟨13694439108, 13694439110, v1807, v1807⟩,
  ⟨13695116727, 13695116729, v1820, v1820⟩,
  ⟨13695679264, 13695679266, v1832, v1832⟩,
  ⟨13697344623, 13697344625, v1866, v1866⟩,
  ⟨13698267372, 13698267374, v1884, v1884⟩,
  ⟨13699379945, 13699379947, v1907, v1907⟩,
  ⟨13699690414, 13699690416, v1913, v1913⟩,
  ⟨13700614477, 13700614479, v1932, v1932⟩,
  ⟨13701107911, 13701107913, v1942, v1942⟩]
def setOfPairs11 : List Pair := [
  ⟨13702286193, 13702286195, v1966, v1966⟩]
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

def raw : List (Nat × Nat) := [(13607373969,13607373971),
  (13608386478,13608386480),
  (13609188645,13609188647),
  (13609716766,13609716768),
  (13610335065,13610335067),
  (13612068774,13612068776),
  (13612591927,13612591929),
  (13613482842,13613482844),
  (13614671630,13614671632),
  (13615232475,13615232477),
  (13616120994,13616120996),
  (13616818163,13616818165),
  (13617374554,13617374556),
  (13618391241,13618391243),
  (13619068320,13619068322),
  (13620601589,13620601591),
  (13621421054,13621421056),
  (13622188782,13622188784),
  (13623165030,13623165032),
  (13623455788,13623455790),
  (13624869794,13624869796),
  (13625598768,13625598770),
  (13626353969,13626353971),
  (13627009779,13627009781),
  (13628166575,13628166577),
  (13628719072,13628719074),
  (13629654350,13629654352),
  (13630317995,13630317997),
  (13632223684,13632223686),
  (13632720432,13632720434),
  (13633297795,13633297797),
  (13634328708,13634328710),
  (13634770585,13634770587),
  (13635713237,13635713239),
  (13636484172,13636484174),
  (13637633391,13637633393),
  (13638206120,13638206122),
  (13639310651,13639310653),
  (13640341925,13640341927),
  (13641125254,13641125256),
  (13642125934,13642125936),
  (13642662405,13642662407),
  (13643651064,13643651066),
  (13644667691,13644667693),
  (13645755187,13645755189),
  (13646127764,13646127766),
  (13646429221,13646429223),
  (13647613905,13647613907),
  (13648647635,13648647637),
  (13650030180,13650030182),
  (13650848139,13650848141),
  (13651396846,13651396848),
  (13652528407,13652528409),
  (13653230013,13653230015),
  (13653857680,13653857682),
  (13654434592,13654434594),
  (13655795379,13655795381),
  (13656600644,13656600646),
  (13657233413,13657233415),
  (13658214061,13658214063),
  (13659234867,13659234869),
  (13659851249,13659851251),
  (13661170178,13661170180),
  (13662020404,13662020406),
  (13662976095,13662976097),
  (13663335944,13663335946),
  (13664067910,13664067912),
  (13665374349,13665374351),
  (13665638398,13665638400),
  (13666646235,13666646237),
  (13667514513,13667514515),
  (13669100740,13669100742),
  (13669967877,13669967879),
  (13670438334,13670438336),
  (13671086475,13671086477),
  (13671951821,13671951823),
  (13673057249,13673057251),
  (13674003600,13674003602),
  (13674535419,13674535421),
  (13675459395,13675459397),
  (13676282883,13676282885),
  (13676890711,13676890713),
  (13678148103,13678148105),
  (13679420240,13679420242),
  (13679792630,13679792632),
  (13681231904,13681231906),
  (13681635886,13681635888),
  (13682395024,13682395026),
  (13683338866,13683338868),
  (13683845024,13683845026),
  (13684479925,13684479927),
  (13686295717,13686295719),
  (13686626999,13686627001),
  (13687599842,13687599844),
  (13688608871,13688608873),
  (13689593862,13689593864),
  (13690317860,13690317862),
  (13690892572,13690892574),
  (13692174711,13692174713),
  (13692757113,13692757115),
  (13693690791,13693690793),
  (13694439108,13694439110),
  (13695116727,13695116729),
  (13695679264,13695679266),
  (13697344623,13697344625),
  (13698267372,13698267374),
  (13699379945,13699379947),
  (13699690414,13699690416),
  (13700614477,13700614479),
  (13701107911,13701107913),
  (13702286193,13702286195)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G12976.ClosedWindow
