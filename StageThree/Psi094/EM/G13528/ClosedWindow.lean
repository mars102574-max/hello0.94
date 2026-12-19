import Psi094.EM.G13528.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G13528.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G13528.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G13528 Generated.Psi094.EM.G13528.Core Generated.Psi094.EM.G13528.Phase3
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


def anc := _root_.Psi094.Tail.anchor 8 11
open Generated.Psi094.EM.G13528.Stencil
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
  ⟨14185876230, 14185876232, v29, v29⟩,
  ⟨14186665501, 14186665503, v45, v45⟩,
  ⟨14187310016, 14187310018, v58, v58⟩,
  ⟨14187972930, 14187972932, v72, v72⟩,
  ⟨14189140867, 14189140869, v95, v95⟩,
  ⟨14190376601, 14190376603, v120, v120⟩,
  ⟨14190778675, 14190778677, v129, v129⟩,
  ⟨14192090303, 14192090305, v155, v155⟩,
  ⟨14192699932, 14192699934, v168, v168⟩,
  ⟨14193705235, 14193705237, v188, v188⟩]
def setOfPairs1 : List Pair := [
  ⟨14194468486, 14194468488, v204, v204⟩,
  ⟨14195400365, 14195400367, v223, v223⟩,
  ⟨14195894147, 14195894149, v233, v233⟩,
  ⟨14197258054, 14197258056, v260, v260⟩,
  ⟨14197929445, 14197929447, v274, v274⟩,
  ⟨14198430665, 14198430667, v284, v284⟩,
  ⟨14198891520, 14198891522, v294, v294⟩,
  ⟨14200304826, 14200304828, v322, v322⟩,
  ⟨14201705237, 14201705239, v351, v351⟩,
  ⟨14202450039, 14202450041, v366, v366⟩]
def setOfPairs2 : List Pair := [
  ⟨14203370742, 14203370744, v385, v385⟩,
  ⟨14203621485, 14203621487, v390, v390⟩,
  ⟨14204845332, 14204845334, v415, v415⟩,
  ⟨14205437318, 14205437320, v427, v427⟩,
  ⟨14206175724, 14206175726, v442, v442⟩,
  ⟨14207266243, 14207266245, v464, v464⟩,
  ⟨14208033480, 14208033482, v480, v480⟩,
  ⟨14208877643, 14208877645, v497, v497⟩,
  ⟨14209792131, 14209792133, v515, v515⟩,
  ⟨14211005089, 14211005091, v540, v540⟩]
def setOfPairs3 : List Pair := [
  ⟨14211769027, 14211769029, v556, v556⟩,
  ⟨14211998467, 14211998469, v560, v560⟩,
  ⟨14213967197, 14213967199, v600, v600⟩,
  ⟨14214158009, 14214158011, v604, v604⟩,
  ⟨14215138117, 14215138119, v624, v624⟩,
  ⟨14215785294, 14215785296, v637, v637⟩,
  ⟨14216261786, 14216261788, v647, v647⟩,
  ⟨14217455924, 14217455926, v671, v671⟩,
  ⟨14218209448, 14218209450, v687, v687⟩,
  ⟨14219148278, 14219148280, v706, v706⟩]
def setOfPairs4 : List Pair := [
  ⟨14220481915, 14220481917, v733, v733⟩,
  ⟨14221359470, 14221359472, v751, v751⟩,
  ⟨14222027282, 14222027284, v764, v764⟩,
  ⟨14222988292, 14222988294, v784, v784⟩,
  ⟨14223261889, 14223261891, v790, v790⟩,
  ⟨14224236464, 14224236466, v809, v809⟩,
  ⟨14225537276, 14225537278, v836, v836⟩,
  ⟨14226026178, 14226026180, v846, v846⟩,
  ⟨14226983974, 14226983976, v865, v865⟩,
  ⟨14227878539, 14227878541, v883, v883⟩]
def setOfPairs5 : List Pair := [
  ⟨14228322626, 14228322628, v892, v892⟩,
  ⟨14229477744, 14229477746, v916, v916⟩,
  ⟨14230947650, 14230947652, v946, v946⟩,
  ⟨14231436560, 14231436562, v956, v956⟩,
  ⟨14232438327, 14232438329, v976, v976⟩,
  ⟨14232920131, 14232920133, v986, v986⟩,
  ⟨14234097078, 14234097080, v1010, v1010⟩,
  ⟨14234736977, 14234736979, v1023, v1023⟩,
  ⟨14235233069, 14235233071, v1033, v1033⟩,
  ⟨14236229491, 14236229493, v1053, v1053⟩]
def setOfPairs6 : List Pair := [
  ⟨14236856141, 14236856143, v1066, v1066⟩,
  ⟨14238680200, 14238680202, v1103, v1103⟩,
  ⟨14239191388, 14239191390, v1114, v1114⟩,
  ⟨14239850690, 14239850692, v1127, v1127⟩,
  ⟨14240845293, 14240845295, v1147, v1147⟩,
  ⟨14241747514, 14241747516, v1166, v1166⟩,
  ⟨14242341460, 14242341462, v1178, v1178⟩,
  ⟨14243474619, 14243474621, v1201, v1201⟩,
  ⟨14244261740, 14244261742, v1217, v1217⟩,
  ⟨14245075255, 14245075257, v1233, v1233⟩]
def setOfPairs7 : List Pair := [
  ⟨14245496103, 14245496105, v1242, v1242⟩,
  ⟨14246920752, 14246920754, v1271, v1271⟩,
  ⟨14247034954, 14247034956, v1273, v1273⟩,
  ⟨14248511703, 14248511705, v1303, v1303⟩,
  ⟨14249592280, 14249592282, v1325, v1325⟩,
  ⟨14250518259, 14250518261, v1344, v1344⟩,
  ⟨14251383874, 14251383876, v1362, v1362⟩,
  ⟨14252104174, 14252104176, v1376, v1376⟩,
  ⟨14252490172, 14252490174, v1384, v1384⟩,
  ⟨14253261707, 14253261709, v1400, v1400⟩]
def setOfPairs8 : List Pair := [
  ⟨14254340866, 14254340868, v1422, v1422⟩,
  ⟨14255479306, 14255479308, v1445, v1445⟩,
  ⟨14256114581, 14256114583, v1458, v1458⟩,
  ⟨14256678163, 14256678165, v1469, v1469⟩,
  ⟨14258222158, 14258222160, v1501, v1501⟩,
  ⟨14258919056, 14258919058, v1515, v1515⟩,
  ⟨14259721630, 14259721632, v1531, v1531⟩,
  ⟨14260332121, 14260332123, v1544, v1544⟩,
  ⟨14261600051, 14261600053, v1569, v1569⟩,
  ⟨14262295774, 14262295776, v1584, v1584⟩]
def setOfPairs9 : List Pair := [
  ⟨14263361849, 14263361851, v1605, v1605⟩,
  ⟨14263568072, 14263568074, v1610, v1610⟩,
  ⟨14264779024, 14264779026, v1634, v1634⟩,
  ⟨14265037823, 14265037825, v1639, v1639⟩,
  ⟨14266182435, 14266182437, v1663, v1663⟩,
  ⟨14267700057, 14267700059, v1694, v1694⟩,
  ⟨14268537868, 14268537870, v1711, v1711⟩,
  ⟨14269379147, 14269379149, v1728, v1728⟩,
  ⟨14269882689, 14269882691, v1738, v1738⟩,
  ⟨14270625854, 14270625856, v1753, v1753⟩]
def setOfPairs10 : List Pair := [
  ⟨14272005067, 14272005069, v1781, v1781⟩,
  ⟨14272247532, 14272247534, v1786, v1786⟩,
  ⟨14272962841, 14272962843, v1801, v1801⟩,
  ⟨14274317414, 14274317416, v1828, v1828⟩,
  ⟨14275090610, 14275090612, v1844, v1844⟩,
  ⟨14275717265, 14275717267, v1857, v1857⟩,
  ⟨14276829037, 14276829039, v1879, v1879⟩,
  ⟨14277416329, 14277416331, v1891, v1891⟩,
  ⟨14278774076, 14278774078, v1919, v1919⟩,
  ⟨14279734662, 14279734664, v1938, v1938⟩]
def setOfPairs11 : List Pair := [
  ⟨14280446254, 14280446256, v1953, v1953⟩,
  ⟨14280980601, 14280980603, v1964, v1964⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111]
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

def raw : List (Nat × Nat) := [(14185876230,14185876232),
  (14186665501,14186665503),
  (14187310016,14187310018),
  (14187972930,14187972932),
  (14189140867,14189140869),
  (14190376601,14190376603),
  (14190778675,14190778677),
  (14192090303,14192090305),
  (14192699932,14192699934),
  (14193705235,14193705237),
  (14194468486,14194468488),
  (14195400365,14195400367),
  (14195894147,14195894149),
  (14197258054,14197258056),
  (14197929445,14197929447),
  (14198430665,14198430667),
  (14198891520,14198891522),
  (14200304826,14200304828),
  (14201705237,14201705239),
  (14202450039,14202450041),
  (14203370742,14203370744),
  (14203621485,14203621487),
  (14204845332,14204845334),
  (14205437318,14205437320),
  (14206175724,14206175726),
  (14207266243,14207266245),
  (14208033480,14208033482),
  (14208877643,14208877645),
  (14209792131,14209792133),
  (14211005089,14211005091),
  (14211769027,14211769029),
  (14211998467,14211998469),
  (14213967197,14213967199),
  (14214158009,14214158011),
  (14215138117,14215138119),
  (14215785294,14215785296),
  (14216261786,14216261788),
  (14217455924,14217455926),
  (14218209448,14218209450),
  (14219148278,14219148280),
  (14220481915,14220481917),
  (14221359470,14221359472),
  (14222027282,14222027284),
  (14222988292,14222988294),
  (14223261889,14223261891),
  (14224236464,14224236466),
  (14225537276,14225537278),
  (14226026178,14226026180),
  (14226983974,14226983976),
  (14227878539,14227878541),
  (14228322626,14228322628),
  (14229477744,14229477746),
  (14230947650,14230947652),
  (14231436560,14231436562),
  (14232438327,14232438329),
  (14232920131,14232920133),
  (14234097078,14234097080),
  (14234736977,14234736979),
  (14235233069,14235233071),
  (14236229491,14236229493),
  (14236856141,14236856143),
  (14238680200,14238680202),
  (14239191388,14239191390),
  (14239850690,14239850692),
  (14240845293,14240845295),
  (14241747514,14241747516),
  (14242341460,14242341462),
  (14243474619,14243474621),
  (14244261740,14244261742),
  (14245075255,14245075257),
  (14245496103,14245496105),
  (14246920752,14246920754),
  (14247034954,14247034956),
  (14248511703,14248511705),
  (14249592280,14249592282),
  (14250518259,14250518261),
  (14251383874,14251383876),
  (14252104174,14252104176),
  (14252490172,14252490174),
  (14253261707,14253261709),
  (14254340866,14254340868),
  (14255479306,14255479308),
  (14256114581,14256114583),
  (14256678163,14256678165),
  (14258222158,14258222160),
  (14258919056,14258919058),
  (14259721630,14259721632),
  (14260332121,14260332123),
  (14261600051,14261600053),
  (14262295774,14262295776),
  (14263361849,14263361851),
  (14263568072,14263568074),
  (14264779024,14264779026),
  (14265037823,14265037825),
  (14266182435,14266182437),
  (14267700057,14267700059),
  (14268537868,14268537870),
  (14269379147,14269379149),
  (14269882689,14269882691),
  (14270625854,14270625856),
  (14272005067,14272005069),
  (14272247532,14272247534),
  (14272962841,14272962843),
  (14274317414,14274317416),
  (14275090610,14275090612),
  (14275717265,14275717267),
  (14276829037,14276829039),
  (14277416329,14277416331),
  (14278774076,14278774078),
  (14279734662,14279734664),
  (14280446254,14280446256),
  (14280980601,14280980603)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G13528.ClosedWindow
