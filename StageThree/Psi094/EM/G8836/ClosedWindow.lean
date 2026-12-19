import Psi094.EM.G8836.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G8836.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G8836.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G8836 Generated.Psi094.EM.G8836.Core Generated.Psi094.EM.G8836.Phase3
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
open Generated.Psi094.EM.G8836.Stencil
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
  ⟨9265400974, 9265400976, v18, v18⟩,
  ⟨9265871265, 9265871267, v27, v27⟩,
  ⟨9267080276, 9267080278, v52, v52⟩,
  ⟨9268472188, 9268472190, v80, v80⟩,
  ⟨9269187918, 9269187920, v95, v95⟩,
  ⟨9269604618, 9269604620, v103, v103⟩,
  ⟨9270881869, 9270881871, v129, v129⟩,
  ⟨9271704476, 9271704478, v146, v146⟩,
  ⟨9272647008, 9272647010, v165, v165⟩,
  ⟨9273826235, 9273826237, v189, v189⟩]
def setOfPairs1 : List Pair := [
  ⟨9274047887, 9274047889, v193, v193⟩,
  ⟨9275073149, 9275073151, v214, v214⟩,
  ⟨9275628917, 9275628919, v226, v226⟩,
  ⟨9277307586, 9277307588, v260, v260⟩,
  ⟨9278497497, 9278497499, v284, v284⟩,
  ⟨9279156269, 9279156271, v297, v297⟩,
  ⟨9279835586, 9279835588, v311, v311⟩,
  ⟨9280913319, 9280913321, v333, v333⟩,
  ⟨9281896545, 9281896547, v353, v353⟩,
  ⟨9282151294, 9282151296, v358, v358⟩]
def setOfPairs2 : List Pair := [
  ⟨9283067518, 9283067520, v377, v377⟩,
  ⟨9284677272, 9284677274, v410, v410⟩,
  ⟨9285093871, 9285093873, v418, v418⟩,
  ⟨9286272884, 9286272886, v442, v442⟩,
  ⟨9286959259, 9286959261, v456, v456⟩,
  ⟨9288247478, 9288247480, v482, v482⟩,
  ⟨9289000287, 9289000289, v498, v498⟩,
  ⟨9290061965, 9290061967, v519, v519⟩,
  ⟨9291091668, 9291091670, v540, v540⟩,
  ⟨9291480899, 9291480901, v548, v548⟩]
def setOfPairs3 : List Pair := [
  ⟨9292454150, 9292454152, v568, v568⟩,
  ⟨9293328443, 9293328445, v586, v586⟩,
  ⟨9294051652, 9294051654, v600, v600⟩,
  ⟨9294974029, 9294974031, v619, v619⟩,
  ⟨9296416676, 9296416678, v649, v649⟩,
  ⟨9297504450, 9297504452, v671, v671⟩,
  ⟨9298513794, 9298513796, v691, v691⟩,
  ⟨9298868719, 9298868721, v698, v698⟩,
  ⟨9299559413, 9299559415, v713, v713⟩,
  ⟨9300546058, 9300546060, v733, v733⟩]
def setOfPairs4 : List Pair := [
  ⟨9301999674, 9301999676, v762, v762⟩,
  ⟨9302641129, 9302641131, v775, v775⟩,
  ⟨9302971968, 9302971970, v782, v782⟩,
  ⟨9304327303, 9304327305, v810, v810⟩,
  ⟨9305115914, 9305115916, v826, v826⟩,
  ⟨9306293208, 9306293210, v850, v850⟩,
  ⟨9307289381, 9307289383, v870, v870⟩,
  ⟨9308093871, 9308093873, v886, v886⟩,
  ⟨9309561368, 9309561370, v916, v916⟩,
  ⟨9309761964, 9309761966, v920, v920⟩]
def setOfPairs5 : List Pair := [
  ⟨9310490443, 9310490445, v935, v935⟩,
  ⟨9311715361, 9311715363, v960, v960⟩,
  ⟨9312006746, 9312006748, v966, v966⟩,
  ⟨9313164803, 9313164805, v989, v989⟩,
  ⟨9314530744, 9314530746, v1017, v1017⟩,
  ⟨9315722984, 9315722986, v1041, v1041⟩,
  ⟨9316017566, 9316017568, v1047, v1047⟩,
  ⟨9317229322, 9317229324, v1072, v1072⟩,
  ⟨9318258894, 9318258896, v1093, v1093⟩,
  ⟨9318756427, 9318756429, v1103, v1103⟩]
def setOfPairs6 : List Pair := [
  ⟨9319897582, 9319897584, v1126, v1126⟩,
  ⟨9320615060, 9320615062, v1141, v1141⟩,
  ⟨9321791352, 9321791354, v1165, v1165⟩,
  ⟨9322404719, 9322404721, v1177, v1177⟩,
  ⟨9323210852, 9323210854, v1194, v1194⟩,
  ⟨9323806068, 9323806070, v1206, v1206⟩,
  ⟨9325704474, 9325704476, v1244, v1244⟩,
  ⟨9326668779, 9326668781, v1264, v1264⟩,
  ⟨9327123577, 9327123579, v1273, v1273⟩,
  ⟨9328240452, 9328240454, v1296, v1296⟩]
def setOfPairs7 : List Pair := [
  ⟨9328689228, 9328689230, v1305, v1305⟩,
  ⟨9329886881, 9329886883, v1330, v1330⟩,
  ⟨9330283256, 9330283258, v1338, v1338⟩,
  ⟨9331595253, 9331595255, v1364, v1364⟩,
  ⟨9332459512, 9332459514, v1382, v1382⟩,
  ⟨9333222801, 9333222803, v1397, v1397⟩,
  ⟨9334679157, 9334679159, v1427, v1427⟩,
  ⟨9335529261, 9335529263, v1444, v1444⟩,
  ⟨9335947575, 9335947577, v1453, v1453⟩,
  ⟨9337042516, 9337042518, v1475, v1475⟩]
def setOfPairs8 : List Pair := [
  ⟨9338387229, 9338387231, v1502, v1502⟩,
  ⟨9338968837, 9338968839, v1514, v1514⟩,
  ⟨9339977270, 9339977272, v1535, v1535⟩,
  ⟨9340317060, 9340317062, v1542, v1542⟩,
  ⟨9341098645, 9341098647, v1558, v1558⟩,
  ⟨9342512969, 9342512971, v1586, v1586⟩,
  ⟨9343261987, 9343261989, v1602, v1602⟩,
  ⟨9344654001, 9344654003, v1630, v1630⟩,
  ⟨9345661500, 9345661502, v1650, v1650⟩,
  ⟨9346298646, 9346298648, v1663, v1663⟩]
def setOfPairs9 : List Pair := [
  ⟨9347122977, 9347122979, v1680, v1680⟩,
  ⟨9347783656, 9347783658, v1694, v1694⟩,
  ⟨9348709145, 9348709147, v1712, v1712⟩,
  ⟨9349642770, 9349642772, v1731, v1731⟩,
  ⟨9350863207, 9350863209, v1756, v1756⟩,
  ⟨9351517614, 9351517616, v1770, v1770⟩,
  ⟨9352162629, 9352162631, v1783, v1783⟩,
  ⟨9353587627, 9353587629, v1812, v1812⟩,
  ⟨9354144565, 9354144567, v1823, v1823⟩,
  ⟨9355760321, 9355760323, v1856, v1856⟩]
def setOfPairs10 : List Pair := [
  ⟨9356404835, 9356404837, v1869, v1869⟩,
  ⟨9356894922, 9356894924, v1879, v1879⟩,
  ⟨9357966310, 9357966312, v1901, v1901⟩,
  ⟨9359033142, 9359033144, v1923, v1923⟩,
  ⟨9359499053, 9359499055, v1932, v1932⟩,
  ⟨9360208739, 9360208741, v1946, v1946⟩,
  ⟨9361208282, 9361208284, v1967, v1967⟩]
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

def raw : List (Nat × Nat) := [(9265400974,9265400976),
  (9265871265,9265871267),
  (9267080276,9267080278),
  (9268472188,9268472190),
  (9269187918,9269187920),
  (9269604618,9269604620),
  (9270881869,9270881871),
  (9271704476,9271704478),
  (9272647008,9272647010),
  (9273826235,9273826237),
  (9274047887,9274047889),
  (9275073149,9275073151),
  (9275628917,9275628919),
  (9277307586,9277307588),
  (9278497497,9278497499),
  (9279156269,9279156271),
  (9279835586,9279835588),
  (9280913319,9280913321),
  (9281896545,9281896547),
  (9282151294,9282151296),
  (9283067518,9283067520),
  (9284677272,9284677274),
  (9285093871,9285093873),
  (9286272884,9286272886),
  (9286959259,9286959261),
  (9288247478,9288247480),
  (9289000287,9289000289),
  (9290061965,9290061967),
  (9291091668,9291091670),
  (9291480899,9291480901),
  (9292454150,9292454152),
  (9293328443,9293328445),
  (9294051652,9294051654),
  (9294974029,9294974031),
  (9296416676,9296416678),
  (9297504450,9297504452),
  (9298513794,9298513796),
  (9298868719,9298868721),
  (9299559413,9299559415),
  (9300546058,9300546060),
  (9301999674,9301999676),
  (9302641129,9302641131),
  (9302971968,9302971970),
  (9304327303,9304327305),
  (9305115914,9305115916),
  (9306293208,9306293210),
  (9307289381,9307289383),
  (9308093871,9308093873),
  (9309561368,9309561370),
  (9309761964,9309761966),
  (9310490443,9310490445),
  (9311715361,9311715363),
  (9312006746,9312006748),
  (9313164803,9313164805),
  (9314530744,9314530746),
  (9315722984,9315722986),
  (9316017566,9316017568),
  (9317229322,9317229324),
  (9318258894,9318258896),
  (9318756427,9318756429),
  (9319897582,9319897584),
  (9320615060,9320615062),
  (9321791352,9321791354),
  (9322404719,9322404721),
  (9323210852,9323210854),
  (9323806068,9323806070),
  (9325704474,9325704476),
  (9326668779,9326668781),
  (9327123577,9327123579),
  (9328240452,9328240454),
  (9328689228,9328689230),
  (9329886881,9329886883),
  (9330283256,9330283258),
  (9331595253,9331595255),
  (9332459512,9332459514),
  (9333222801,9333222803),
  (9334679157,9334679159),
  (9335529261,9335529263),
  (9335947575,9335947577),
  (9337042516,9337042518),
  (9338387229,9338387231),
  (9338968837,9338968839),
  (9339977270,9339977272),
  (9340317060,9340317062),
  (9341098645,9341098647),
  (9342512969,9342512971),
  (9343261987,9343261989),
  (9344654001,9344654003),
  (9345661500,9345661502),
  (9346298646,9346298648),
  (9347122977,9347122979),
  (9347783656,9347783658),
  (9348709145,9348709147),
  (9349642770,9349642772),
  (9350863207,9350863209),
  (9351517614,9351517616),
  (9352162629,9352162631),
  (9353587627,9353587629),
  (9354144565,9354144567),
  (9355760321,9355760323),
  (9356404835,9356404837),
  (9356894922,9356894924),
  (9357966310,9357966312),
  (9359033142,9359033144),
  (9359499053,9359499055),
  (9360208739,9360208741),
  (9361208282,9361208284)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G8836.ClosedWindow
