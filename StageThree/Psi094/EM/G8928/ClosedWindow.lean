import Psi094.EM.G8928.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G8928.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G8928.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G8928 Generated.Psi094.EM.G8928.Core Generated.Psi094.EM.G8928.Phase3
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
open Generated.Psi094.EM.G8928.Stencil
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
  ⟨9363048967, 9363048969, v42, v42⟩,
  ⟨9363583064, 9363583066, v52, v52⟩,
  ⟨9364436087, 9364436089, v70, v70⟩,
  ⟨9365210638, 9365210640, v86, v86⟩,
  ⟨9366039724, 9366039726, v102, v102⟩,
  ⟨9367098812, 9367098814, v124, v124⟩,
  ⟨9368002719, 9368002721, v142, v142⟩,
  ⟨9368764337, 9368764339, v158, v158⟩,
  ⟨9369744418, 9369744420, v178, v178⟩,
  ⟨9370341227, 9370341229, v190, v190⟩]
def setOfPairs1 : List Pair := [
  ⟨9371331493, 9371331495, v210, v210⟩,
  ⟨9372535132, 9372535134, v235, v235⟩,
  ⟨9373544015, 9373544017, v255, v255⟩,
  ⟨9374573788, 9374573790, v276, v276⟩,
  ⟨9375508407, 9375508409, v295, v295⟩,
  ⟨9376416621, 9376416623, v314, v314⟩,
  ⟨9376863691, 9376863693, v323, v323⟩,
  ⟨9377312194, 9377312196, v332, v332⟩,
  ⟨9378794570, 9378794572, v362, v362⟩,
  ⟨9379571443, 9379571445, v378, v378⟩]
def setOfPairs2 : List Pair := [
  ⟨9380725471, 9380725473, v401, v401⟩,
  ⟨9381388794, 9381388796, v415, v415⟩,
  ⟨9382757521, 9382757523, v443, v443⟩,
  ⟨9383571570, 9383571572, v459, v459⟩,
  ⟨9384397818, 9384397820, v476, v476⟩,
  ⟨9384844788, 9384844790, v485, v485⟩,
  ⟨9386516372, 9386516374, v519, v519⟩,
  ⟨9386990917, 9386990919, v529, v529⟩,
  ⟨9387807153, 9387807155, v545, v545⟩,
  ⟨9388596280, 9388596282, v561, v561⟩]
def setOfPairs3 : List Pair := [
  ⟨9389547470, 9389547472, v581, v581⟩,
  ⟨9390020210, 9390020212, v590, v590⟩,
  ⟨9391994658, 9391994660, v630, v630⟩,
  ⟨9392849959, 9392849961, v648, v648⟩,
  ⟨9393489431, 9393489433, v661, v661⟩,
  ⟨9394280375, 9394280377, v677, v677⟩,
  ⟨9395107297, 9395107299, v694, v694⟩,
  ⟨9396035220, 9396035222, v713, v713⟩,
  ⟨9396828794, 9396828796, v729, v729⟩,
  ⟨9397732479, 9397732481, v747, v747⟩]
def setOfPairs4 : List Pair := [
  ⟨9398515237, 9398515239, v763, v763⟩,
  ⟨9399961406, 9399961408, v793, v793⟩,
  ⟨9400528218, 9400528220, v804, v804⟩,
  ⟨9401437134, 9401437136, v823, v823⟩,
  ⟨9402404676, 9402404678, v842, v842⟩,
  ⟨9403716748, 9403716750, v869, v869⟩,
  ⟨9404395899, 9404395901, v883, v883⟩,
  ⟨9405282976, 9405282978, v901, v901⟩,
  ⟨9405890780, 9405890782, v913, v913⟩,
  ⟨9406783835, 9406783837, v931, v931⟩]
def setOfPairs5 : List Pair := [
  ⟨9407719372, 9407719374, v950, v950⟩,
  ⟨9408241703, 9408241705, v961, v961⟩,
  ⟨9409740552, 9409740554, v991, v991⟩,
  ⟨9410738435, 9410738437, v1012, v1012⟩,
  ⟨9412067262, 9412067264, v1039, v1039⟩,
  ⟨9412374427, 9412374429, v1045, v1045⟩,
  ⟨9413347512, 9413347514, v1065, v1065⟩,
  ⟨9414261245, 9414261247, v1083, v1083⟩,
  ⟨9414623735, 9414623737, v1091, v1091⟩,
  ⟨9416322616, 9416322618, v1125, v1125⟩]
def setOfPairs6 : List Pair := [
  ⟨9417040828, 9417040830, v1140, v1140⟩,
  ⟨9417643364, 9417643366, v1152, v1152⟩,
  ⟨9418198282, 9418198284, v1164, v1164⟩,
  ⟨9419670700, 9419670702, v1194, v1194⟩,
  ⟨9420887524, 9420887526, v1218, v1218⟩,
  ⟨9421431166, 9421431168, v1229, v1229⟩,
  ⟨9422795590, 9422795592, v1257, v1257⟩,
  ⟨9423306765, 9423306767, v1268, v1268⟩,
  ⟨9424295703, 9424295705, v1288, v1288⟩,
  ⟨9425139262, 9425139264, v1305, v1305⟩]
def setOfPairs7 : List Pair := [
  ⟨9425582742, 9425582744, v1314, v1314⟩,
  ⟨9426422722, 9426422724, v1331, v1331⟩,
  ⟨9427897440, 9427897442, v1361, v1361⟩,
  ⟨9428635192, 9428635194, v1376, v1376⟩,
  ⟨9430060522, 9430060524, v1405, v1405⟩,
  ⟨9430728831, 9430728833, v1419, v1419⟩,
  ⟨9431191698, 9431191700, v1428, v1428⟩,
  ⟨9432400488, 9432400490, v1453, v1453⟩,
  ⟨9433535018, 9433535020, v1476, v1476⟩,
  ⟨9434065259, 9434065261, v1486, v1486⟩]
def setOfPairs8 : List Pair := [
  ⟨9435052843, 9435052845, v1506, v1506⟩,
  ⟨9435767267, 9435767269, v1521, v1521⟩,
  ⟨9436889064, 9436889066, v1544, v1544⟩,
  ⟨9437439230, 9437439232, v1555, v1555⟩,
  ⟨9438368266, 9438368268, v1574, v1574⟩,
  ⟨9439935229, 9439935231, v1606, v1606⟩,
  ⟨9441245844, 9441245846, v1632, v1632⟩,
  ⟨9441433016, 9441433018, v1636, v1636⟩,
  ⟨9442222523, 9442222525, v1652, v1652⟩,
  ⟨9443063152, 9443063154, v1669, v1669⟩]
def setOfPairs9 : List Pair := [
  ⟨9444068562, 9444068564, v1690, v1690⟩,
  ⟨9444797454, 9444797456, v1705, v1705⟩,
  ⟨9445892111, 9445892113, v1727, v1727⟩,
  ⟨9446694662, 9446694664, v1743, v1743⟩,
  ⟨9447763043, 9447763045, v1765, v1765⟩,
  ⟨9448753467, 9448753469, v1785, v1785⟩,
  ⟨9449811249, 9449811251, v1807, v1807⟩,
  ⟨9450442669, 9450442671, v1820, v1820⟩,
  ⟨9451393274, 9451393276, v1839, v1839⟩,
  ⟨9452456749, 9452456751, v1861, v1861⟩]
def setOfPairs10 : List Pair := [
  ⟨9453538311, 9453538313, v1883, v1883⟩,
  ⟨9453938076, 9453938078, v1891, v1891⟩,
  ⟨9454814777, 9454814779, v1909, v1909⟩,
  ⟨9455371718, 9455371720, v1920, v1920⟩,
  ⟨9456503462, 9456503464, v1943, v1943⟩]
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

def raw : List (Nat × Nat) := [(9363048967,9363048969),
  (9363583064,9363583066),
  (9364436087,9364436089),
  (9365210638,9365210640),
  (9366039724,9366039726),
  (9367098812,9367098814),
  (9368002719,9368002721),
  (9368764337,9368764339),
  (9369744418,9369744420),
  (9370341227,9370341229),
  (9371331493,9371331495),
  (9372535132,9372535134),
  (9373544015,9373544017),
  (9374573788,9374573790),
  (9375508407,9375508409),
  (9376416621,9376416623),
  (9376863691,9376863693),
  (9377312194,9377312196),
  (9378794570,9378794572),
  (9379571443,9379571445),
  (9380725471,9380725473),
  (9381388794,9381388796),
  (9382757521,9382757523),
  (9383571570,9383571572),
  (9384397818,9384397820),
  (9384844788,9384844790),
  (9386516372,9386516374),
  (9386990917,9386990919),
  (9387807153,9387807155),
  (9388596280,9388596282),
  (9389547470,9389547472),
  (9390020210,9390020212),
  (9391994658,9391994660),
  (9392849959,9392849961),
  (9393489431,9393489433),
  (9394280375,9394280377),
  (9395107297,9395107299),
  (9396035220,9396035222),
  (9396828794,9396828796),
  (9397732479,9397732481),
  (9398515237,9398515239),
  (9399961406,9399961408),
  (9400528218,9400528220),
  (9401437134,9401437136),
  (9402404676,9402404678),
  (9403716748,9403716750),
  (9404395899,9404395901),
  (9405282976,9405282978),
  (9405890780,9405890782),
  (9406783835,9406783837),
  (9407719372,9407719374),
  (9408241703,9408241705),
  (9409740552,9409740554),
  (9410738435,9410738437),
  (9412067262,9412067264),
  (9412374427,9412374429),
  (9413347512,9413347514),
  (9414261245,9414261247),
  (9414623735,9414623737),
  (9416322616,9416322618),
  (9417040828,9417040830),
  (9417643364,9417643366),
  (9418198282,9418198284),
  (9419670700,9419670702),
  (9420887524,9420887526),
  (9421431166,9421431168),
  (9422795590,9422795592),
  (9423306765,9423306767),
  (9424295703,9424295705),
  (9425139262,9425139264),
  (9425582742,9425582744),
  (9426422722,9426422724),
  (9427897440,9427897442),
  (9428635192,9428635194),
  (9430060522,9430060524),
  (9430728831,9430728833),
  (9431191698,9431191700),
  (9432400488,9432400490),
  (9433535018,9433535020),
  (9434065259,9434065261),
  (9435052843,9435052845),
  (9435767267,9435767269),
  (9436889064,9436889066),
  (9437439230,9437439232),
  (9438368266,9438368268),
  (9439935229,9439935231),
  (9441245844,9441245846),
  (9441433016,9441433018),
  (9442222523,9442222525),
  (9443063152,9443063154),
  (9444068562,9444068564),
  (9444797454,9444797456),
  (9445892111,9445892113),
  (9446694662,9446694664),
  (9447763043,9447763045),
  (9448753467,9448753469),
  (9449811249,9449811251),
  (9450442669,9450442671),
  (9451393274,9451393276),
  (9452456749,9452456751),
  (9453538311,9453538313),
  (9453938076,9453938078),
  (9454814777,9454814779),
  (9455371718,9455371720),
  (9456503462,9456503464)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G8928.ClosedWindow
