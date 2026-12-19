import Psi094.EM.G11688.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G11688.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G11688.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G11688 Generated.Psi094.EM.G11688.Core Generated.Psi094.EM.G11688.Phase3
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


def anc := _root_.Psi094.Tail.anchor 6 12
open Generated.Psi094.EM.G11688.Stencil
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
  ⟨12255954559, 12255954561, v18, v18⟩,
  ⟨12256846317, 12256846319, v36, v36⟩,
  ⟨12258097193, 12258097195, v61, v61⟩,
  ⟨12258564431, 12258564433, v71, v71⟩,
  ⟨12259210350, 12259210352, v84, v84⟩,
  ⟨12260658749, 12260658751, v114, v114⟩,
  ⟨12261215726, 12261215728, v125, v125⟩,
  ⟨12262224372, 12262224374, v145, v145⟩,
  ⟨12263138186, 12263138188, v164, v164⟩,
  ⟨12264131985, 12264131987, v184, v184⟩]
def setOfPairs1 : List Pair := [
  ⟨12265287800, 12265287802, v208, v208⟩,
  ⟨12265832523, 12265832525, v219, v219⟩,
  ⟨12266613729, 12266613731, v235, v235⟩,
  ⟨12267280017, 12267280019, v248, v248⟩,
  ⟨12268059047, 12268059049, v264, v264⟩,
  ⟨12268947009, 12268947011, v282, v282⟩,
  ⟨12269879858, 12269879860, v301, v301⟩,
  ⟨12271292210, 12271292212, v330, v330⟩,
  ⟨12272081353, 12272081355, v346, v346⟩,
  ⟨12272674672, 12272674674, v358, v358⟩]
def setOfPairs2 : List Pair := [
  ⟨12274248095, 12274248097, v390, v390⟩,
  ⟨12274325754, 12274325756, v392, v392⟩,
  ⟨12274964791, 12274964793, v405, v405⟩,
  ⟨12276238034, 12276238036, v431, v431⟩,
  ⟨12277255572, 12277255574, v451, v451⟩,
  ⟨12278039515, 12278039517, v467, v467⟩,
  ⟨12278808372, 12278808374, v483, v483⟩,
  ⟨12279151781, 12279151783, v490, v490⟩,
  ⟨12280398833, 12280398835, v515, v515⟩,
  ⟨12281919003, 12281919005, v546, v546⟩]
def setOfPairs3 : List Pair := [
  ⟨12282517579, 12282517581, v558, v558⟩,
  ⟨12283540094, 12283540096, v579, v579⟩,
  ⟨12284085556, 12284085558, v590, v590⟩,
  ⟨12285219680, 12285219682, v613, v613⟩,
  ⟨12285634974, 12285634976, v622, v622⟩,
  ⟨12286540004, 12286540006, v640, v640⟩,
  ⟨12287259225, 12287259227, v655, v655⟩,
  ⟨12288413817, 12288413819, v678, v678⟩,
  ⟨12289221707, 12289221709, v695, v695⟩,
  ⟨12290524355, 12290524357, v721, v721⟩]
def setOfPairs4 : List Pair := [
  ⟨12291446752, 12291446754, v740, v740⟩,
  ⟨12291839411, 12291839413, v748, v748⟩,
  ⟨12292670595, 12292670597, v765, v765⟩,
  ⟨12293986755, 12293986757, v792, v792⟩,
  ⟨12294867770, 12294867772, v810, v810⟩,
  ⟨12295475131, 12295475133, v822, v822⟩,
  ⟨12296141200, 12296141202, v835, v835⟩,
  ⟨12297044668, 12297044670, v854, v854⟩,
  ⟨12297884419, 12297884421, v871, v871⟩,
  ⟨12298776719, 12298776721, v889, v889⟩]
def setOfPairs5 : List Pair := [
  ⟨12299698387, 12299698389, v908, v908⟩,
  ⟨12301123443, 12301123445, v937, v937⟩,
  ⟨12302228990, 12302228992, v959, v959⟩,
  ⟨12302515605, 12302515607, v965, v965⟩,
  ⟨12303163923, 12303163925, v978, v978⟩,
  ⟨12304196611, 12304196613, v999, v999⟩,
  ⟨12304900429, 12304900431, v1014, v1014⟩,
  ⟨12305756975, 12305756977, v1031, v1031⟩,
  ⟨12306961716, 12306961718, v1056, v1056⟩,
  ⟨12307854692, 12307854694, v1074, v1074⟩]
def setOfPairs6 : List Pair := [
  ⟨12308085972, 12308085974, v1078, v1078⟩,
  ⟨12309767884, 12309767886, v1113, v1113⟩,
  ⟨12310257388, 12310257390, v1123, v1123⟩,
  ⟨12311446688, 12311446690, v1147, v1147⟩,
  ⟨12312283397, 12312283399, v1164, v1164⟩,
  ⟨12312952821, 12312952823, v1177, v1177⟩,
  ⟨12313984584, 12313984586, v1198, v1198⟩,
  ⟨12314926145, 12314926147, v1218, v1218⟩,
  ⟨12315353398, 12315353400, v1226, v1226⟩,
  ⟨12316315048, 12316315050, v1246, v1246⟩]
def setOfPairs7 : List Pair := [
  ⟨12316521078, 12316521080, v1250, v1250⟩,
  ⟨12318575082, 12318575084, v1292, v1292⟩,
  ⟨12319295015, 12319295017, v1307, v1307⟩,
  ⟨12320252309, 12320252311, v1326, v1326⟩,
  ⟨12320868191, 12320868193, v1339, v1339⟩,
  ⟨12321807792, 12321807794, v1358, v1358⟩,
  ⟨12322580624, 12322580626, v1373, v1373⟩,
  ⟨12323390010, 12323390012, v1390, v1390⟩,
  ⟨12324183219, 12324183221, v1406, v1406⟩,
  ⟨12325442244, 12325442246, v1432, v1432⟩]
def setOfPairs8 : List Pair := [
  ⟨12325795434, 12325795436, v1439, v1439⟩,
  ⟨12326857306, 12326857308, v1460, v1460⟩,
  ⟨12327687017, 12327687019, v1477, v1477⟩,
  ⟨12328644094, 12328644096, v1497, v1497⟩,
  ⟨12329714085, 12329714087, v1519, v1519⟩,
  ⟨12330805231, 12330805233, v1541, v1541⟩,
  ⟨12331672866, 12331672868, v1558, v1558⟩,
  ⟨12332401230, 12332401232, v1573, v1573⟩,
  ⟨12332985760, 12332985762, v1585, v1585⟩,
  ⟨12333419879, 12333419881, v1594, v1594⟩]
def setOfPairs9 : List Pair := [
  ⟨12335023365, 12335023367, v1627, v1627⟩,
  ⟨12335306568, 12335306570, v1632, v1632⟩,
  ⟨12336399610, 12336399612, v1655, v1655⟩,
  ⟨12337463164, 12337463166, v1676, v1676⟩,
  ⟨12338810649, 12338810651, v1704, v1704⟩,
  ⟨12339332565, 12339332567, v1714, v1714⟩,
  ⟨12340145411, 12340145413, v1731, v1731⟩,
  ⟨12340764090, 12340764092, v1743, v1743⟩,
  ⟨12341748441, 12341748443, v1763, v1763⟩,
  ⟨12343287649, 12343287651, v1795, v1795⟩]
def setOfPairs10 : List Pair := [
  ⟨12343396210, 12343396212, v1797, v1797⟩,
  ⟨12344162974, 12344162976, v1812, v1812⟩,
  ⟨12345262306, 12345262308, v1835, v1835⟩,
  ⟨12345800945, 12345800947, v1846, v1846⟩,
  ⟨12346800829, 12346800831, v1866, v1866⟩,
  ⟨12348546990, 12348546992, v1902, v1902⟩,
  ⟨12349000651, 12349000653, v1911, v1911⟩,
  ⟨12349751676, 12349751678, v1926, v1926⟩,
  ⟨12350738103, 12350738105, v1946, v1946⟩,
  ⟨12351588224, 12351588226, v1964, v1964⟩]
def setOfPairs11 : List Pair := [
  ⟨12352158943, 12352158945, v1975, v1975⟩]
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

def raw : List (Nat × Nat) := [(12255954559,12255954561),
  (12256846317,12256846319),
  (12258097193,12258097195),
  (12258564431,12258564433),
  (12259210350,12259210352),
  (12260658749,12260658751),
  (12261215726,12261215728),
  (12262224372,12262224374),
  (12263138186,12263138188),
  (12264131985,12264131987),
  (12265287800,12265287802),
  (12265832523,12265832525),
  (12266613729,12266613731),
  (12267280017,12267280019),
  (12268059047,12268059049),
  (12268947009,12268947011),
  (12269879858,12269879860),
  (12271292210,12271292212),
  (12272081353,12272081355),
  (12272674672,12272674674),
  (12274248095,12274248097),
  (12274325754,12274325756),
  (12274964791,12274964793),
  (12276238034,12276238036),
  (12277255572,12277255574),
  (12278039515,12278039517),
  (12278808372,12278808374),
  (12279151781,12279151783),
  (12280398833,12280398835),
  (12281919003,12281919005),
  (12282517579,12282517581),
  (12283540094,12283540096),
  (12284085556,12284085558),
  (12285219680,12285219682),
  (12285634974,12285634976),
  (12286540004,12286540006),
  (12287259225,12287259227),
  (12288413817,12288413819),
  (12289221707,12289221709),
  (12290524355,12290524357),
  (12291446752,12291446754),
  (12291839411,12291839413),
  (12292670595,12292670597),
  (12293986755,12293986757),
  (12294867770,12294867772),
  (12295475131,12295475133),
  (12296141200,12296141202),
  (12297044668,12297044670),
  (12297884419,12297884421),
  (12298776719,12298776721),
  (12299698387,12299698389),
  (12301123443,12301123445),
  (12302228990,12302228992),
  (12302515605,12302515607),
  (12303163923,12303163925),
  (12304196611,12304196613),
  (12304900429,12304900431),
  (12305756975,12305756977),
  (12306961716,12306961718),
  (12307854692,12307854694),
  (12308085972,12308085974),
  (12309767884,12309767886),
  (12310257388,12310257390),
  (12311446688,12311446690),
  (12312283397,12312283399),
  (12312952821,12312952823),
  (12313984584,12313984586),
  (12314926145,12314926147),
  (12315353398,12315353400),
  (12316315048,12316315050),
  (12316521078,12316521080),
  (12318575082,12318575084),
  (12319295015,12319295017),
  (12320252309,12320252311),
  (12320868191,12320868193),
  (12321807792,12321807794),
  (12322580624,12322580626),
  (12323390010,12323390012),
  (12324183219,12324183221),
  (12325442244,12325442246),
  (12325795434,12325795436),
  (12326857306,12326857308),
  (12327687017,12327687019),
  (12328644094,12328644096),
  (12329714085,12329714087),
  (12330805231,12330805233),
  (12331672866,12331672868),
  (12332401230,12332401232),
  (12332985760,12332985762),
  (12333419879,12333419881),
  (12335023365,12335023367),
  (12335306568,12335306570),
  (12336399610,12336399612),
  (12337463164,12337463166),
  (12338810649,12338810651),
  (12339332565,12339332567),
  (12340145411,12340145413),
  (12340764090,12340764092),
  (12341748441,12341748443),
  (12343287649,12343287651),
  (12343396210,12343396212),
  (12344162974,12344162976),
  (12345262306,12345262308),
  (12345800945,12345800947),
  (12346800829,12346800831),
  (12348546990,12348546992),
  (12349000651,12349000653),
  (12349751676,12349751678),
  (12350738103,12350738105),
  (12351588224,12351588226),
  (12352158943,12352158945)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G11688.ClosedWindow
