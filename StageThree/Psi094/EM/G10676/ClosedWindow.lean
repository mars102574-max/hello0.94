import Psi094.EM.G10676.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G10676.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G10676.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G10676 Generated.Psi094.EM.G10676.Core Generated.Psi094.EM.G10676.Phase3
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


def anc := _root_.Psi094.Tail.anchor 1 15
open Generated.Psi094.EM.G10676.Stencil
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
  ⟨11195019261, 11195019263, v22, v22⟩,
  ⟨11195550920, 11195550922, v33, v33⟩,
  ⟨11197770629, 11197770631, v78, v78⟩,
  ⟨11198145266, 11198145268, v86, v86⟩,
  ⟨11198733267, 11198733269, v98, v98⟩,
  ⟨11199971750, 11199971752, v123, v123⟩,
  ⟨11200610227, 11200610229, v136, v136⟩,
  ⟨11201351030, 11201351032, v151, v151⟩,
  ⟨11202506721, 11202506723, v175, v175⟩,
  ⟨11202911567, 11202911569, v183, v183⟩]
def setOfPairs1 : List Pair := [
  ⟨11204187108, 11204187110, v209, v209⟩,
  ⟨11205138239, 11205138241, v228, v228⟩,
  ⟨11205597799, 11205597801, v238, v238⟩,
  ⟨11206617448, 11206617450, v258, v258⟩,
  ⟨11207806814, 11207806816, v283, v283⟩,
  ⟨11208974665, 11208974667, v306, v306⟩,
  ⟨11209597793, 11209597795, v319, v319⟩,
  ⟨11210608699, 11210608701, v340, v340⟩,
  ⟨11211428054, 11211428056, v356, v356⟩,
  ⟨11211617353, 11211617355, v360, v360⟩]
def setOfPairs2 : List Pair := [
  ⟨11212872874, 11212872876, v386, v386⟩,
  ⟨11213631123, 11213631125, v401, v401⟩,
  ⟨11214623307, 11214623309, v421, v421⟩,
  ⟨11215604104, 11215604106, v441, v441⟩,
  ⟨11216808005, 11216808007, v466, v466⟩,
  ⟨11217788485, 11217788487, v486, v486⟩,
  ⟨11218546903, 11218546905, v501, v501⟩,
  ⟨11218928485, 11218928487, v509, v509⟩,
  ⟨11219884573, 11219884575, v528, v528⟩,
  ⟨11221293750, 11221293752, v557, v557⟩]
def setOfPairs3 : List Pair := [
  ⟨11222066416, 11222066418, v573, v573⟩,
  ⟨11222540414, 11222540416, v582, v582⟩,
  ⟨11223338550, 11223338552, v599, v599⟩,
  ⟨11224113029, 11224113031, v614, v614⟩,
  ⟨11225437501, 11225437503, v641, v641⟩,
  ⟨11226312649, 11226312651, v659, v659⟩,
  ⟨11227685663, 11227685665, v687, v687⟩,
  ⟨11228172645, 11228172647, v697, v697⟩,
  ⟨11229118450, 11229118452, v716, v716⟩,
  ⟨11229792666, 11229792668, v730, v730⟩]
def setOfPairs4 : List Pair := [
  ⟨11230776460, 11230776462, v750, v750⟩,
  ⟨11231182695, 11231182697, v758, v758⟩,
  ⟨11232189595, 11232189597, v779, v779⟩,
  ⟨11233457442, 11233457444, v804, v804⟩,
  ⟨11234151195, 11234151197, v819, v819⟩,
  ⟨11235371654, 11235371656, v843, v843⟩,
  ⟨11236076258, 11236076260, v858, v858⟩,
  ⟨11236704594, 11236704596, v871, v871⟩,
  ⟨11238239326, 11238239328, v902, v902⟩,
  ⟨11238720847, 11238720849, v912, v912⟩]
def setOfPairs5 : List Pair := [
  ⟨11239759689, 11239759691, v933, v933⟩,
  ⟨11240140929, 11240140931, v940, v940⟩,
  ⟨11241664615, 11241664617, v971, v971⟩,
  ⟨11241921111, 11241921113, v977, v977⟩,
  ⟨11242685857, 11242685859, v992, v992⟩,
  ⟨11243601638, 11243601640, v1011, v1011⟩,
  ⟨11245132638, 11245132640, v1042, v1042⟩,
  ⟨11246346271, 11246346273, v1067, v1067⟩,
  ⟨11246973794, 11246973796, v1079, v1079⟩,
  ⟨11247296244, 11247296246, v1086, v1086⟩]
def setOfPairs6 : List Pair := [
  ⟨11248456565, 11248456567, v1110, v1110⟩,
  ⟨11249281255, 11249281257, v1126, v1126⟩,
  ⟨11249846963, 11249846965, v1138, v1138⟩,
  ⟨11251398950, 11251398952, v1169, v1169⟩,
  ⟨11251728543, 11251728545, v1176, v1176⟩,
  ⟨11252622902, 11252622904, v1194, v1194⟩,
  ⟨11253540497, 11253540499, v1213, v1213⟩,
  ⟨11254933376, 11254933378, v1241, v1241⟩,
  ⟨11255507899, 11255507901, v1253, v1253⟩,
  ⟨11256370175, 11256370177, v1271, v1271⟩]
def setOfPairs7 : List Pair := [
  ⟨11257521934, 11257521936, v1294, v1294⟩,
  ⟨11258608455, 11258608457, v1316, v1316⟩,
  ⟨11258991159, 11258991161, v1324, v1324⟩,
  ⟨11259728882, 11259728884, v1339, v1339⟩,
  ⟨11260460514, 11260460516, v1354, v1354⟩,
  ⟨11261267780, 11261267782, v1370, v1370⟩,
  ⟨11262655812, 11262655814, v1398, v1398⟩,
  ⟨11263500386, 11263500388, v1416, v1416⟩,
  ⟨11264606595, 11264606597, v1438, v1438⟩,
  ⟨11265466336, 11265466338, v1456, v1456⟩]
def setOfPairs8 : List Pair := [
  ⟨11266251098, 11266251100, v1472, v1472⟩,
  ⟨11267085721, 11267085723, v1489, v1489⟩,
  ⟨11267574626, 11267574628, v1499, v1499⟩,
  ⟨11268939696, 11268939698, v1526, v1526⟩,
  ⟨11269680301, 11269680303, v1541, v1541⟩,
  ⟨11270372185, 11270372187, v1555, v1555⟩,
  ⟨11271429635, 11271429637, v1577, v1577⟩,
  ⟨11272149488, 11272149490, v1592, v1592⟩,
  ⟨11272719461, 11272719463, v1603, v1603⟩,
  ⟨11274492276, 11274492278, v1639, v1639⟩]
def setOfPairs9 : List Pair := [
  ⟨11275284980, 11275284982, v1655, v1655⟩,
  ⟨11276247939, 11276247941, v1675, v1675⟩,
  ⟨11276706339, 11276706341, v1684, v1684⟩,
  ⟨11277456665, 11277456667, v1700, v1700⟩,
  ⟨11278491040, 11278491042, v1721, v1721⟩,
  ⟨11279272196, 11279272198, v1737, v1737⟩,
  ⟨11280108105, 11280108107, v1754, v1754⟩,
  ⟨11280677462, 11280677464, v1765, v1765⟩,
  ⟨11282417651, 11282417653, v1801, v1801⟩,
  ⟨11283065466, 11283065468, v1814, v1814⟩]
def setOfPairs10 : List Pair := [
  ⟨11283933404, 11283933406, v1831, v1831⟩,
  ⟨11284713491, 11284713493, v1847, v1847⟩,
  ⟨11285536369, 11285536371, v1864, v1864⟩,
  ⟨11286601276, 11286601278, v1886, v1886⟩,
  ⟨11287592761, 11287592763, v1906, v1906⟩,
  ⟨11288323723, 11288323725, v1921, v1921⟩,
  ⟨11288870069, 11288870071, v1932, v1932⟩,
  ⟨11289826272, 11289826274, v1951, v1951⟩,
  ⟨11290552534, 11290552536, v1966, v1966⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108]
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
private theorem signs : data.all (_root_.Psi094.EM.Quad.pairOK .mid cert epsGrid48 logNu128 anc) = true := by
  simp only [data,List.all_append,signsPart0,signsPart1,signsPart2,signsPart3,signsPart4,signsPart5,signsPart6,signsPart7,signsPart8,signsPart9,signsPart10,Bool.true_and]

def raw : List (Nat × Nat) := [(11195019261,11195019263),
  (11195550920,11195550922),
  (11197770629,11197770631),
  (11198145266,11198145268),
  (11198733267,11198733269),
  (11199971750,11199971752),
  (11200610227,11200610229),
  (11201351030,11201351032),
  (11202506721,11202506723),
  (11202911567,11202911569),
  (11204187108,11204187110),
  (11205138239,11205138241),
  (11205597799,11205597801),
  (11206617448,11206617450),
  (11207806814,11207806816),
  (11208974665,11208974667),
  (11209597793,11209597795),
  (11210608699,11210608701),
  (11211428054,11211428056),
  (11211617353,11211617355),
  (11212872874,11212872876),
  (11213631123,11213631125),
  (11214623307,11214623309),
  (11215604104,11215604106),
  (11216808005,11216808007),
  (11217788485,11217788487),
  (11218546903,11218546905),
  (11218928485,11218928487),
  (11219884573,11219884575),
  (11221293750,11221293752),
  (11222066416,11222066418),
  (11222540414,11222540416),
  (11223338550,11223338552),
  (11224113029,11224113031),
  (11225437501,11225437503),
  (11226312649,11226312651),
  (11227685663,11227685665),
  (11228172645,11228172647),
  (11229118450,11229118452),
  (11229792666,11229792668),
  (11230776460,11230776462),
  (11231182695,11231182697),
  (11232189595,11232189597),
  (11233457442,11233457444),
  (11234151195,11234151197),
  (11235371654,11235371656),
  (11236076258,11236076260),
  (11236704594,11236704596),
  (11238239326,11238239328),
  (11238720847,11238720849),
  (11239759689,11239759691),
  (11240140929,11240140931),
  (11241664615,11241664617),
  (11241921111,11241921113),
  (11242685857,11242685859),
  (11243601638,11243601640),
  (11245132638,11245132640),
  (11246346271,11246346273),
  (11246973794,11246973796),
  (11247296244,11247296246),
  (11248456565,11248456567),
  (11249281255,11249281257),
  (11249846963,11249846965),
  (11251398950,11251398952),
  (11251728543,11251728545),
  (11252622902,11252622904),
  (11253540497,11253540499),
  (11254933376,11254933378),
  (11255507899,11255507901),
  (11256370175,11256370177),
  (11257521934,11257521936),
  (11258608455,11258608457),
  (11258991159,11258991161),
  (11259728882,11259728884),
  (11260460514,11260460516),
  (11261267780,11261267782),
  (11262655812,11262655814),
  (11263500386,11263500388),
  (11264606595,11264606597),
  (11265466336,11265466338),
  (11266251098,11266251100),
  (11267085721,11267085723),
  (11267574626,11267574628),
  (11268939696,11268939698),
  (11269680301,11269680303),
  (11270372185,11270372187),
  (11271429635,11271429637),
  (11272149488,11272149490),
  (11272719461,11272719463),
  (11274492276,11274492278),
  (11275284980,11275284982),
  (11276247939,11276247941),
  (11276706339,11276706341),
  (11277456665,11277456667),
  (11278491040,11278491042),
  (11279272196,11279272198),
  (11280108105,11280108107),
  (11280677462,11280677464),
  (11282417651,11282417653),
  (11283065466,11283065468),
  (11283933404,11283933406),
  (11284713491,11284713493),
  (11285536369,11285536371),
  (11286601276,11286601278),
  (11287592761,11287592763),
  (11288323723,11288323725),
  (11288870069,11288870071),
  (11289826272,11289826274),
  (11290552534,11290552536)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G10676.ClosedWindow
