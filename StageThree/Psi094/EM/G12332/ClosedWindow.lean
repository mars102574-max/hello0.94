import Psi094.EM.G12332.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G12332.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G12332.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G12332 Generated.Psi094.EM.G12332.Core Generated.Psi094.EM.G12332.Phase3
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
open Generated.Psi094.EM.G12332.Stencil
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
  ⟨12931269473, 12931269475, v19, v19⟩,
  ⟨12932122271, 12932122273, v36, v36⟩,
  ⟨12932401105, 12932401107, v42, v42⟩,
  ⟨12933667387, 12933667389, v67, v67⟩,
  ⟨12934170214, 12934170216, v78, v78⟩,
  ⟨12934806697, 12934806699, v90, v90⟩,
  ⟨12936500176, 12936500178, v125, v125⟩,
  ⟨12937594342, 12937594344, v147, v147⟩,
  ⟨12938071455, 12938071457, v157, v157⟩,
  ⟨12939107350, 12939107352, v178, v178⟩]
def setOfPairs1 : List Pair := [
  ⟨12939446257, 12939446259, v185, v185⟩,
  ⟨12940524207, 12940524209, v207, v207⟩,
  ⟨12941692521, 12941692523, v231, v231⟩,
  ⟨12942347219, 12942347221, v244, v244⟩,
  ⟨12942808130, 12942808132, v253, v253⟩,
  ⟨12944080979, 12944080981, v279, v279⟩,
  ⟨12944918087, 12944918089, v296, v296⟩,
  ⟨12945523530, 12945523532, v309, v309⟩,
  ⟨12946600142, 12946600144, v330, v330⟩,
  ⟨12947768924, 12947768926, v354, v354⟩]
def setOfPairs2 : List Pair := [
  ⟨12948850810, 12948850812, v376, v376⟩,
  ⟨12949608591, 12949608593, v392, v392⟩,
  ⟨12949982747, 12949982749, v399, v399⟩,
  ⟨12951059668, 12951059670, v421, v421⟩,
  ⟨12951547836, 12951547838, v431, v431⟩,
  ⟨12952550489, 12952550491, v451, v451⟩,
  ⟨12953388512, 12953388514, v469, v469⟩,
  ⟨12954483399, 12954483401, v491, v491⟩,
  ⟨12955431930, 12955431932, v510, v510⟩,
  ⟨12956383271, 12956383273, v529, v529⟩]
def setOfPairs3 : List Pair := [
  ⟨12957351505, 12957351507, v549, v549⟩,
  ⟨12958005435, 12958005437, v562, v562⟩,
  ⟨12958983441, 12958983443, v582, v582⟩,
  ⟨12959331972, 12959331974, v589, v589⟩,
  ⟨12960927833, 12960927835, v622, v622⟩,
  ⟨12961498360, 12961498362, v634, v634⟩,
  ⟨12962262506, 12962262508, v649, v649⟩,
  ⟨12962939467, 12962939469, v663, v663⟩,
  ⟨12963381656, 12963381658, v672, v672⟩,
  ⟨12965021032, 12965021034, v705, v705⟩]
def setOfPairs4 : List Pair := [
  ⟨12966058862, 12966058864, v726, v726⟩,
  ⟨12967027406, 12967027408, v746, v746⟩,
  ⟨12967634118, 12967634120, v758, v758⟩,
  ⟨12968381069, 12968381071, v774, v774⟩,
  ⟨12969567459, 12969567461, v798, v798⟩,
  ⟨12969964332, 12969964334, v806, v806⟩,
  ⟨12970452396, 12970452398, v816, v816⟩,
  ⟨12971943532, 12971943534, v846, v846⟩,
  ⟨12972611613, 12972611615, v860, v860⟩,
  ⟨12973445974, 12973445976, v877, v877⟩]
def setOfPairs5 : List Pair := [
  ⟨12974721993, 12974721995, v903, v903⟩,
  ⟨12975407943, 12975407945, v917, v917⟩,
  ⟨12976038844, 12976038846, v929, v929⟩,
  ⟨12977177765, 12977177767, v953, v953⟩,
  ⟨12978431919, 12978431921, v978, v978⟩,
  ⟨12978859017, 12978859019, v987, v987⟩,
  ⟨12979561705, 12979561707, v1001, v1001⟩,
  ⟨12980492198, 12980492200, v1020, v1020⟩,
  ⟨12981128730, 12981128732, v1033, v1033⟩,
  ⟨12982217040, 12982217042, v1055, v1055⟩]
def setOfPairs6 : List Pair := [
  ⟨12982746031, 12982746033, v1066, v1066⟩,
  ⟨12983921922, 12983921924, v1090, v1090⟩,
  ⟨12985584732, 12985584734, v1124, v1124⟩,
  ⟨12986095534, 12986095536, v1134, v1134⟩,
  ⟨12986550934, 12986550936, v1143, v1143⟩,
  ⟨12987402556, 12987402558, v1161, v1161⟩,
  ⟨12988311590, 12988311592, v1179, v1179⟩,
  ⟨12989034920, 12989034922, v1194, v1194⟩,
  ⟨12990298632, 12990298634, v1219, v1219⟩,
  ⟨12990854331, 12990854333, v1231, v1231⟩]
def setOfPairs7 : List Pair := [
  ⟨12991714938, 12991714940, v1248, v1248⟩,
  ⟨12992476681, 12992476683, v1264, v1264⟩,
  ⟨12993456117, 12993456119, v1284, v1284⟩,
  ⟨12994673418, 12994673420, v1308, v1308⟩,
  ⟨12995428563, 12995428565, v1324, v1324⟩,
  ⟨12996398141, 12996398143, v1344, v1344⟩,
  ⟨12997172556, 12997172558, v1359, v1359⟩,
  ⟨12998082888, 12998082890, v1378, v1378⟩,
  ⟨12998850492, 12998850494, v1393, v1393⟩,
  ⟨12999513669, 12999513671, v1407, v1407⟩]
def setOfPairs8 : List Pair := [
  ⟨13000012676, 13000012678, v1417, v1417⟩,
  ⟨13000970771, 13000970773, v1437, v1437⟩,
  ⟨13002560679, 13002560681, v1469, v1469⟩,
  ⟨13003344399, 13003344401, v1485, v1485⟩,
  ⟨13003952799, 13003952801, v1497, v1497⟩,
  ⟨13005077785, 13005077787, v1520, v1520⟩,
  ⟨13005933196, 13005933198, v1538, v1538⟩,
  ⟨13006464898, 13006464900, v1548, v1548⟩,
  ⟨13007421361, 13007421363, v1568, v1568⟩,
  ⟨13008453057, 13008453059, v1589, v1589⟩]
def setOfPairs9 : List Pair := [
  ⟨13009115009, 13009115011, v1602, v1602⟩,
  ⟨13010104086, 13010104088, v1622, v1622⟩,
  ⟨13010736202, 13010736204, v1635, v1635⟩,
  ⟨13011495248, 13011495250, v1651, v1651⟩,
  ⟨13012443472, 13012443474, v1670, v1670⟩,
  ⟨13014030807, 13014030809, v1702, v1702⟩,
  ⟨13014514553, 13014514555, v1712, v1712⟩,
  ⟨13015835362, 13015835364, v1739, v1739⟩,
  ⟨13016254127, 13016254129, v1748, v1748⟩,
  ⟨13016705919, 13016705921, v1757, v1757⟩]
def setOfPairs10 : List Pair := [
  ⟨13017600219, 13017600221, v1775, v1775⟩,
  ⟨13018887308, 13018887310, v1801, v1801⟩,
  ⟨13019357549, 13019357551, v1811, v1811⟩,
  ⟨13020287261, 13020287263, v1830, v1830⟩,
  ⟨13021259829, 13021259831, v1849, v1849⟩,
  ⟨13022528452, 13022528454, v1875, v1875⟩,
  ⟨13023279006, 13023279008, v1890, v1890⟩,
  ⟨13024196121, 13024196123, v1909, v1909⟩,
  ⟨13024390544, 13024390546, v1913, v1913⟩,
  ⟨13026016286, 13026016288, v1946, v1946⟩]
def setOfPairs11 : List Pair := [
  ⟨13026812866, 13026812868, v1962, v1962⟩,
  ⟨13027448046, 13027448048, v1975, v1975⟩]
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

def raw : List (Nat × Nat) := [(12931269473,12931269475),
  (12932122271,12932122273),
  (12932401105,12932401107),
  (12933667387,12933667389),
  (12934170214,12934170216),
  (12934806697,12934806699),
  (12936500176,12936500178),
  (12937594342,12937594344),
  (12938071455,12938071457),
  (12939107350,12939107352),
  (12939446257,12939446259),
  (12940524207,12940524209),
  (12941692521,12941692523),
  (12942347219,12942347221),
  (12942808130,12942808132),
  (12944080979,12944080981),
  (12944918087,12944918089),
  (12945523530,12945523532),
  (12946600142,12946600144),
  (12947768924,12947768926),
  (12948850810,12948850812),
  (12949608591,12949608593),
  (12949982747,12949982749),
  (12951059668,12951059670),
  (12951547836,12951547838),
  (12952550489,12952550491),
  (12953388512,12953388514),
  (12954483399,12954483401),
  (12955431930,12955431932),
  (12956383271,12956383273),
  (12957351505,12957351507),
  (12958005435,12958005437),
  (12958983441,12958983443),
  (12959331972,12959331974),
  (12960927833,12960927835),
  (12961498360,12961498362),
  (12962262506,12962262508),
  (12962939467,12962939469),
  (12963381656,12963381658),
  (12965021032,12965021034),
  (12966058862,12966058864),
  (12967027406,12967027408),
  (12967634118,12967634120),
  (12968381069,12968381071),
  (12969567459,12969567461),
  (12969964332,12969964334),
  (12970452396,12970452398),
  (12971943532,12971943534),
  (12972611613,12972611615),
  (12973445974,12973445976),
  (12974721993,12974721995),
  (12975407943,12975407945),
  (12976038844,12976038846),
  (12977177765,12977177767),
  (12978431919,12978431921),
  (12978859017,12978859019),
  (12979561705,12979561707),
  (12980492198,12980492200),
  (12981128730,12981128732),
  (12982217040,12982217042),
  (12982746031,12982746033),
  (12983921922,12983921924),
  (12985584732,12985584734),
  (12986095534,12986095536),
  (12986550934,12986550936),
  (12987402556,12987402558),
  (12988311590,12988311592),
  (12989034920,12989034922),
  (12990298632,12990298634),
  (12990854331,12990854333),
  (12991714938,12991714940),
  (12992476681,12992476683),
  (12993456117,12993456119),
  (12994673418,12994673420),
  (12995428563,12995428565),
  (12996398141,12996398143),
  (12997172556,12997172558),
  (12998082888,12998082890),
  (12998850492,12998850494),
  (12999513669,12999513671),
  (13000012676,13000012678),
  (13000970771,13000970773),
  (13002560679,13002560681),
  (13003344399,13003344401),
  (13003952799,13003952801),
  (13005077785,13005077787),
  (13005933196,13005933198),
  (13006464898,13006464900),
  (13007421361,13007421363),
  (13008453057,13008453059),
  (13009115009,13009115011),
  (13010104086,13010104088),
  (13010736202,13010736204),
  (13011495248,13011495250),
  (13012443472,13012443474),
  (13014030807,13014030809),
  (13014514553,13014514555),
  (13015835362,13015835364),
  (13016254127,13016254129),
  (13016705919,13016705921),
  (13017600219,13017600221),
  (13018887308,13018887310),
  (13019357549,13019357551),
  (13020287261,13020287263),
  (13021259829,13021259831),
  (13022528452,13022528454),
  (13023279006,13023279008),
  (13024196121,13024196123),
  (13024390544,13024390546),
  (13026016286,13026016288),
  (13026812866,13026812868),
  (13027448046,13027448048)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G12332.ClosedWindow
