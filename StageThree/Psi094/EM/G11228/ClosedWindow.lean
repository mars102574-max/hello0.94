import Psi094.EM.G11228.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G11228.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G11228.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G11228 Generated.Psi094.EM.G11228.Core Generated.Psi094.EM.G11228.Phase3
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


def anc := _root_.Psi094.Tail.anchor 17 5
open Generated.Psi094.EM.G11228.Stencil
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
  ⟨11773748826, 11773748828, v21, v21⟩,
  ⟨11774298167, 11774298169, v32, v32⟩,
  ⟨11775112103, 11775112105, v48, v48⟩,
  ⟨11775660372, 11775660374, v60, v60⟩,
  ⟨11777010668, 11777010670, v87, v87⟩,
  ⟨11778056415, 11778056417, v108, v108⟩,
  ⟨11779279114, 11779279116, v133, v133⟩,
  ⟨11779826124, 11779826126, v144, v144⟩,
  ⟨11780703762, 11780703764, v162, v162⟩,
  ⟨11781187009, 11781187011, v172, v172⟩]
def setOfPairs1 : List Pair := [
  ⟨11782287937, 11782287939, v194, v194⟩,
  ⟨11783034840, 11783034842, v210, v210⟩,
  ⟨11783802929, 11783802931, v225, v225⟩,
  ⟨11784600968, 11784600970, v241, v241⟩,
  ⟨11786041618, 11786041620, v271, v271⟩,
  ⟨11786896336, 11786896338, v288, v288⟩,
  ⟨11787822557, 11787822559, v307, v307⟩,
  ⟨11788425100, 11788425102, v319, v319⟩,
  ⟨11789042687, 11789042689, v332, v332⟩,
  ⟨11790821947, 11790821949, v368, v368⟩]
def setOfPairs2 : List Pair := [
  ⟨11791216544, 11791216546, v376, v376⟩,
  ⟨11791613111, 11791613113, v384, v384⟩,
  ⟨11792945838, 11792945840, v411, v411⟩,
  ⟨11793455846, 11793455848, v422, v422⟩,
  ⟨11794355148, 11794355150, v440, v440⟩,
  ⟨11795173075, 11795173077, v457, v457⟩,
  ⟨11796682094, 11796682096, v487, v487⟩,
  ⟨11797532232, 11797532234, v505, v505⟩,
  ⟨11798428427, 11798428429, v523, v523⟩,
  ⟨11799239475, 11799239477, v539, v539⟩]
def setOfPairs3 : List Pair := [
  ⟨11799831418, 11799831420, v551, v551⟩,
  ⟨11800556957, 11800556959, v566, v566⟩,
  ⟨11801403469, 11801403471, v583, v583⟩,
  ⟨11802423773, 11802423775, v604, v604⟩,
  ⟨11803567400, 11803567402, v627, v627⟩,
  ⟨11804316608, 11804316610, v643, v643⟩,
  ⟨11804744437, 11804744439, v651, v651⟩,
  ⟨11806181990, 11806181992, v681, v681⟩,
  ⟨11807378590, 11807378592, v705, v705⟩,
  ⟨11807655928, 11807655930, v711, v711⟩]
def setOfPairs4 : List Pair := [
  ⟨11808855329, 11808855331, v735, v735⟩,
  ⟨11809632174, 11809632176, v751, v751⟩,
  ⟨11810689635, 11810689637, v772, v772⟩,
  ⟨11811287375, 11811287377, v784, v784⟩,
  ⟨11811932118, 11811932120, v798, v798⟩,
  ⟨11812583233, 11812583235, v811, v811⟩,
  ⟨11813683443, 11813683445, v833, v833⟩,
  ⟨11815161413, 11815161415, v863, v863⟩,
  ⟨11816086028, 11816086030, v882, v882⟩,
  ⟨11816803296, 11816803298, v897, v897⟩]
def setOfPairs5 : List Pair := [
  ⟨11817448576, 11817448578, v910, v910⟩,
  ⟨11818500421, 11818500423, v931, v931⟩,
  ⟨11818992898, 11818992900, v941, v941⟩,
  ⟨11820168074, 11820168076, v965, v965⟩,
  ⟨11821097048, 11821097050, v984, v984⟩,
  ⟨11821706009, 11821706011, v996, v996⟩,
  ⟨11822477986, 11822477988, v1012, v1012⟩,
  ⟨11823696478, 11823696480, v1037, v1037⟩,
  ⟨11824503537, 11824503539, v1053, v1053⟩,
  ⟨11825124915, 11825124917, v1066, v1066⟩]
def setOfPairs6 : List Pair := [
  ⟨11826729349, 11826729351, v1099, v1099⟩,
  ⟨11827500979, 11827500981, v1114, v1114⟩,
  ⟨11828240507, 11828240509, v1129, v1129⟩,
  ⟨11828910887, 11828910889, v1143, v1143⟩,
  ⟨11829478162, 11829478164, v1155, v1155⟩,
  ⟨11830512784, 11830512786, v1176, v1176⟩,
  ⟨11831320810, 11831320812, v1192, v1192⟩,
  ⟨11832383379, 11832383381, v1214, v1214⟩,
  ⟨11833033780, 11833033782, v1227, v1227⟩,
  ⟨11834662966, 11834662968, v1260, v1260⟩]
def setOfPairs7 : List Pair := [
  ⟨11835320413, 11835320415, v1273, v1273⟩,
  ⟨11835806907, 11835806909, v1283, v1283⟩,
  ⟨11837054960, 11837054962, v1309, v1309⟩,
  ⟨11837540941, 11837540943, v1319, v1319⟩,
  ⟨11838527824, 11838527826, v1339, v1339⟩,
  ⟨11839791975, 11839791977, v1364, v1364⟩,
  ⟨11840321832, 11840321834, v1375, v1375⟩,
  ⟨11840953242, 11840953244, v1388, v1388⟩,
  ⟨11841851850, 11841851852, v1406, v1406⟩,
  ⟨11842481684, 11842481686, v1419, v1419⟩]
def setOfPairs8 : List Pair := [
  ⟨11844278981, 11844278983, v1456, v1456⟩,
  ⟨11845044142, 11845044144, v1471, v1471⟩,
  ⟨11845847153, 11845847155, v1488, v1488⟩,
  ⟨11846429816, 11846429818, v1499, v1499⟩,
  ⟨11847751064, 11847751066, v1526, v1526⟩,
  ⟨11848073640, 11848073642, v1533, v1533⟩,
  ⟨11849038082, 11849038084, v1552, v1552⟩,
  ⟨11849451833, 11849451835, v1561, v1561⟩,
  ⟨11850983732, 11850983734, v1592, v1592⟩,
  ⟨11851850038, 11851850040, v1610, v1610⟩]
def setOfPairs9 : List Pair := [
  ⟨11852493823, 11852493825, v1623, v1623⟩,
  ⟨11853857528, 11853857530, v1651, v1651⟩,
  ⟨11854202166, 11854202168, v1658, v1658⟩,
  ⟨11855535070, 11855535072, v1685, v1685⟩,
  ⟨11856147721, 11856147723, v1697, v1697⟩,
  ⟨11857469765, 11857469767, v1724, v1724⟩,
  ⟨11857911965, 11857911967, v1733, v1733⟩,
  ⟨11858554745, 11858554747, v1746, v1746⟩,
  ⟨11859584267, 11859584269, v1767, v1767⟩,
  ⟨11860411226, 11860411228, v1784, v1784⟩]
def setOfPairs10 : List Pair := [
  ⟨11860962968, 11860962970, v1795, v1795⟩,
  ⟨11862354029, 11862354031, v1823, v1823⟩,
  ⟨11863442003, 11863442005, v1846, v1846⟩,
  ⟨11864735178, 11864735180, v1872, v1872⟩,
  ⟨11865066644, 11865066646, v1879, v1879⟩,
  ⟨11865804134, 11865804136, v1894, v1894⟩,
  ⟨11866264829, 11866264831, v1903, v1903⟩,
  ⟨11867658141, 11867658143, v1931, v1931⟩,
  ⟨11868574139, 11868574141, v1950, v1950⟩,
  ⟨11869243719, 11869243721, v1964, v1964⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109]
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

def raw : List (Nat × Nat) := [(11773748826,11773748828),
  (11774298167,11774298169),
  (11775112103,11775112105),
  (11775660372,11775660374),
  (11777010668,11777010670),
  (11778056415,11778056417),
  (11779279114,11779279116),
  (11779826124,11779826126),
  (11780703762,11780703764),
  (11781187009,11781187011),
  (11782287937,11782287939),
  (11783034840,11783034842),
  (11783802929,11783802931),
  (11784600968,11784600970),
  (11786041618,11786041620),
  (11786896336,11786896338),
  (11787822557,11787822559),
  (11788425100,11788425102),
  (11789042687,11789042689),
  (11790821947,11790821949),
  (11791216544,11791216546),
  (11791613111,11791613113),
  (11792945838,11792945840),
  (11793455846,11793455848),
  (11794355148,11794355150),
  (11795173075,11795173077),
  (11796682094,11796682096),
  (11797532232,11797532234),
  (11798428427,11798428429),
  (11799239475,11799239477),
  (11799831418,11799831420),
  (11800556957,11800556959),
  (11801403469,11801403471),
  (11802423773,11802423775),
  (11803567400,11803567402),
  (11804316608,11804316610),
  (11804744437,11804744439),
  (11806181990,11806181992),
  (11807378590,11807378592),
  (11807655928,11807655930),
  (11808855329,11808855331),
  (11809632174,11809632176),
  (11810689635,11810689637),
  (11811287375,11811287377),
  (11811932118,11811932120),
  (11812583233,11812583235),
  (11813683443,11813683445),
  (11815161413,11815161415),
  (11816086028,11816086030),
  (11816803296,11816803298),
  (11817448576,11817448578),
  (11818500421,11818500423),
  (11818992898,11818992900),
  (11820168074,11820168076),
  (11821097048,11821097050),
  (11821706009,11821706011),
  (11822477986,11822477988),
  (11823696478,11823696480),
  (11824503537,11824503539),
  (11825124915,11825124917),
  (11826729349,11826729351),
  (11827500979,11827500981),
  (11828240507,11828240509),
  (11828910887,11828910889),
  (11829478162,11829478164),
  (11830512784,11830512786),
  (11831320810,11831320812),
  (11832383379,11832383381),
  (11833033780,11833033782),
  (11834662966,11834662968),
  (11835320413,11835320415),
  (11835806907,11835806909),
  (11837054960,11837054962),
  (11837540941,11837540943),
  (11838527824,11838527826),
  (11839791975,11839791977),
  (11840321832,11840321834),
  (11840953242,11840953244),
  (11841851850,11841851852),
  (11842481684,11842481686),
  (11844278981,11844278983),
  (11845044142,11845044144),
  (11845847153,11845847155),
  (11846429816,11846429818),
  (11847751064,11847751066),
  (11848073640,11848073642),
  (11849038082,11849038084),
  (11849451833,11849451835),
  (11850983732,11850983734),
  (11851850038,11851850040),
  (11852493823,11852493825),
  (11853857528,11853857530),
  (11854202166,11854202168),
  (11855535070,11855535072),
  (11856147721,11856147723),
  (11857469765,11857469767),
  (11857911965,11857911967),
  (11858554745,11858554747),
  (11859584267,11859584269),
  (11860411226,11860411228),
  (11860962968,11860962970),
  (11862354029,11862354031),
  (11863442003,11863442005),
  (11864735178,11864735180),
  (11865066644,11865066646),
  (11865804134,11865804136),
  (11866264829,11866264831),
  (11867658141,11867658143),
  (11868574139,11868574141),
  (11869243719,11869243721)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G11228.ClosedWindow
