import Psi094.EM.G10860.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G10860.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G10860.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G10860 Generated.Psi094.EM.G10860.Core Generated.Psi094.EM.G10860.Phase3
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


def anc := _root_.Psi094.Tail.anchor 9 10
open Generated.Psi094.EM.G10860.Stencil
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
  ⟨11388212221, 11388212223, v28, v28⟩,
  ⟨11389542291, 11389542293, v55, v55⟩,
  ⟨11390427598, 11390427600, v73, v73⟩,
  ⟨11390687808, 11390687810, v78, v78⟩,
  ⟨11391606097, 11391606099, v97, v97⟩,
  ⟨11392378244, 11392378246, v112, v112⟩,
  ⟨11393325897, 11393325899, v132, v132⟩,
  ⟨11394150725, 11394150727, v148, v148⟩,
  ⟨11395405476, 11395405478, v174, v174⟩,
  ⟨11395635000, 11395635002, v179, v179⟩]
def setOfPairs1 : List Pair := [
  ⟨11397546981, 11397546983, v218, v218⟩,
  ⟨11398154210, 11398154212, v230, v230⟩,
  ⟨11398565066, 11398565068, v238, v238⟩,
  ⟨11399485092, 11399485094, v257, v257⟩,
  ⟨11400889683, 11400889685, v286, v286⟩,
  ⟨11401505471, 11401505473, v298, v298⟩,
  ⟨11402409578, 11402409580, v316, v316⟩,
  ⟨11402987060, 11402987062, v328, v328⟩,
  ⟨11403888193, 11403888195, v347, v347⟩,
  ⟨11404460988, 11404460990, v358, v358⟩]
def setOfPairs2 : List Pair := [
  ⟨11405757249, 11405757251, v385, v385⟩,
  ⟨11407002109, 11407002111, v410, v410⟩,
  ⟨11408042210, 11408042212, v431, v431⟩,
  ⟨11408569460, 11408569462, v442, v442⟩,
  ⟨11409490657, 11409490659, v461, v461⟩,
  ⟨11410271830, 11410271832, v476, v476⟩,
  ⟨11411154587, 11411154589, v494, v494⟩,
  ⟨11411636397, 11411636399, v504, v504⟩,
  ⟨11412700993, 11412700995, v526, v526⟩,
  ⟨11414038151, 11414038153, v553, v553⟩]
def setOfPairs3 : List Pair := [
  ⟨11414619790, 11414619792, v565, v565⟩,
  ⟨11415316083, 11415316085, v579, v579⟩,
  ⟨11416443749, 11416443751, v602, v602⟩,
  ⟨11417475161, 11417475163, v623, v623⟩,
  ⟨11418522000, 11418522002, v644, v644⟩,
  ⟨11419297816, 11419297818, v660, v660⟩,
  ⟨11419848556, 11419848558, v671, v671⟩,
  ⟨11421190039, 11421190041, v699, v699⟩,
  ⟨11421420912, 11421420914, v703, v703⟩,
  ⟨11422502757, 11422502759, v725, v725⟩]
def setOfPairs4 : List Pair := [
  ⟨11423117409, 11423117411, v738, v738⟩,
  ⟨11424005868, 11424005870, v756, v756⟩,
  ⟨11425832090, 11425832092, v793, v793⟩,
  ⟨11426269771, 11426269773, v802, v802⟩,
  ⟨11427293841, 11427293843, v823, v823⟩,
  ⟨11428298292, 11428298294, v843, v843⟩,
  ⟨11428378608, 11428378610, v845, v845⟩,
  ⟨11429502277, 11429502279, v868, v868⟩,
  ⟨11430813323, 11430813325, v894, v894⟩,
  ⟨11431684727, 11431684729, v912, v912⟩]
def setOfPairs5 : List Pair := [
  ⟨11431929536, 11431929538, v917, v917⟩,
  ⟨11432978155, 11432978157, v938, v938⟩,
  ⟨11433996265, 11433996267, v959, v959⟩,
  ⟨11435114198, 11435114200, v982, v982⟩,
  ⟨11435820893, 11435820895, v996, v996⟩,
  ⟨11437059513, 11437059515, v1021, v1021⟩,
  ⟨11437846766, 11437846768, v1037, v1037⟩,
  ⟨11439019017, 11439019019, v1061, v1061⟩,
  ⟨11439382246, 11439382248, v1069, v1069⟩,
  ⟨11439794530, 11439794532, v1077, v1077⟩]
def setOfPairs6 : List Pair := [
  ⟨11440890704, 11440890706, v1099, v1099⟩,
  ⟨11442056188, 11442056190, v1123, v1123⟩,
  ⟨11442609680, 11442609682, v1134, v1134⟩,
  ⟨11444083609, 11444083611, v1164, v1164⟩,
  ⟨11444830979, 11444830981, v1180, v1180⟩,
  ⟨11445667512, 11445667514, v1197, v1197⟩,
  ⟨11446762907, 11446762909, v1219, v1219⟩,
  ⟨11447179895, 11447179897, v1227, v1227⟩,
  ⟨11448387591, 11448387593, v1252, v1252⟩,
  ⟨11449055665, 11449055667, v1265, v1265⟩]
def setOfPairs7 : List Pair := [
  ⟨11450062096, 11450062098, v1286, v1286⟩,
  ⟨11450943529, 11450943531, v1304, v1304⟩,
  ⟨11451558481, 11451558483, v1316, v1316⟩,
  ⟨11452422774, 11452422776, v1334, v1334⟩,
  ⟨11452984822, 11452984824, v1345, v1345⟩,
  ⟨11455143798, 11455143800, v1389, v1389⟩,
  ⟨11455480732, 11455480734, v1396, v1396⟩,
  ⟨11456560222, 11456560224, v1418, v1418⟩,
  ⟨11456804404, 11456804406, v1423, v1423⟩,
  ⟨11458039566, 11458039568, v1448, v1448⟩]
def setOfPairs8 : List Pair := [
  ⟨11458927444, 11458927446, v1466, v1466⟩,
  ⟨11459329210, 11459329212, v1474, v1474⟩,
  ⟨11460428372, 11460428374, v1497, v1497⟩,
  ⟨11461404611, 11461404613, v1517, v1517⟩,
  ⟨11462381353, 11462381355, v1537, v1537⟩,
  ⟨11463276224, 11463276226, v1555, v1555⟩,
  ⟨11464423341, 11464423343, v1578, v1578⟩,
  ⟨11464876147, 11464876149, v1587, v1587⟩,
  ⟨11465911637, 11465911639, v1608, v1608⟩,
  ⟨11467137825, 11467137827, v1633, v1633⟩]
def setOfPairs9 : List Pair := [
  ⟨11467792810, 11467792812, v1647, v1647⟩,
  ⟨11468611994, 11468611996, v1663, v1663⟩,
  ⟨11469281533, 11469281535, v1677, v1677⟩,
  ⟨11469987731, 11469987733, v1691, v1691⟩,
  ⟨11470763664, 11470763666, v1707, v1707⟩,
  ⟨11472202193, 11472202195, v1736, v1736⟩,
  ⟨11472905013, 11472905015, v1751, v1751⟩,
  ⟨11474167020, 11474167022, v1776, v1776⟩,
  ⟨11475207215, 11475207217, v1798, v1798⟩,
  ⟨11475802730, 11475802732, v1810, v1810⟩]
def setOfPairs10 : List Pair := [
  ⟨11476188634, 11476188636, v1817, v1817⟩,
  ⟨11477313523, 11477313525, v1840, v1840⟩,
  ⟨11477967977, 11477967979, v1854, v1854⟩,
  ⟨11479511740, 11479511742, v1885, v1885⟩,
  ⟨11479905862, 11479905864, v1893, v1893⟩,
  ⟨11480623624, 11480623626, v1908, v1908⟩,
  ⟨11481556606, 11481556608, v1927, v1927⟩,
  ⟨11482802368, 11482802370, v1952, v1952⟩,
  ⟨11483669108, 11483669110, v1970, v1970⟩]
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

def raw : List (Nat × Nat) := [(11388212221,11388212223),
  (11389542291,11389542293),
  (11390427598,11390427600),
  (11390687808,11390687810),
  (11391606097,11391606099),
  (11392378244,11392378246),
  (11393325897,11393325899),
  (11394150725,11394150727),
  (11395405476,11395405478),
  (11395635000,11395635002),
  (11397546981,11397546983),
  (11398154210,11398154212),
  (11398565066,11398565068),
  (11399485092,11399485094),
  (11400889683,11400889685),
  (11401505471,11401505473),
  (11402409578,11402409580),
  (11402987060,11402987062),
  (11403888193,11403888195),
  (11404460988,11404460990),
  (11405757249,11405757251),
  (11407002109,11407002111),
  (11408042210,11408042212),
  (11408569460,11408569462),
  (11409490657,11409490659),
  (11410271830,11410271832),
  (11411154587,11411154589),
  (11411636397,11411636399),
  (11412700993,11412700995),
  (11414038151,11414038153),
  (11414619790,11414619792),
  (11415316083,11415316085),
  (11416443749,11416443751),
  (11417475161,11417475163),
  (11418522000,11418522002),
  (11419297816,11419297818),
  (11419848556,11419848558),
  (11421190039,11421190041),
  (11421420912,11421420914),
  (11422502757,11422502759),
  (11423117409,11423117411),
  (11424005868,11424005870),
  (11425832090,11425832092),
  (11426269771,11426269773),
  (11427293841,11427293843),
  (11428298292,11428298294),
  (11428378608,11428378610),
  (11429502277,11429502279),
  (11430813323,11430813325),
  (11431684727,11431684729),
  (11431929536,11431929538),
  (11432978155,11432978157),
  (11433996265,11433996267),
  (11435114198,11435114200),
  (11435820893,11435820895),
  (11437059513,11437059515),
  (11437846766,11437846768),
  (11439019017,11439019019),
  (11439382246,11439382248),
  (11439794530,11439794532),
  (11440890704,11440890706),
  (11442056188,11442056190),
  (11442609680,11442609682),
  (11444083609,11444083611),
  (11444830979,11444830981),
  (11445667512,11445667514),
  (11446762907,11446762909),
  (11447179895,11447179897),
  (11448387591,11448387593),
  (11449055665,11449055667),
  (11450062096,11450062098),
  (11450943529,11450943531),
  (11451558481,11451558483),
  (11452422774,11452422776),
  (11452984822,11452984824),
  (11455143798,11455143800),
  (11455480732,11455480734),
  (11456560222,11456560224),
  (11456804404,11456804406),
  (11458039566,11458039568),
  (11458927444,11458927446),
  (11459329210,11459329212),
  (11460428372,11460428374),
  (11461404611,11461404613),
  (11462381353,11462381355),
  (11463276224,11463276226),
  (11464423341,11464423343),
  (11464876147,11464876149),
  (11465911637,11465911639),
  (11467137825,11467137827),
  (11467792810,11467792812),
  (11468611994,11468611996),
  (11469281533,11469281535),
  (11469987731,11469987733),
  (11470763664,11470763666),
  (11472202193,11472202195),
  (11472905013,11472905015),
  (11474167020,11474167022),
  (11475207215,11475207217),
  (11475802730,11475802732),
  (11476188634,11476188636),
  (11477313523,11477313525),
  (11477967977,11477967979),
  (11479511740,11479511742),
  (11479905862,11479905864),
  (11480623624,11480623626),
  (11481556606,11481556608),
  (11482802368,11482802370),
  (11483669108,11483669110)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G10860.ClosedWindow
