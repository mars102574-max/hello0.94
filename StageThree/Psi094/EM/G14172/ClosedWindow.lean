import Psi094.EM.G14172.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G14172.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G14172.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G14172 Generated.Psi094.EM.G14172.Core Generated.Psi094.EM.G14172.Phase3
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


def anc := _root_.Psi094.Tail.anchor 24 1
open Generated.Psi094.EM.G14172.Stencil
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
  ⟨14860585437, 14860585439, v17, v17⟩,
  ⟨14861076781, 14861076783, v27, v27⟩,
  ⟨14862067502, 14862067504, v47, v47⟩,
  ⟨14862903722, 14862903724, v64, v64⟩,
  ⟨14863080141, 14863080143, v68, v68⟩,
  ⟨14864416572, 14864416574, v95, v95⟩,
  ⟨14865313224, 14865313226, v113, v113⟩,
  ⟨14865824312, 14865824314, v124, v124⟩,
  ⟨14867531824, 14867531826, v159, v159⟩,
  ⟨14868202589, 14868202591, v172, v172⟩]
def setOfPairs1 : List Pair := [
  ⟨14869246103, 14869246105, v193, v193⟩,
  ⟨14869369854, 14869369856, v196, v196⟩,
  ⟨14870485694, 14870485696, v219, v219⟩,
  ⟨14871192142, 14871192144, v233, v233⟩,
  ⟨14871774400, 14871774402, v245, v245⟩,
  ⟨14873046065, 14873046067, v271, v271⟩,
  ⟨14874081367, 14874081369, v292, v292⟩,
  ⟨14874392445, 14874392447, v298, v298⟩,
  ⟨14875626091, 14875626093, v323, v323⟩,
  ⟨14876623919, 14876623921, v344, v344⟩]
def setOfPairs2 : List Pair := [
  ⟨14877298472, 14877298474, v357, v357⟩,
  ⟨14878446501, 14878446503, v381, v381⟩,
  ⟨14879015347, 14879015349, v392, v392⟩,
  ⟨14879774087, 14879774089, v408, v408⟩,
  ⟨14881035694, 14881035696, v433, v433⟩,
  ⟨14881621723, 14881621725, v445, v445⟩,
  ⟨14882111701, 14882111703, v455, v455⟩,
  ⟨14882822743, 14882822745, v470, v470⟩,
  ⟨14883670446, 14883670448, v487, v487⟩,
  ⟨14885367893, 14885367895, v521, v521⟩]
def setOfPairs3 : List Pair := [
  ⟨14886212941, 14886212943, v539, v539⟩,
  ⟨14886711490, 14886711492, v549, v549⟩,
  ⟨14887773145, 14887773147, v570, v570⟩,
  ⟨14888343344, 14888343346, v582, v582⟩,
  ⟨14889226725, 14889226727, v600, v600⟩,
  ⟨14889934150, 14889934152, v614, v614⟩,
  ⟨14890929654, 14890929656, v635, v635⟩,
  ⟨14891710202, 14891710204, v650, v650⟩,
  ⟨14892662668, 14892662670, v670, v670⟩,
  ⟨14893243188, 14893243190, v682, v682⟩]
def setOfPairs4 : List Pair := [
  ⟨14894401846, 14894401848, v705, v705⟩,
  ⟨14895174519, 14895174521, v721, v721⟩,
  ⟨14896101704, 14896101706, v740, v740⟩,
  ⟨14897089157, 14897089159, v760, v760⟩,
  ⟨14898477573, 14898477575, v788, v788⟩,
  ⟨14898642540, 14898642542, v791, v791⟩,
  ⟨14899206856, 14899206858, v803, v803⟩,
  ⟨14900093932, 14900093934, v821, v821⟩,
  ⟨14900995696, 14900995698, v839, v839⟩,
  ⟨14902012406, 14902012408, v860, v860⟩]
def setOfPairs5 : List Pair := [
  ⟨14902476329, 14902476331, v869, v869⟩,
  ⟨14903819899, 14903819901, v897, v897⟩,
  ⟨14904894207, 14904894209, v919, v919⟩,
  ⟨14905747260, 14905747262, v936, v936⟩,
  ⟨14906479269, 14906479271, v951, v951⟩,
  ⟨14907074563, 14907074565, v963, v963⟩,
  ⟨14907674047, 14907674049, v975, v975⟩,
  ⟨14909200673, 14909200675, v1006, v1006⟩,
  ⟨14909766051, 14909766053, v1018, v1018⟩,
  ⟨14910370361, 14910370363, v1030, v1030⟩]
def setOfPairs6 : List Pair := [
  ⟨14911429270, 14911429272, v1052, v1052⟩,
  ⟨14912080310, 14912080312, v1065, v1065⟩,
  ⟨14912571346, 14912571348, v1075, v1075⟩,
  ⟨14914220355, 14914220357, v1108, v1108⟩,
  ⟨14915183057, 14915183059, v1128, v1128⟩,
  ⟨14915960653, 14915960655, v1144, v1144⟩,
  ⟨14916503409, 14916503411, v1155, v1155⟩,
  ⟨14917649465, 14917649467, v1178, v1178⟩,
  ⟨14918160444, 14918160446, v1189, v1189⟩,
  ⟨14919121357, 14919121359, v1208, v1208⟩]
def setOfPairs7 : List Pair := [
  ⟨14919502986, 14919502988, v1216, v1216⟩,
  ⟨14920450810, 14920450812, v1235, v1235⟩,
  ⟨14921777795, 14921777797, v1262, v1262⟩,
  ⟨14922601304, 14922601306, v1279, v1279⟩,
  ⟨14923602657, 14923602659, v1299, v1299⟩,
  ⟨14923933123, 14923933125, v1306, v1306⟩,
  ⟨14925423739, 14925423741, v1336, v1336⟩,
  ⟨14925848787, 14925848789, v1345, v1345⟩,
  ⟨14926872095, 14926872097, v1366, v1366⟩,
  ⟨14927915681, 14927915683, v1387, v1387⟩]
def setOfPairs8 : List Pair := [
  ⟨14928257399, 14928257401, v1394, v1394⟩,
  ⟨14929395019, 14929395021, v1417, v1417⟩,
  ⟨14930021487, 14930021489, v1430, v1430⟩,
  ⟨14930613592, 14930613594, v1442, v1442⟩,
  ⟨14931669544, 14931669546, v1463, v1463⟩,
  ⟨14932712937, 14932712939, v1485, v1485⟩,
  ⟨14934062476, 14934062478, v1512, v1512⟩,
  ⟨14934862376, 14934862378, v1528, v1528⟩,
  ⟨14935395132, 14935395134, v1539, v1539⟩,
  ⟨14936072419, 14936072421, v1553, v1553⟩]
def setOfPairs9 : List Pair := [
  ⟨14937038537, 14937038539, v1573, v1573⟩,
  ⟨14937351444, 14937351446, v1579, v1579⟩,
  ⟨14938997352, 14938997354, v1613, v1613⟩,
  ⟨14939495632, 14939495634, v1623, v1623⟩,
  ⟨14940259782, 14940259784, v1638, v1638⟩,
  ⟨14940865211, 14940865213, v1651, v1651⟩,
  ⟨14942466633, 14942466635, v1683, v1683⟩,
  ⟨14943073979, 14943073981, v1695, v1695⟩,
  ⟨14943658254, 14943658256, v1707, v1707⟩,
  ⟨14944862420, 14944862422, v1732, v1732⟩]
def setOfPairs10 : List Pair := [
  ⟨14945855607, 14945855609, v1752, v1752⟩,
  ⟨14946480102, 14946480104, v1765, v1765⟩,
  ⟨14947308228, 14947308230, v1782, v1782⟩,
  ⟨14947972606, 14947972608, v1795, v1795⟩,
  ⟨14948570136, 14948570138, v1807, v1807⟩,
  ⟨14949380272, 14949380274, v1824, v1824⟩,
  ⟨14950581259, 14950581261, v1848, v1848⟩,
  ⟨14951603670, 14951603672, v1869, v1869⟩,
  ⟨14952998992, 14952998994, v1897, v1897⟩,
  ⟨14953143960, 14953143962, v1900, v1900⟩]
def setOfPairs11 : List Pair := [
  ⟨14953960698, 14953960700, v1917, v1917⟩,
  ⟨14955127072, 14955127074, v1941, v1941⟩,
  ⟨14955703162, 14955703164, v1952, v1952⟩,
  ⟨14956559719, 14956559721, v1970, v1970⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111, 112, 112, 113, 113]
private theorem covered : covers (bank0 ++ bank1 ++ bank2 ++ bank3 ++ bank4 ++ bank5 ++ bank6 ++ bank7 ++ bank8 ++ bank9) keys (runs data) = true := by decide +kernel
private theorem samples : certified (sampleOK cert epsGrid48) (runs data) :=
  covers_sound covered (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append bank0_ok bank1_ok) bank2_ok) bank3_ok) bank4_ok) bank5_ok) bank6_ok) bank7_ok) bank8_ok) bank9_ok)
private theorem signsPart0 : setOfPairs0.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart1 : setOfPairs1.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart2 : setOfPairs2.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart3 : setOfPairs3.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart4 : setOfPairs4.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart5 : setOfPairs5.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart6 : setOfPairs6.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart7 : setOfPairs7.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart8 : setOfPairs8.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart9 : setOfPairs9.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart10 : setOfPairs10.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signsPart11 : setOfPairs11.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by decide +kernel
private theorem signs : data.all (_root_.Psi094.EM.Quad.pairOK .top cert epsGrid48 logNu128 anc) = true := by
  simp only [data,List.all_append,signsPart0,signsPart1,signsPart2,signsPart3,signsPart4,signsPart5,signsPart6,signsPart7,signsPart8,signsPart9,signsPart10,signsPart11,Bool.true_and]

def raw : List (Nat × Nat) := [(14860585437,14860585439),
  (14861076781,14861076783),
  (14862067502,14862067504),
  (14862903722,14862903724),
  (14863080141,14863080143),
  (14864416572,14864416574),
  (14865313224,14865313226),
  (14865824312,14865824314),
  (14867531824,14867531826),
  (14868202589,14868202591),
  (14869246103,14869246105),
  (14869369854,14869369856),
  (14870485694,14870485696),
  (14871192142,14871192144),
  (14871774400,14871774402),
  (14873046065,14873046067),
  (14874081367,14874081369),
  (14874392445,14874392447),
  (14875626091,14875626093),
  (14876623919,14876623921),
  (14877298472,14877298474),
  (14878446501,14878446503),
  (14879015347,14879015349),
  (14879774087,14879774089),
  (14881035694,14881035696),
  (14881621723,14881621725),
  (14882111701,14882111703),
  (14882822743,14882822745),
  (14883670446,14883670448),
  (14885367893,14885367895),
  (14886212941,14886212943),
  (14886711490,14886711492),
  (14887773145,14887773147),
  (14888343344,14888343346),
  (14889226725,14889226727),
  (14889934150,14889934152),
  (14890929654,14890929656),
  (14891710202,14891710204),
  (14892662668,14892662670),
  (14893243188,14893243190),
  (14894401846,14894401848),
  (14895174519,14895174521),
  (14896101704,14896101706),
  (14897089157,14897089159),
  (14898477573,14898477575),
  (14898642540,14898642542),
  (14899206856,14899206858),
  (14900093932,14900093934),
  (14900995696,14900995698),
  (14902012406,14902012408),
  (14902476329,14902476331),
  (14903819899,14903819901),
  (14904894207,14904894209),
  (14905747260,14905747262),
  (14906479269,14906479271),
  (14907074563,14907074565),
  (14907674047,14907674049),
  (14909200673,14909200675),
  (14909766051,14909766053),
  (14910370361,14910370363),
  (14911429270,14911429272),
  (14912080310,14912080312),
  (14912571346,14912571348),
  (14914220355,14914220357),
  (14915183057,14915183059),
  (14915960653,14915960655),
  (14916503409,14916503411),
  (14917649465,14917649467),
  (14918160444,14918160446),
  (14919121357,14919121359),
  (14919502986,14919502988),
  (14920450810,14920450812),
  (14921777795,14921777797),
  (14922601304,14922601306),
  (14923602657,14923602659),
  (14923933123,14923933125),
  (14925423739,14925423741),
  (14925848787,14925848789),
  (14926872095,14926872097),
  (14927915681,14927915683),
  (14928257399,14928257401),
  (14929395019,14929395021),
  (14930021487,14930021489),
  (14930613592,14930613594),
  (14931669544,14931669546),
  (14932712937,14932712939),
  (14934062476,14934062478),
  (14934862376,14934862378),
  (14935395132,14935395134),
  (14936072419,14936072421),
  (14937038537,14937038539),
  (14937351444,14937351446),
  (14938997352,14938997354),
  (14939495632,14939495634),
  (14940259782,14940259784),
  (14940865211,14940865213),
  (14942466633,14942466635),
  (14943073979,14943073981),
  (14943658254,14943658256),
  (14944862420,14944862422),
  (14945855607,14945855609),
  (14946480102,14946480104),
  (14947308228,14947308230),
  (14947972606,14947972608),
  (14948570136,14948570138),
  (14949380272,14949380274),
  (14950581259,14950581261),
  (14951603670,14951603672),
  (14952998992,14952998994),
  (14953143960,14953143962),
  (14953960698,14953960700),
  (14955127072,14955127074),
  (14955703162,14955703164),
  (14956559719,14956559721)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G14172.ClosedWindow
