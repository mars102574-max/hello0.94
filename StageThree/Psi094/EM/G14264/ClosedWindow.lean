import Psi094.EM.G14264.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G14264.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G14264.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G14264 Generated.Psi094.EM.G14264.Core Generated.Psi094.EM.G14264.Phase3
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


def anc := _root_.Psi094.Tail.anchor 5 13
open Generated.Psi094.EM.G14264.Stencil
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
  ⟨14957236999, 14957237001, v21, v21⟩,
  ⟨14958569947, 14958569949, v48, v48⟩,
  ⟨14958996546, 14958996548, v57, v57⟩,
  ⟨14959957769, 14959957771, v76, v76⟩,
  ⟨14960451333, 14960451335, v86, v86⟩,
  ⟨14961695419, 14961695421, v112, v112⟩,
  ⟨14963061664, 14963061666, v139, v139⟩,
  ⟨14963905747, 14963905749, v157, v157⟩,
  ⟨14964168977, 14964168979, v162, v162⟩,
  ⟨14965250020, 14965250022, v184, v184⟩]
def setOfPairs1 : List Pair := [
  ⟨14965885874, 14965885876, v197, v197⟩,
  ⟨14966773555, 14966773557, v215, v215⟩,
  ⟨14967496166, 14967496168, v230, v230⟩,
  ⟨14968163638, 14968163640, v243, v243⟩,
  ⟨14969382710, 14969382712, v268, v268⟩,
  ⟨14970316273, 14970316275, v287, v287⟩,
  ⟨14971300364, 14971300366, v307, v307⟩,
  ⟨14972330673, 14972330675, v328, v328⟩,
  ⟨14972783068, 14972783070, v337, v337⟩,
  ⟨14973474801, 14973474803, v351, v351⟩]
def setOfPairs2 : List Pair := [
  ⟨14974498623, 14974498625, v372, v372⟩,
  ⟨14975764240, 14975764242, v398, v398⟩,
  ⟨14976274585, 14976274587, v408, v408⟩,
  ⟨14977028244, 14977028246, v424, v424⟩,
  ⟨14977407645, 14977407647, v431, v431⟩,
  ⟨14978653606, 14978653608, v457, v457⟩,
  ⟨14979320578, 14979320580, v470, v470⟩,
  ⟨14980873734, 14980873736, v502, v502⟩,
  ⟨14981360491, 14981360493, v512, v512⟩,
  ⟨14982435487, 14982435489, v534, v534⟩]
def setOfPairs3 : List Pair := [
  ⟨14983557892, 14983557894, v556, v556⟩,
  ⟨14983955853, 14983955855, v565, v565⟩,
  ⟨14984359456, 14984359458, v573, v573⟩,
  ⟨14985341267, 14985341269, v593, v593⟩,
  ⟨14986432809, 14986432811, v615, v615⟩,
  ⟨14987124490, 14987124492, v629, v629⟩,
  ⟨14988277670, 14988277672, v652, v652⟩,
  ⟨14988853001, 14988853003, v664, v664⟩,
  ⟨14989874240, 14989874242, v685, v685⟩,
  ⟨14990803666, 14990803668, v704, v704⟩]
def setOfPairs4 : List Pair := [
  ⟨14991627191, 14991627193, v721, v721⟩,
  ⟨14992642526, 14992642528, v741, v741⟩,
  ⟨14993413707, 14993413709, v757, v757⟩,
  ⟨14994205620, 14994205622, v773, v773⟩,
  ⟨14994923371, 14994923373, v788, v788⟩,
  ⟨14995704979, 14995704981, v804, v804⟩,
  ⟨14996669126, 14996669128, v823, v823⟩,
  ⟨14997291207, 14997291209, v836, v836⟩,
  ⟨14997657321, 14997657323, v843, v843⟩,
  ⟨14999939110, 14999939112, v890, v890⟩]
def setOfPairs5 : List Pair := [
  ⟨15000289729, 15000289731, v897, v897⟩,
  ⟨15001084899, 15001084901, v913, v913⟩,
  ⟨15001911887, 15001911889, v930, v930⟩,
  ⟨15002414858, 15002414860, v940, v940⟩,
  ⟨15003602804, 15003602806, v964, v964⟩,
  ⟨15004268209, 15004268211, v978, v978⟩,
  ⟨15005097888, 15005097890, v995, v995⟩,
  ⟨15006145152, 15006145154, v1016, v1016⟩,
  ⟨15006602179, 15006602181, v1025, v1025⟩,
  ⟨15007739445, 15007739447, v1048, v1048⟩]
def setOfPairs6 : List Pair := [
  ⟨15008444321, 15008444323, v1063, v1063⟩,
  ⟨15009638571, 15009638573, v1087, v1087⟩,
  ⟨15010276998, 15010277000, v1100, v1100⟩,
  ⟨15011677752, 15011677754, v1129, v1129⟩,
  ⟨15012012229, 15012012231, v1135, v1135⟩,
  ⟨15013186594, 15013186596, v1159, v1159⟩,
  ⟨15013646347, 15013646349, v1169, v1169⟩,
  ⟨15014382065, 15014382067, v1184, v1184⟩,
  ⟨15014855930, 15014855932, v1193, v1193⟩,
  ⟨15016204411, 15016204413, v1221, v1221⟩]
def setOfPairs7 : List Pair := [
  ⟨15017234429, 15017234431, v1242, v1242⟩,
  ⟨15017853402, 15017853404, v1254, v1254⟩,
  ⟨15019091756, 15019091758, v1279, v1279⟩,
  ⟨15020015181, 15020015183, v1298, v1298⟩,
  ⟨15020604018, 15020604020, v1310, v1310⟩,
  ⟨15021375127, 15021375129, v1326, v1326⟩,
  ⟨15022058486, 15022058488, v1340, v1340⟩,
  ⟨15023117275, 15023117277, v1361, v1361⟩,
  ⟨15024172245, 15024172247, v1383, v1383⟩,
  ⟨15024897047, 15024897049, v1397, v1397⟩]
def setOfPairs8 : List Pair := [
  ⟨15025323729, 15025323731, v1406, v1406⟩,
  ⟨15026072129, 15026072131, v1421, v1421⟩,
  ⟨15027236689, 15027236691, v1445, v1445⟩,
  ⟨15028287428, 15028287430, v1466, v1466⟩,
  ⟨15029466455, 15029466457, v1490, v1490⟩,
  ⟨15030490198, 15030490200, v1511, v1511⟩,
  ⟨15030606185, 15030606187, v1514, v1514⟩,
  ⟨15031493122, 15031493124, v1532, v1532⟩,
  ⟨15032557962, 15032557964, v1553, v1553⟩,
  ⟨15033350979, 15033350981, v1569, v1569⟩]
def setOfPairs9 : List Pair := [
  ⟨15033638549, 15033638551, v1575, v1575⟩,
  ⟨15035118048, 15035118050, v1605, v1605⟩,
  ⟨15035474450, 15035474452, v1613, v1613⟩,
  ⟨15037185917, 15037185919, v1647, v1647⟩,
  ⟨15037557533, 15037557535, v1655, v1655⟩,
  ⟨15038605466, 15038605468, v1676, v1676⟩,
  ⟨15038997026, 15038997028, v1684, v1684⟩,
  ⟨15040346865, 15040346867, v1712, v1712⟩,
  ⟨15041386903, 15041386905, v1733, v1733⟩,
  ⟨15041851683, 15041851685, v1742, v1742⟩]
def setOfPairs10 : List Pair := [
  ⟨15042494502, 15042494504, v1756, v1756⟩,
  ⟨15043494784, 15043494786, v1776, v1776⟩,
  ⟨15044307294, 15044307296, v1792, v1792⟩,
  ⟨15044828109, 15044828111, v1803, v1803⟩,
  ⟨15045839105, 15045839107, v1824, v1824⟩,
  ⟨15047170783, 15047170785, v1851, v1851⟩,
  ⟨15048231654, 15048231656, v1872, v1872⟩,
  ⟨15048860230, 15048860232, v1885, v1885⟩,
  ⟨15049636611, 15049636613, v1901, v1901⟩,
  ⟨15050509300, 15050509302, v1919, v1919⟩]
def setOfPairs11 : List Pair := [
  ⟨15050928693, 15050928695, v1927, v1927⟩,
  ⟨15051737644, 15051737646, v1944, v1944⟩,
  ⟨15053064435, 15053064437, v1971, v1971⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111, 112, 112]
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

def raw : List (Nat × Nat) := [(14957236999,14957237001),
  (14958569947,14958569949),
  (14958996546,14958996548),
  (14959957769,14959957771),
  (14960451333,14960451335),
  (14961695419,14961695421),
  (14963061664,14963061666),
  (14963905747,14963905749),
  (14964168977,14964168979),
  (14965250020,14965250022),
  (14965885874,14965885876),
  (14966773555,14966773557),
  (14967496166,14967496168),
  (14968163638,14968163640),
  (14969382710,14969382712),
  (14970316273,14970316275),
  (14971300364,14971300366),
  (14972330673,14972330675),
  (14972783068,14972783070),
  (14973474801,14973474803),
  (14974498623,14974498625),
  (14975764240,14975764242),
  (14976274585,14976274587),
  (14977028244,14977028246),
  (14977407645,14977407647),
  (14978653606,14978653608),
  (14979320578,14979320580),
  (14980873734,14980873736),
  (14981360491,14981360493),
  (14982435487,14982435489),
  (14983557892,14983557894),
  (14983955853,14983955855),
  (14984359456,14984359458),
  (14985341267,14985341269),
  (14986432809,14986432811),
  (14987124490,14987124492),
  (14988277670,14988277672),
  (14988853001,14988853003),
  (14989874240,14989874242),
  (14990803666,14990803668),
  (14991627191,14991627193),
  (14992642526,14992642528),
  (14993413707,14993413709),
  (14994205620,14994205622),
  (14994923371,14994923373),
  (14995704979,14995704981),
  (14996669126,14996669128),
  (14997291207,14997291209),
  (14997657321,14997657323),
  (14999939110,14999939112),
  (15000289729,15000289731),
  (15001084899,15001084901),
  (15001911887,15001911889),
  (15002414858,15002414860),
  (15003602804,15003602806),
  (15004268209,15004268211),
  (15005097888,15005097890),
  (15006145152,15006145154),
  (15006602179,15006602181),
  (15007739445,15007739447),
  (15008444321,15008444323),
  (15009638571,15009638573),
  (15010276998,15010277000),
  (15011677752,15011677754),
  (15012012229,15012012231),
  (15013186594,15013186596),
  (15013646347,15013646349),
  (15014382065,15014382067),
  (15014855930,15014855932),
  (15016204411,15016204413),
  (15017234429,15017234431),
  (15017853402,15017853404),
  (15019091756,15019091758),
  (15020015181,15020015183),
  (15020604018,15020604020),
  (15021375127,15021375129),
  (15022058486,15022058488),
  (15023117275,15023117277),
  (15024172245,15024172247),
  (15024897047,15024897049),
  (15025323729,15025323731),
  (15026072129,15026072131),
  (15027236689,15027236691),
  (15028287428,15028287430),
  (15029466455,15029466457),
  (15030490198,15030490200),
  (15030606185,15030606187),
  (15031493122,15031493124),
  (15032557962,15032557964),
  (15033350979,15033350981),
  (15033638549,15033638551),
  (15035118048,15035118050),
  (15035474450,15035474452),
  (15037185917,15037185919),
  (15037557533,15037557535),
  (15038605466,15038605468),
  (15038997026,15038997028),
  (15040346865,15040346867),
  (15041386903,15041386905),
  (15041851683,15041851685),
  (15042494502,15042494504),
  (15043494784,15043494786),
  (15044307294,15044307296),
  (15044828109,15044828111),
  (15045839105,15045839107),
  (15047170783,15047170785),
  (15048231654,15048231656),
  (15048860230,15048860232),
  (15049636611,15049636613),
  (15050509300,15050509302),
  (15050928693,15050928695),
  (15051737644,15051737646),
  (15053064435,15053064437)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G14264.ClosedWindow
