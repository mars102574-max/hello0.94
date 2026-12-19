import Psi094.EM.G14724.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G14724.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G14724.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G14724 Generated.Psi094.EM.G14724.Core Generated.Psi094.EM.G14724.Phase3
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


def anc := _root_.Psi094.Tail.anchor 13 8
open Generated.Psi094.EM.G14724.Stencil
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
  ⟨15439293976, 15439293978, v15, v15⟩,
  ⟨15439847096, 15439847098, v26, v26⟩,
  ⟨15440560079, 15440560081, v41, v41⟩,
  ⟨15441355188, 15441355190, v57, v57⟩,
  ⟨15442476496, 15442476498, v80, v80⟩,
  ⟨15443266482, 15443266484, v96, v96⟩,
  ⟨15444096583, 15444096585, v113, v113⟩,
  ⟨15444576858, 15444576860, v123, v123⟩,
  ⟨15445950854, 15445950856, v151, v151⟩,
  ⟨15446937584, 15446937586, v171, v171⟩]
def setOfPairs1 : List Pair := [
  ⟨15447419157, 15447419159, v180, v180⟩,
  ⟨15448449874, 15448449876, v201, v201⟩,
  ⟨15449405980, 15449405982, v221, v221⟩,
  ⟨15450418245, 15450418247, v241, v241⟩,
  ⟨15451172800, 15451172802, v257, v257⟩,
  ⟨15451421749, 15451421751, v262, v262⟩,
  ⟨15452040084, 15452040086, v274, v274⟩,
  ⟨15453489314, 15453489316, v304, v304⟩,
  ⟨15453926558, 15453926560, v313, v313⟩,
  ⟨15455375083, 15455375085, v342, v342⟩]
def setOfPairs2 : List Pair := [
  ⟨15456333677, 15456333679, v362, v362⟩,
  ⟨15456938555, 15456938557, v374, v374⟩,
  ⟨15457964339, 15457964341, v395, v395⟩,
  ⟨15458547460, 15458547462, v407, v407⟩,
  ⟨15459302956, 15459302958, v422, v422⟩,
  ⟨15460152247, 15460152249, v439, v439⟩,
  ⟨15461130790, 15461130792, v459, v459⟩,
  ⟨15462050368, 15462050370, v478, v478⟩,
  ⟨15462589270, 15462589272, v489, v489⟩,
  ⟨15463562201, 15463562203, v509, v509⟩]
def setOfPairs3 : List Pair := [
  ⟨15464358427, 15464358429, v525, v525⟩,
  ⟨15465003784, 15465003786, v538, v538⟩,
  ⟨15466730343, 15466730345, v573, v573⟩,
  ⟨15467531879, 15467531881, v590, v590⟩,
  ⟨15467889810, 15467889812, v597, v597⟩,
  ⟨15468632142, 15468632144, v612, v612⟩,
  ⟨15469856870, 15469856872, v637, v637⟩,
  ⟨15470085430, 15470085432, v642, v642⟩,
  ⟨15471296823, 15471296825, v666, v666⟩,
  ⟨15471760003, 15471760005, v676, v676⟩]
def setOfPairs4 : List Pair := [
  ⟨15472684565, 15472684567, v694, v694⟩,
  ⟨15474039535, 15474039537, v722, v722⟩,
  ⟨15475071373, 15475071375, v743, v743⟩,
  ⟨15475498462, 15475498464, v752, v752⟩,
  ⟨15476609583, 15476609585, v774, v774⟩,
  ⟨15476956138, 15476956140, v781, v781⟩,
  ⟨15478311588, 15478311590, v809, v809⟩,
  ⟨15478935178, 15478935180, v822, v822⟩,
  ⟨15479995672, 15479995674, v843, v843⟩,
  ⟨15480550077, 15480550079, v854, v854⟩]
def setOfPairs5 : List Pair := [
  ⟨15481289577, 15481289579, v869, v869⟩,
  ⟨15481902446, 15481902448, v882, v882⟩,
  ⟨15482962045, 15482962047, v904, v904⟩,
  ⟨15484154760, 15484154762, v928, v928⟩,
  ⟨15485127148, 15485127150, v948, v948⟩,
  ⟨15485847462, 15485847464, v962, v962⟩,
  ⟨15487078203, 15487078205, v987, v987⟩,
  ⟨15487503897, 15487503899, v996, v996⟩,
  ⟨15488062582, 15488062584, v1007, v1007⟩,
  ⟨15489006306, 15489006308, v1026, v1026⟩]
def setOfPairs6 : List Pair := [
  ⟨15489494219, 15489494221, v1036, v1036⟩,
  ⟨15491015316, 15491015318, v1067, v1067⟩,
  ⟨15491680027, 15491680029, v1081, v1081⟩,
  ⟨15492323068, 15492323070, v1094, v1094⟩,
  ⟨15493183765, 15493183767, v1111, v1111⟩,
  ⟨15494505998, 15494506000, v1138, v1138⟩,
  ⟨15495294518, 15495294520, v1154, v1154⟩,
  ⟨15495674332, 15495674334, v1162, v1162⟩,
  ⟨15497124998, 15497125000, v1192, v1192⟩,
  ⟨15497768160, 15497768162, v1205, v1205⟩]
def setOfPairs7 : List Pair := [
  ⟨15498287865, 15498287867, v1215, v1215⟩,
  ⟨15499406261, 15499406263, v1238, v1238⟩,
  ⟨15499949659, 15499949661, v1249, v1249⟩,
  ⟨15500818840, 15500818842, v1267, v1267⟩,
  ⟨15501202979, 15501202981, v1275, v1275⟩,
  ⟨15502881852, 15502881854, v1309, v1309⟩,
  ⟨15503942548, 15503942550, v1330, v1330⟩,
  ⟨15504889168, 15504889170, v1350, v1350⟩,
  ⟨15505206336, 15505206338, v1356, v1356⟩,
  ⟨15505888317, 15505888319, v1370, v1370⟩]
def setOfPairs8 : List Pair := [
  ⟨15506891117, 15506891119, v1390, v1390⟩,
  ⟨15507932783, 15507932785, v1412, v1412⟩,
  ⟨15508575883, 15508575885, v1425, v1425⟩,
  ⟨15509297538, 15509297540, v1439, v1439⟩,
  ⟨15510188286, 15510188288, v1457, v1457⟩,
  ⟨15511239654, 15511239656, v1479, v1479⟩,
  ⟨15511874880, 15511874882, v1492, v1492⟩,
  ⟨15512782337, 15512782339, v1510, v1510⟩,
  ⟨15513823551, 15513823553, v1531, v1531⟩,
  ⟨15514807340, 15514807342, v1551, v1551⟩]
def setOfPairs9 : List Pair := [
  ⟨15515857512, 15515857514, v1573, v1573⟩,
  ⟨15516469307, 15516469309, v1585, v1585⟩,
  ⟨15516881701, 15516881703, v1594, v1594⟩,
  ⟨15517975056, 15517975058, v1616, v1616⟩,
  ⟨15518571942, 15518571944, v1628, v1628⟩,
  ⟨15519210525, 15519210527, v1641, v1641⟩,
  ⟨15520577578, 15520577580, v1669, v1669⟩,
  ⟨15521252384, 15521252386, v1683, v1683⟩,
  ⟨15522565403, 15522565405, v1709, v1709⟩,
  ⟨15523060019, 15523060021, v1719, v1719⟩]
def setOfPairs10 : List Pair := [
  ⟨15524229395, 15524229397, v1743, v1743⟩,
  ⟨15524844343, 15524844345, v1756, v1756⟩,
  ⟨15525499018, 15525499020, v1769, v1769⟩,
  ⟨15526161602, 15526161604, v1782, v1782⟩,
  ⟨15527702051, 15527702053, v1814, v1814⟩,
  ⟨15528295071, 15528295073, v1826, v1826⟩,
  ⟨15528675314, 15528675316, v1834, v1834⟩,
  ⟨15529688391, 15529688393, v1854, v1854⟩,
  ⟨15530169229, 15530169231, v1864, v1864⟩,
  ⟨15531624976, 15531624978, v1894, v1894⟩]
def setOfPairs11 : List Pair := [
  ⟨15532799275, 15532799277, v1917, v1917⟩,
  ⟨15533500702, 15533500704, v1932, v1932⟩,
  ⟨15534146808, 15534146810, v1945, v1945⟩,
  ⟨15535129516, 15535129518, v1965, v1965⟩]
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

def raw : List (Nat × Nat) := [(15439293976,15439293978),
  (15439847096,15439847098),
  (15440560079,15440560081),
  (15441355188,15441355190),
  (15442476496,15442476498),
  (15443266482,15443266484),
  (15444096583,15444096585),
  (15444576858,15444576860),
  (15445950854,15445950856),
  (15446937584,15446937586),
  (15447419157,15447419159),
  (15448449874,15448449876),
  (15449405980,15449405982),
  (15450418245,15450418247),
  (15451172800,15451172802),
  (15451421749,15451421751),
  (15452040084,15452040086),
  (15453489314,15453489316),
  (15453926558,15453926560),
  (15455375083,15455375085),
  (15456333677,15456333679),
  (15456938555,15456938557),
  (15457964339,15457964341),
  (15458547460,15458547462),
  (15459302956,15459302958),
  (15460152247,15460152249),
  (15461130790,15461130792),
  (15462050368,15462050370),
  (15462589270,15462589272),
  (15463562201,15463562203),
  (15464358427,15464358429),
  (15465003784,15465003786),
  (15466730343,15466730345),
  (15467531879,15467531881),
  (15467889810,15467889812),
  (15468632142,15468632144),
  (15469856870,15469856872),
  (15470085430,15470085432),
  (15471296823,15471296825),
  (15471760003,15471760005),
  (15472684565,15472684567),
  (15474039535,15474039537),
  (15475071373,15475071375),
  (15475498462,15475498464),
  (15476609583,15476609585),
  (15476956138,15476956140),
  (15478311588,15478311590),
  (15478935178,15478935180),
  (15479995672,15479995674),
  (15480550077,15480550079),
  (15481289577,15481289579),
  (15481902446,15481902448),
  (15482962045,15482962047),
  (15484154760,15484154762),
  (15485127148,15485127150),
  (15485847462,15485847464),
  (15487078203,15487078205),
  (15487503897,15487503899),
  (15488062582,15488062584),
  (15489006306,15489006308),
  (15489494219,15489494221),
  (15491015316,15491015318),
  (15491680027,15491680029),
  (15492323068,15492323070),
  (15493183765,15493183767),
  (15494505998,15494506000),
  (15495294518,15495294520),
  (15495674332,15495674334),
  (15497124998,15497125000),
  (15497768160,15497768162),
  (15498287865,15498287867),
  (15499406261,15499406263),
  (15499949659,15499949661),
  (15500818840,15500818842),
  (15501202979,15501202981),
  (15502881852,15502881854),
  (15503942548,15503942550),
  (15504889168,15504889170),
  (15505206336,15505206338),
  (15505888317,15505888319),
  (15506891117,15506891119),
  (15507932783,15507932785),
  (15508575883,15508575885),
  (15509297538,15509297540),
  (15510188286,15510188288),
  (15511239654,15511239656),
  (15511874880,15511874882),
  (15512782337,15512782339),
  (15513823551,15513823553),
  (15514807340,15514807342),
  (15515857512,15515857514),
  (15516469307,15516469309),
  (15516881701,15516881703),
  (15517975056,15517975058),
  (15518571942,15518571944),
  (15519210525,15519210527),
  (15520577578,15520577580),
  (15521252384,15521252386),
  (15522565403,15522565405),
  (15523060019,15523060021),
  (15524229395,15524229397),
  (15524844343,15524844345),
  (15525499018,15525499020),
  (15526161602,15526161604),
  (15527702051,15527702053),
  (15528295071,15528295073),
  (15528675314,15528675316),
  (15529688391,15529688393),
  (15530169229,15530169231),
  (15531624976,15531624978),
  (15532799275,15532799277),
  (15533500702,15533500704),
  (15534146808,15534146810),
  (15535129516,15535129518)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G14724.ClosedWindow
