import Psi094.EM.G15368.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G15368.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G15368.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G15368 Generated.Psi094.EM.G15368.Core Generated.Psi094.EM.G15368.Phase3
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


def anc := _root_.Psi094.Tail.anchor 10 10
open Generated.Psi094.EM.G15368.Stencil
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
  ⟨16115068921, 16115068923, v25, v25⟩,
  ⟨16115431401, 16115431403, v32, v32⟩,
  ⟨16116467154, 16116467156, v54, v54⟩,
  ⟨16117258081, 16117258083, v70, v70⟩,
  ⟨16117975670, 16117975672, v84, v84⟩,
  ⟨16118663820, 16118663822, v98, v98⟩,
  ⟨16119162087, 16119162089, v108, v108⟩,
  ⟨16121164050, 16121164052, v149, v149⟩,
  ⟨16121698743, 16121698745, v160, v160⟩,
  ⟨16122559465, 16122559467, v177, v177⟩]
def setOfPairs1 : List Pair := [
  ⟨16123232647, 16123232649, v191, v191⟩,
  ⟨16124060406, 16124060408, v208, v208⟩,
  ⟨16124699959, 16124699961, v221, v221⟩,
  ⟨16125567461, 16125567463, v239, v239⟩,
  ⟨16126806641, 16126806643, v264, v264⟩,
  ⟨16127336768, 16127336770, v275, v275⟩,
  ⟨16127923182, 16127923184, v287, v287⟩,
  ⟨16128923887, 16128923889, v307, v307⟩,
  ⟨16129920994, 16129920996, v327, v327⟩,
  ⟨16130712791, 16130712793, v343, v343⟩]
def setOfPairs2 : List Pair := [
  ⟨16131931034, 16131931036, v368, v368⟩,
  ⟨16132368501, 16132368503, v377, v377⟩,
  ⟨16133763265, 16133763267, v405, v405⟩,
  ⟨16134482284, 16134482286, v420, v420⟩,
  ⟨16134977458, 16134977460, v430, v430⟩,
  ⟨16135394687, 16135394689, v439, v439⟩,
  ⟨16136365252, 16136365254, v458, v458⟩,
  ⟨16137421681, 16137421683, v480, v480⟩,
  ⟨16138270889, 16138270891, v497, v497⟩,
  ⟨16139140982, 16139140984, v515, v515⟩]
def setOfPairs3 : List Pair := [
  ⟨16140368360, 16140368362, v540, v540⟩,
  ⟨16140976806, 16140976808, v552, v552⟩,
  ⟨16142065239, 16142065241, v574, v574⟩,
  ⟨16142537434, 16142537436, v584, v584⟩,
  ⟨16143255371, 16143255373, v599, v599⟩,
  ⟨16144414383, 16144414385, v622, v622⟩,
  ⟨16145153522, 16145153524, v637, v637⟩,
  ⟨16146043186, 16146043188, v655, v655⟩,
  ⟨16146654462, 16146654464, v668, v668⟩,
  ⟨16147544453, 16147544455, v686, v686⟩]
def setOfPairs4 : List Pair := [
  ⟨16148044507, 16148044509, v696, v696⟩,
  ⟨16149143726, 16149143728, v718, v718⟩,
  ⟨16150856091, 16150856093, v753, v753⟩,
  ⟨16151261260, 16151261262, v761, v761⟩,
  ⟨16152090638, 16152090640, v778, v778⟩,
  ⟨16152530918, 16152530920, v787, v787⟩,
  ⟨16153664087, 16153664089, v810, v810⟩,
  ⟨16154372610, 16154372612, v825, v825⟩,
  ⟨16155145078, 16155145080, v840, v840⟩,
  ⟨16155690849, 16155690851, v852, v852⟩]
def setOfPairs5 : List Pair := [
  ⟨16156829792, 16156829794, v875, v875⟩,
  ⟨16157909477, 16157909479, v897, v897⟩,
  ⟨16158664333, 16158664335, v912, v912⟩,
  ⟨16159695279, 16159695281, v933, v933⟩,
  ⟨16160224505, 16160224507, v944, v944⟩,
  ⟨16161111751, 16161111753, v962, v962⟩,
  ⟨16162316882, 16162316884, v986, v986⟩,
  ⟨16163206937, 16163206939, v1004, v1004⟩,
  ⟨16163406391, 16163406393, v1009, v1009⟩,
  ⟨16164805324, 16164805326, v1037, v1037⟩]
def setOfPairs6 : List Pair := [
  ⟨16165104302, 16165104304, v1043, v1043⟩,
  ⟨16165787307, 16165787309, v1057, v1057⟩,
  ⟨16166810442, 16166810444, v1078, v1078⟩,
  ⟨16167977307, 16167977309, v1102, v1102⟩,
  ⟨16168819086, 16168819088, v1119, v1119⟩,
  ⟨16170110666, 16170110668, v1145, v1145⟩,
  ⟨16170575400, 16170575402, v1154, v1154⟩,
  ⟨16171558629, 16171558631, v1174, v1174⟩,
  ⟨16172083392, 16172083394, v1185, v1185⟩,
  ⟨16172541407, 16172541409, v1194, v1194⟩]
def setOfPairs7 : List Pair := [
  ⟨16173749250, 16173749252, v1219, v1219⟩,
  ⟨16174750276, 16174750278, v1239, v1239⟩,
  ⟨16175676084, 16175676086, v1258, v1258⟩,
  ⟨16176213353, 16176213355, v1269, v1269⟩,
  ⟨16176644456, 16176644458, v1278, v1278⟩,
  ⟨16178446678, 16178446680, v1315, v1315⟩,
  ⟨16178879367, 16178879369, v1323, v1323⟩,
  ⟨16179725665, 16179725667, v1341, v1341⟩,
  ⟨16181004580, 16181004582, v1367, v1367⟩,
  ⟨16181431820, 16181431822, v1375, v1375⟩]
def setOfPairs8 : List Pair := [
  ⟨16182404335, 16182404337, v1395, v1395⟩,
  ⟨16183079603, 16183079605, v1409, v1409⟩,
  ⟨16183815504, 16183815506, v1424, v1424⟩,
  ⟨16184466091, 16184466093, v1437, v1437⟩,
  ⟨16185238341, 16185238343, v1453, v1453⟩,
  ⟨16186386229, 16186386231, v1476, v1476⟩,
  ⟨16187820724, 16187820726, v1505, v1505⟩,
  ⟨16188386105, 16188386107, v1517, v1517⟩,
  ⟨16189082207, 16189082209, v1531, v1531⟩,
  ⟨16189815333, 16189815335, v1546, v1546⟩]
def setOfPairs9 : List Pair := [
  ⟨16190646769, 16190646771, v1563, v1563⟩,
  ⟨16191710023, 16191710025, v1584, v1584⟩,
  ⟨16192394875, 16192394877, v1598, v1598⟩,
  ⟨16193232148, 16193232150, v1615, v1615⟩,
  ⟨16193769451, 16193769453, v1626, v1626⟩,
  ⟨16195114272, 16195114274, v1654, v1654⟩,
  ⟨16195526043, 16195526045, v1662, v1662⟩,
  ⟨16196266626, 16196266628, v1677, v1677⟩,
  ⟨16197435870, 16197435872, v1701, v1701⟩,
  ⟨16198877223, 16198877225, v1730, v1730⟩]
def setOfPairs10 : List Pair := [
  ⟨16199368178, 16199368180, v1740, v1740⟩,
  ⟨16200077237, 16200077239, v1755, v1755⟩,
  ⟨16200983718, 16200983720, v1773, v1773⟩,
  ⟨16201505379, 16201505381, v1784, v1784⟩,
  ⟨16202188466, 16202188468, v1798, v1798⟩,
  ⟨16203325438, 16203325440, v1821, v1821⟩,
  ⟨16203936543, 16203936545, v1833, v1833⟩,
  ⟨16205063863, 16205063865, v1856, v1856⟩,
  ⟨16205834497, 16205834499, v1872, v1872⟩,
  ⟨16206997082, 16206997084, v1895, v1895⟩]
def setOfPairs11 : List Pair := [
  ⟨16207615812, 16207615814, v1908, v1908⟩,
  ⟨16208764106, 16208764108, v1931, v1931⟩,
  ⟨16209180016, 16209180018, v1940, v1940⟩,
  ⟨16209843745, 16209843747, v1953, v1953⟩]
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

def raw : List (Nat × Nat) := [(16115068921,16115068923),
  (16115431401,16115431403),
  (16116467154,16116467156),
  (16117258081,16117258083),
  (16117975670,16117975672),
  (16118663820,16118663822),
  (16119162087,16119162089),
  (16121164050,16121164052),
  (16121698743,16121698745),
  (16122559465,16122559467),
  (16123232647,16123232649),
  (16124060406,16124060408),
  (16124699959,16124699961),
  (16125567461,16125567463),
  (16126806641,16126806643),
  (16127336768,16127336770),
  (16127923182,16127923184),
  (16128923887,16128923889),
  (16129920994,16129920996),
  (16130712791,16130712793),
  (16131931034,16131931036),
  (16132368501,16132368503),
  (16133763265,16133763267),
  (16134482284,16134482286),
  (16134977458,16134977460),
  (16135394687,16135394689),
  (16136365252,16136365254),
  (16137421681,16137421683),
  (16138270889,16138270891),
  (16139140982,16139140984),
  (16140368360,16140368362),
  (16140976806,16140976808),
  (16142065239,16142065241),
  (16142537434,16142537436),
  (16143255371,16143255373),
  (16144414383,16144414385),
  (16145153522,16145153524),
  (16146043186,16146043188),
  (16146654462,16146654464),
  (16147544453,16147544455),
  (16148044507,16148044509),
  (16149143726,16149143728),
  (16150856091,16150856093),
  (16151261260,16151261262),
  (16152090638,16152090640),
  (16152530918,16152530920),
  (16153664087,16153664089),
  (16154372610,16154372612),
  (16155145078,16155145080),
  (16155690849,16155690851),
  (16156829792,16156829794),
  (16157909477,16157909479),
  (16158664333,16158664335),
  (16159695279,16159695281),
  (16160224505,16160224507),
  (16161111751,16161111753),
  (16162316882,16162316884),
  (16163206937,16163206939),
  (16163406391,16163406393),
  (16164805324,16164805326),
  (16165104302,16165104304),
  (16165787307,16165787309),
  (16166810442,16166810444),
  (16167977307,16167977309),
  (16168819086,16168819088),
  (16170110666,16170110668),
  (16170575400,16170575402),
  (16171558629,16171558631),
  (16172083392,16172083394),
  (16172541407,16172541409),
  (16173749250,16173749252),
  (16174750276,16174750278),
  (16175676084,16175676086),
  (16176213353,16176213355),
  (16176644456,16176644458),
  (16178446678,16178446680),
  (16178879367,16178879369),
  (16179725665,16179725667),
  (16181004580,16181004582),
  (16181431820,16181431822),
  (16182404335,16182404337),
  (16183079603,16183079605),
  (16183815504,16183815506),
  (16184466091,16184466093),
  (16185238341,16185238343),
  (16186386229,16186386231),
  (16187820724,16187820726),
  (16188386105,16188386107),
  (16189082207,16189082209),
  (16189815333,16189815335),
  (16190646769,16190646771),
  (16191710023,16191710025),
  (16192394875,16192394877),
  (16193232148,16193232150),
  (16193769451,16193769453),
  (16195114272,16195114274),
  (16195526043,16195526045),
  (16196266626,16196266628),
  (16197435870,16197435872),
  (16198877223,16198877225),
  (16199368178,16199368180),
  (16200077237,16200077239),
  (16200983718,16200983720),
  (16201505379,16201505381),
  (16202188466,16202188468),
  (16203325438,16203325440),
  (16203936543,16203936545),
  (16205063863,16205063865),
  (16205834497,16205834499),
  (16206997082,16206997084),
  (16207615812,16207615814),
  (16208764106,16208764108),
  (16209180016,16209180018),
  (16209843745,16209843747)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G15368.ClosedWindow
