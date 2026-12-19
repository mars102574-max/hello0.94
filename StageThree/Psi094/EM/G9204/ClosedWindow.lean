import Psi094.EM.G9204.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G9204.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G9204.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G9204 Generated.Psi094.EM.G9204.Core Generated.Psi094.EM.G9204.Phase3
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


def anc := _root_.Psi094.Tail.anchor 18 4
open Generated.Psi094.EM.G9204.Stencil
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
  ⟨9651565289, 9651565291, v23, v23⟩,
  ⟨9651891163, 9651891165, v30, v30⟩,
  ⟨9653364038, 9653364040, v60, v60⟩,
  ⟨9654079193, 9654079195, v75, v75⟩,
  ⟨9654438199, 9654438201, v82, v82⟩,
  ⟨9655833501, 9655833503, v110, v110⟩,
  ⟨9656840678, 9656840680, v131, v131⟩,
  ⟨9658301392, 9658301394, v160, v160⟩,
  ⟨9658664453, 9658664455, v168, v168⟩,
  ⟨9659354527, 9659354529, v182, v182⟩]
def setOfPairs1 : List Pair := [
  ⟨9660470439, 9660470441, v205, v205⟩,
  ⟨9661530459, 9661530461, v226, v226⟩,
  ⟨9662428416, 9662428418, v244, v244⟩,
  ⟨9663029510, 9663029512, v257, v257⟩,
  ⟨9664092175, 9664092177, v278, v278⟩,
  ⟨9664608770, 9664608772, v289, v289⟩,
  ⟨9665388125, 9665388127, v305, v305⟩,
  ⟨9666953283, 9666953285, v337, v337⟩,
  ⟨9667891778, 9667891780, v356, v356⟩,
  ⟨9668764250, 9668764252, v373, v373⟩]
def setOfPairs2 : List Pair := [
  ⟨9669968708, 9669968710, v398, v398⟩,
  ⟨9670339117, 9670339119, v405, v405⟩,
  ⟨9671265860, 9671265862, v424, v424⟩,
  ⟨9671928756, 9671928758, v438, v438⟩,
  ⟨9672671271, 9672671273, v453, v453⟩,
  ⟨9674343805, 9674343807, v487, v487⟩,
  ⟨9674818335, 9674818337, v497, v497⟩,
  ⟨9675485682, 9675485684, v510, v510⟩,
  ⟨9676785878, 9676785880, v537, v537⟩,
  ⟨9677893390, 9677893392, v559, v559⟩]
def setOfPairs3 : List Pair := [
  ⟨9678524990, 9678524992, v572, v572⟩,
  ⟨9679527048, 9679527050, v592, v592⟩,
  ⟨9680540237, 9680540239, v613, v613⟩,
  ⟨9681255328, 9681255330, v627, v627⟩,
  ⟨9682226109, 9682226111, v647, v647⟩,
  ⟨9682641382, 9682641384, v656, v656⟩,
  ⟨9683923447, 9683923449, v682, v682⟩,
  ⟨9684145320, 9684145322, v686, v686⟩,
  ⟨9685964764, 9685964766, v723, v723⟩,
  ⟨9687296139, 9687296141, v750, v750⟩]
def setOfPairs4 : List Pair := [
  ⟨9687660664, 9687660666, v758, v758⟩,
  ⟨9688422557, 9688422559, v773, v773⟩,
  ⟨9689328064, 9689328066, v792, v792⟩,
  ⟨9690067948, 9690067950, v807, v807⟩,
  ⟨9691399451, 9691399453, v834, v834⟩,
  ⟨9691990827, 9691990829, v846, v846⟩,
  ⟨9692648177, 9692648179, v859, v859⟩,
  ⟨9693793883, 9693793885, v883, v883⟩,
  ⟨9694850912, 9694850914, v904, v904⟩,
  ⟨9695524268, 9695524270, v918, v918⟩]
def setOfPairs5 : List Pair := [
  ⟨9696521676, 9696521678, v938, v938⟩,
  ⟨9698132270, 9698132272, v971, v971⟩,
  ⟨9698381276, 9698381278, v976, v976⟩,
  ⟨9699555784, 9699555786, v1000, v1000⟩,
  ⟨9700219570, 9700219572, v1013, v1013⟩,
  ⟨9700717710, 9700717712, v1023, v1023⟩,
  ⟨9701741803, 9701741805, v1044, v1044⟩,
  ⟨9702753588, 9702753590, v1065, v1065⟩,
  ⟨9703564208, 9703564210, v1081, v1081⟩,
  ⟨9705230688, 9705230690, v1115, v1115⟩]
def setOfPairs6 : List Pair := [
  ⟨9705483462, 9705483464, v1120, v1120⟩,
  ⟨9706763427, 9706763429, v1146, v1146⟩,
  ⟨9707635710, 9707635712, v1164, v1164⟩,
  ⟨9708254734, 9708254736, v1177, v1177⟩,
  ⟨9708974364, 9708974366, v1191, v1191⟩,
  ⟨9710298921, 9710298923, v1218, v1218⟩,
  ⟨9711293213, 9711293215, v1239, v1239⟩,
  ⟨9711735396, 9711735398, v1248, v1248⟩,
  ⟨9712510597, 9712510599, v1263, v1263⟩,
  ⟨9713251897, 9713251899, v1278, v1278⟩]
def setOfPairs7 : List Pair := [
  ⟨9714855895, 9714855897, v1311, v1311⟩,
  ⟨9716016085, 9716016087, v1335, v1335⟩,
  ⟨9716653993, 9716653995, v1348, v1348⟩,
  ⟨9717319086, 9717319088, v1361, v1361⟩,
  ⟨9718579734, 9718579736, v1387, v1387⟩,
  ⟨9719090158, 9719090160, v1397, v1397⟩,
  ⟨9719654973, 9719654975, v1409, v1409⟩,
  ⟨9720828972, 9720828974, v1433, v1433⟩,
  ⟨9721663746, 9721663748, v1450, v1450⟩,
  ⟨9722809918, 9722809920, v1473, v1473⟩]
def setOfPairs8 : List Pair := [
  ⟨9723725052, 9723725054, v1492, v1492⟩,
  ⟨9724848382, 9724848384, v1514, v1514⟩,
  ⟨9725528113, 9725528115, v1528, v1528⟩,
  ⟨9726124896, 9726124898, v1540, v1540⟩,
  ⟨9727807863, 9727807865, v1575, v1575⟩,
  ⟨9728277891, 9728277893, v1584, v1584⟩,
  ⟨9729061645, 9729061647, v1600, v1600⟩,
  ⟨9729779624, 9729779626, v1615, v1615⟩,
  ⟨9730720536, 9730720538, v1634, v1634⟩,
  ⟨9731591915, 9731591917, v1652, v1652⟩]
def setOfPairs9 : List Pair := [
  ⟨9732397400, 9732397402, v1668, v1668⟩,
  ⟨9733652389, 9733652391, v1693, v1693⟩,
  ⟨9735077815, 9735077817, v1722, v1722⟩,
  ⟨9735779100, 9735779102, v1737, v1737⟩,
  ⟨9736389037, 9736389039, v1749, v1749⟩,
  ⟨9736918852, 9736918854, v1760, v1760⟩,
  ⟨9738022099, 9738022101, v1782, v1782⟩,
  ⟨9738963572, 9738963574, v1802, v1802⟩,
  ⟨9739863513, 9739863515, v1820, v1820⟩,
  ⟨9740888011, 9740888013, v1841, v1841⟩]
def setOfPairs10 : List Pair := [
  ⟨9741521096, 9741521098, v1854, v1854⟩,
  ⟨9742394221, 9742394223, v1871, v1871⟩,
  ⟨9743840209, 9743840211, v1901, v1901⟩,
  ⟨9744438128, 9744438130, v1913, v1913⟩,
  ⟨9745546188, 9745546190, v1935, v1935⟩,
  ⟨9746508062, 9746508064, v1955, v1955⟩,
  ⟨9747105550, 9747105552, v1967, v1967⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106]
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

def raw : List (Nat × Nat) := [(9651565289,9651565291),
  (9651891163,9651891165),
  (9653364038,9653364040),
  (9654079193,9654079195),
  (9654438199,9654438201),
  (9655833501,9655833503),
  (9656840678,9656840680),
  (9658301392,9658301394),
  (9658664453,9658664455),
  (9659354527,9659354529),
  (9660470439,9660470441),
  (9661530459,9661530461),
  (9662428416,9662428418),
  (9663029510,9663029512),
  (9664092175,9664092177),
  (9664608770,9664608772),
  (9665388125,9665388127),
  (9666953283,9666953285),
  (9667891778,9667891780),
  (9668764250,9668764252),
  (9669968708,9669968710),
  (9670339117,9670339119),
  (9671265860,9671265862),
  (9671928756,9671928758),
  (9672671271,9672671273),
  (9674343805,9674343807),
  (9674818335,9674818337),
  (9675485682,9675485684),
  (9676785878,9676785880),
  (9677893390,9677893392),
  (9678524990,9678524992),
  (9679527048,9679527050),
  (9680540237,9680540239),
  (9681255328,9681255330),
  (9682226109,9682226111),
  (9682641382,9682641384),
  (9683923447,9683923449),
  (9684145320,9684145322),
  (9685964764,9685964766),
  (9687296139,9687296141),
  (9687660664,9687660666),
  (9688422557,9688422559),
  (9689328064,9689328066),
  (9690067948,9690067950),
  (9691399451,9691399453),
  (9691990827,9691990829),
  (9692648177,9692648179),
  (9693793883,9693793885),
  (9694850912,9694850914),
  (9695524268,9695524270),
  (9696521676,9696521678),
  (9698132270,9698132272),
  (9698381276,9698381278),
  (9699555784,9699555786),
  (9700219570,9700219572),
  (9700717710,9700717712),
  (9701741803,9701741805),
  (9702753588,9702753590),
  (9703564208,9703564210),
  (9705230688,9705230690),
  (9705483462,9705483464),
  (9706763427,9706763429),
  (9707635710,9707635712),
  (9708254734,9708254736),
  (9708974364,9708974366),
  (9710298921,9710298923),
  (9711293213,9711293215),
  (9711735396,9711735398),
  (9712510597,9712510599),
  (9713251897,9713251899),
  (9714855895,9714855897),
  (9716016085,9716016087),
  (9716653993,9716653995),
  (9717319086,9717319088),
  (9718579734,9718579736),
  (9719090158,9719090160),
  (9719654973,9719654975),
  (9720828972,9720828974),
  (9721663746,9721663748),
  (9722809918,9722809920),
  (9723725052,9723725054),
  (9724848382,9724848384),
  (9725528113,9725528115),
  (9726124896,9726124898),
  (9727807863,9727807865),
  (9728277891,9728277893),
  (9729061645,9729061647),
  (9729779624,9729779626),
  (9730720536,9730720538),
  (9731591915,9731591917),
  (9732397400,9732397402),
  (9733652389,9733652391),
  (9735077815,9735077817),
  (9735779100,9735779102),
  (9736389037,9736389039),
  (9736918852,9736918854),
  (9738022099,9738022101),
  (9738963572,9738963574),
  (9739863513,9739863515),
  (9740888011,9740888013),
  (9741521096,9741521098),
  (9742394221,9742394223),
  (9743840209,9743840211),
  (9744438128,9744438130),
  (9745546188,9745546190),
  (9746508062,9746508064),
  (9747105550,9747105552)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G9204.ClosedWindow
