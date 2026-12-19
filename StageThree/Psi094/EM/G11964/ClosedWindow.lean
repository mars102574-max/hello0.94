import Psi094.EM.G11964.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G11964.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G11964.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G11964 Generated.Psi094.EM.G11964.Core Generated.Psi094.EM.G11964.Phase3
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


def anc := _root_.Psi094.Tail.anchor 14 7
open Generated.Psi094.EM.G11964.Stencil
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
  ⟨12546153993, 12546153995, v34, v34⟩,
  ⟨12547248756, 12547248758, v56, v56⟩,
  ⟨12548493399, 12548493401, v82, v82⟩,
  ⟨12549166823, 12549166825, v95, v95⟩,
  ⟨12549399903, 12549399905, v100, v100⟩,
  ⟨12550240884, 12550240886, v117, v117⟩,
  ⟨12551663155, 12551663157, v146, v146⟩,
  ⟨12552335722, 12552335724, v160, v160⟩,
  ⟨12553170087, 12553170089, v177, v177⟩,
  ⟨12553914172, 12553914174, v192, v192⟩]
def setOfPairs1 : List Pair := [
  ⟨12554515535, 12554515537, v204, v204⟩,
  ⟨12555917710, 12555917712, v233, v233⟩,
  ⟨12556435949, 12556435951, v243, v243⟩,
  ⟨12557766444, 12557766446, v270, v270⟩,
  ⟨12558607532, 12558607534, v287, v287⟩,
  ⟨12559653870, 12559653872, v309, v309⟩,
  ⟨12560377190, 12560377192, v323, v323⟩,
  ⟨12560798879, 12560798881, v332, v332⟩,
  ⟨12561877889, 12561877891, v354, v354⟩,
  ⟨12562381909, 12562381911, v364, v364⟩]
def setOfPairs2 : List Pair := [
  ⟨12563323845, 12563323847, v383, v383⟩,
  ⟨12564530312, 12564530314, v408, v408⟩,
  ⟨12565567683, 12565567685, v429, v429⟩,
  ⟨12566326943, 12566326945, v444, v444⟩,
  ⟨12567171002, 12567171004, v462, v462⟩,
  ⟨12568160352, 12568160354, v482, v482⟩,
  ⟨12569063024, 12569063026, v500, v500⟩,
  ⟨12569664307, 12569664309, v512, v512⟩,
  ⟨12570526108, 12570526110, v530, v530⟩,
  ⟨12571712198, 12571712200, v554, v554⟩]
def setOfPairs3 : List Pair := [
  ⟨12572413737, 12572413739, v568, v568⟩,
  ⟨12572897443, 12572897445, v578, v578⟩,
  ⟨12573995309, 12573995311, v600, v600⟩,
  ⟨12574334125, 12574334127, v607, v607⟩,
  ⟨12576406947, 12576406949, v649, v649⟩,
  ⟨12577178419, 12577178421, v665, v665⟩,
  ⟨12577542551, 12577542553, v673, v673⟩,
  ⟨12578619794, 12578619796, v695, v695⟩,
  ⟨12579517489, 12579517491, v713, v713⟩,
  ⟨12579880389, 12579880391, v720, v720⟩]
def setOfPairs4 : List Pair := [
  ⟨12580931818, 12580931820, v742, v742⟩,
  ⟨12581862384, 12581862386, v760, v760⟩,
  ⟨12582938388, 12582938390, v782, v782⟩,
  ⟨12583250710, 12583250712, v789, v789⟩,
  ⟨12584872096, 12584872098, v822, v822⟩,
  ⟨12585480150, 12585480152, v834, v834⟩,
  ⟨12586386278, 12586386280, v853, v853⟩,
  ⟨12587088310, 12587088312, v867, v867⟩,
  ⟨12588258907, 12588258909, v891, v891⟩,
  ⟨12589378606, 12589378608, v913, v913⟩]
def setOfPairs5 : List Pair := [
  ⟨12589850494, 12589850496, v923, v923⟩,
  ⟨12590524106, 12590524108, v937, v937⟩,
  ⟨12591086135, 12591086137, v948, v948⟩,
  ⟨12592261135, 12592261137, v972, v972⟩,
  ⟨12593132897, 12593132899, v990, v990⟩,
  ⟨12594014911, 12594014913, v1008, v1008⟩,
  ⟨12595569007, 12595569009, v1039, v1039⟩,
  ⟨12596038382, 12596038384, v1049, v1049⟩,
  ⟨12597106596, 12597106598, v1071, v1071⟩,
  ⟨12597587027, 12597587029, v1080, v1080⟩]
def setOfPairs6 : List Pair := [
  ⟨12598376441, 12598376443, v1096, v1096⟩,
  ⟨12599178461, 12599178463, v1113, v1113⟩,
  ⟨12600419204, 12600419206, v1138, v1138⟩,
  ⟨12601021365, 12601021367, v1150, v1150⟩,
  ⟨12602132015, 12602132017, v1173, v1173⟩,
  ⟨12602547753, 12602547755, v1181, v1181⟩,
  ⟨12603526570, 12603526572, v1201, v1201⟩,
  ⟨12604740115, 12604740117, v1226, v1226⟩,
  ⟨12605759252, 12605759254, v1247, v1247⟩,
  ⟨12606740944, 12606740946, v1267, v1267⟩]
def setOfPairs7 : List Pair := [
  ⟨12607393193, 12607393195, v1280, v1280⟩,
  ⟨12607904138, 12607904140, v1290, v1290⟩,
  ⟨12609226549, 12609226551, v1317, v1317⟩,
  ⟨12609798218, 12609798220, v1329, v1329⟩,
  ⟨12610375220, 12610375222, v1341, v1341⟩,
  ⟨12611022050, 12611022052, v1354, v1354⟩,
  ⟨12612585016, 12612585018, v1386, v1386⟩,
  ⟨12613701944, 12613701946, v1408, v1408⟩,
  ⟨12614378682, 12614378684, v1422, v1422⟩,
  ⟨12615149317, 12615149319, v1438, v1438⟩]
def setOfPairs8 : List Pair := [
  ⟨12615983469, 12615983471, v1455, v1455⟩,
  ⟨12616776553, 12616776555, v1471, v1471⟩,
  ⟨12617825450, 12617825452, v1492, v1492⟩,
  ⟨12618771564, 12618771566, v1511, v1511⟩,
  ⟨12619172269, 12619172271, v1520, v1520⟩,
  ⟨12620402713, 12620402715, v1545, v1545⟩,
  ⟨12621031038, 12621031040, v1557, v1557⟩,
  ⟨12621528116, 12621528118, v1567, v1567⟩,
  ⟨12623228734, 12623228736, v1602, v1602⟩,
  ⟨12623651044, 12623651046, v1611, v1611⟩]
def setOfPairs9 : List Pair := [
  ⟨12625154757, 12625154759, v1641, v1641⟩,
  ⟨12625878049, 12625878051, v1656, v1656⟩,
  ⟨12626635346, 12626635348, v1671, v1671⟩,
  ⟨12627121754, 12627121756, v1681, v1681⟩,
  ⟨12627850612, 12627850614, v1696, v1696⟩,
  ⟨12628794944, 12628794946, v1715, v1715⟩,
  ⟨12629910208, 12629910210, v1738, v1738⟩,
  ⟨12630884452, 12630884454, v1758, v1758⟩,
  ⟨12631304411, 12631304413, v1766, v1766⟩,
  ⟨12632626350, 12632626352, v1793, v1793⟩]
def setOfPairs10 : List Pair := [
  ⟨12633750159, 12633750161, v1816, v1816⟩,
  ⟨12634442964, 12634442966, v1830, v1830⟩,
  ⟨12634840534, 12634840536, v1838, v1838⟩,
  ⟨12636211188, 12636211190, v1866, v1866⟩,
  ⟨12637081568, 12637081570, v1884, v1884⟩,
  ⟨12637882452, 12637882454, v1900, v1900⟩,
  ⟨12638409278, 12638409280, v1911, v1911⟩,
  ⟨12639432053, 12639432055, v1932, v1932⟩,
  ⟨12639884035, 12639884037, v1941, v1941⟩,
  ⟨12640873351, 12640873353, v1961, v1961⟩]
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

def raw : List (Nat × Nat) := [(12546153993,12546153995),
  (12547248756,12547248758),
  (12548493399,12548493401),
  (12549166823,12549166825),
  (12549399903,12549399905),
  (12550240884,12550240886),
  (12551663155,12551663157),
  (12552335722,12552335724),
  (12553170087,12553170089),
  (12553914172,12553914174),
  (12554515535,12554515537),
  (12555917710,12555917712),
  (12556435949,12556435951),
  (12557766444,12557766446),
  (12558607532,12558607534),
  (12559653870,12559653872),
  (12560377190,12560377192),
  (12560798879,12560798881),
  (12561877889,12561877891),
  (12562381909,12562381911),
  (12563323845,12563323847),
  (12564530312,12564530314),
  (12565567683,12565567685),
  (12566326943,12566326945),
  (12567171002,12567171004),
  (12568160352,12568160354),
  (12569063024,12569063026),
  (12569664307,12569664309),
  (12570526108,12570526110),
  (12571712198,12571712200),
  (12572413737,12572413739),
  (12572897443,12572897445),
  (12573995309,12573995311),
  (12574334125,12574334127),
  (12576406947,12576406949),
  (12577178419,12577178421),
  (12577542551,12577542553),
  (12578619794,12578619796),
  (12579517489,12579517491),
  (12579880389,12579880391),
  (12580931818,12580931820),
  (12581862384,12581862386),
  (12582938388,12582938390),
  (12583250710,12583250712),
  (12584872096,12584872098),
  (12585480150,12585480152),
  (12586386278,12586386280),
  (12587088310,12587088312),
  (12588258907,12588258909),
  (12589378606,12589378608),
  (12589850494,12589850496),
  (12590524106,12590524108),
  (12591086135,12591086137),
  (12592261135,12592261137),
  (12593132897,12593132899),
  (12594014911,12594014913),
  (12595569007,12595569009),
  (12596038382,12596038384),
  (12597106596,12597106598),
  (12597587027,12597587029),
  (12598376441,12598376443),
  (12599178461,12599178463),
  (12600419204,12600419206),
  (12601021365,12601021367),
  (12602132015,12602132017),
  (12602547753,12602547755),
  (12603526570,12603526572),
  (12604740115,12604740117),
  (12605759252,12605759254),
  (12606740944,12606740946),
  (12607393193,12607393195),
  (12607904138,12607904140),
  (12609226549,12609226551),
  (12609798218,12609798220),
  (12610375220,12610375222),
  (12611022050,12611022052),
  (12612585016,12612585018),
  (12613701944,12613701946),
  (12614378682,12614378684),
  (12615149317,12615149319),
  (12615983469,12615983471),
  (12616776553,12616776555),
  (12617825450,12617825452),
  (12618771564,12618771566),
  (12619172269,12619172271),
  (12620402713,12620402715),
  (12621031038,12621031040),
  (12621528116,12621528118),
  (12623228734,12623228736),
  (12623651044,12623651046),
  (12625154757,12625154759),
  (12625878049,12625878051),
  (12626635346,12626635348),
  (12627121754,12627121756),
  (12627850612,12627850614),
  (12628794944,12628794946),
  (12629910208,12629910210),
  (12630884452,12630884454),
  (12631304411,12631304413),
  (12632626350,12632626352),
  (12633750159,12633750161),
  (12634442964,12634442966),
  (12634840534,12634840536),
  (12636211188,12636211190),
  (12637081568,12637081570),
  (12637882452,12637882454),
  (12638409278,12638409280),
  (12639432053,12639432055),
  (12639884035,12639884037),
  (12640873351,12640873353)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G11964.ClosedWindow
