import Psi094.EM.G12700.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G12700.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G12700.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G12700 Generated.Psi094.EM.G12700.Core Generated.Psi094.EM.G12700.Phase3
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


def anc := _root_.Psi094.Tail.anchor 11 9
open Generated.Psi094.EM.G12700.Stencil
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
  ⟨13317146970, 13317146972, v19, v19⟩,
  ⟨13317949891, 13317949893, v35, v35⟩,
  ⟨13318794280, 13318794282, v52, v52⟩,
  ⟨13319421593, 13319421595, v65, v65⟩,
  ⟨13320977281, 13320977283, v96, v96⟩,
  ⟨13321325260, 13321325262, v104, v104⟩,
  ⟨13322119484, 13322119486, v120, v120⟩,
  ⟨13322721111, 13322721113, v132, v132⟩,
  ⟨13323732810, 13323732812, v153, v153⟩,
  ⟨13324253636, 13324253638, v163, v163⟩]
def setOfPairs1 : List Pair := [
  ⟨13325519379, 13325519381, v189, v189⟩,
  ⟨13327041122, 13327041124, v220, v220⟩,
  ⟨13327546126, 13327546128, v230, v230⟩,
  ⟨13328119337, 13328119339, v242, v242⟩,
  ⟨13329316817, 13329316819, v266, v266⟩,
  ⟨13329897523, 13329897525, v278, v278⟩,
  ⟨13330738041, 13330738043, v295, v295⟩,
  ⟨13331534446, 13331534448, v311, v311⟩,
  ⟨13332647388, 13332647390, v334, v334⟩,
  ⟨13333135979, 13333135981, v344, v344⟩]
def setOfPairs2 : List Pair := [
  ⟨13334486368, 13334486370, v371, v371⟩,
  ⟨13334932089, 13334932091, v380, v380⟩,
  ⟨13335498687, 13335498689, v392, v392⟩,
  ⟨13337269810, 13337269812, v428, v428⟩,
  ⟨13338047169, 13338047171, v444, v444⟩,
  ⟨13338864319, 13338864321, v460, v460⟩,
  ⟨13339477257, 13339477259, v473, v473⟩,
  ⟨13340305473, 13340305475, v490, v490⟩,
  ⟨13341108611, 13341108613, v506, v506⟩,
  ⟨13341895634, 13341895636, v522, v522⟩]
def setOfPairs3 : List Pair := [
  ⟨13342572748, 13342572750, v536, v536⟩,
  ⟨13343638827, 13343638829, v558, v558⟩,
  ⟨13344597338, 13344597340, v577, v577⟩,
  ⟨13345914617, 13345914619, v604, v604⟩,
  ⟨13346499233, 13346499235, v616, v616⟩,
  ⟨13347399813, 13347399815, v634, v634⟩,
  ⟨13348135323, 13348135325, v649, v649⟩,
  ⟨13348703211, 13348703213, v661, v661⟩,
  ⟨13350091324, 13350091326, v689, v689⟩,
  ⟨13351006311, 13351006313, v707, v707⟩]
def setOfPairs4 : List Pair := [
  ⟨13351403481, 13351403483, v715, v715⟩,
  ⟨13352324525, 13352324527, v734, v734⟩,
  ⟨13352710483, 13352710485, v742, v742⟩,
  ⟨13354140733, 13354140735, v771, v771⟩,
  ⟨13355119479, 13355119481, v791, v791⟩,
  ⟨13356109332, 13356109334, v811, v811⟩,
  ⟨13357007619, 13357007621, v830, v830⟩,
  ⟨13358035156, 13358035158, v850, v850⟩,
  ⟨13358579225, 13358579227, v861, v861⟩,
  ⟨13359112317, 13359112319, v872, v872⟩]
def setOfPairs5 : List Pair := [
  ⟨13360208141, 13360208143, v895, v895⟩,
  ⟨13360579323, 13360579325, v902, v902⟩,
  ⟨13362119211, 13362119213, v934, v934⟩,
  ⟨13362776664, 13362776666, v947, v947⟩,
  ⟨13363522685, 13363522687, v962, v962⟩,
  ⟨13364677092, 13364677094, v986, v986⟩,
  ⟨13365661748, 13365661750, v1006, v1006⟩,
  ⟨13366064767, 13366064769, v1014, v1014⟩,
  ⟨13367467442, 13367467444, v1042, v1042⟩,
  ⟨13368399466, 13368399468, v1061, v1061⟩]
def setOfPairs6 : List Pair := [
  ⟨13368612673, 13368612675, v1066, v1066⟩,
  ⟨13369705811, 13369705813, v1088, v1088⟩,
  ⟨13370747794, 13370747796, v1109, v1109⟩,
  ⟨13371244430, 13371244432, v1119, v1119⟩,
  ⟨13371886057, 13371886059, v1132, v1132⟩,
  ⟨13372822979, 13372822981, v1151, v1151⟩,
  ⟨13374568140, 13374568142, v1187, v1187⟩,
  ⟨13375398814, 13375398816, v1204, v1204⟩,
  ⟨13375930641, 13375930643, v1215, v1215⟩,
  ⟨13376635810, 13376635812, v1229, v1229⟩]
def setOfPairs7 : List Pair := [
  ⟨13377328080, 13377328082, v1243, v1243⟩,
  ⟨13378495530, 13378495532, v1267, v1267⟩,
  ⟨13379278524, 13379278526, v1283, v1283⟩,
  ⟨13379837535, 13379837537, v1294, v1294⟩,
  ⟨13381133181, 13381133183, v1320, v1320⟩,
  ⟨13381651390, 13381651392, v1331, v1331⟩,
  ⟨13382477641, 13382477643, v1348, v1348⟩,
  ⟨13383878962, 13383878964, v1376, v1376⟩,
  ⟨13384267926, 13384267928, v1384, v1384⟩,
  ⟨13385560734, 13385560736, v1410, v1410⟩]
def setOfPairs8 : List Pair := [
  ⟨13386389696, 13386389698, v1427, v1427⟩,
  ⟨13387271604, 13387271606, v1445, v1445⟩,
  ⟨13388153707, 13388153709, v1463, v1463⟩,
  ⟨13388586912, 13388586914, v1472, v1472⟩,
  ⟨13389228027, 13389228029, v1485, v1485⟩,
  ⟨13390182072, 13390182074, v1504, v1504⟩,
  ⟨13391239474, 13391239476, v1526, v1526⟩,
  ⟨13392420771, 13392420773, v1550, v1550⟩,
  ⟨13393135787, 13393135789, v1565, v1565⟩,
  ⟨13394139697, 13394139699, v1585, v1585⟩]
def setOfPairs9 : List Pair := [
  ⟨13395188912, 13395188914, v1606, v1606⟩,
  ⟨13395900267, 13395900269, v1621, v1621⟩,
  ⟨13396153964, 13396153966, v1626, v1626⟩,
  ⟨13397345698, 13397345700, v1650, v1650⟩,
  ⟨13398522458, 13398522460, v1674, v1674⟩,
  ⟨13399228511, 13399228513, v1689, v1689⟩,
  ⟨13399826481, 13399826483, v1701, v1701⟩,
  ⟨13400612282, 13400612284, v1717, v1717⟩,
  ⟨13401459195, 13401459197, v1734, v1734⟩,
  ⟨13402530310, 13402530312, v1756, v1756⟩]
def setOfPairs10 : List Pair := [
  ⟨13404073628, 13404073630, v1787, v1787⟩,
  ⟨13404505131, 13404505133, v1796, v1796⟩,
  ⟨13405326478, 13405326480, v1813, v1813⟩,
  ⟨13406234735, 13406234737, v1831, v1831⟩,
  ⟨13406823063, 13406823065, v1843, v1843⟩,
  ⟨13407588380, 13407588382, v1859, v1859⟩,
  ⟨13408605380, 13408605382, v1879, v1879⟩,
  ⟨13409358163, 13409358165, v1895, v1895⟩,
  ⟨13409981502, 13409981504, v1907, v1907⟩,
  ⟨13411702003, 13411702005, v1942, v1942⟩]
def setOfPairs11 : List Pair := [
  ⟨13412185658, 13412185660, v1952, v1952⟩,
  ⟨13413279910, 13413279912, v1974, v1974⟩]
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

def raw : List (Nat × Nat) := [(13317146970,13317146972),
  (13317949891,13317949893),
  (13318794280,13318794282),
  (13319421593,13319421595),
  (13320977281,13320977283),
  (13321325260,13321325262),
  (13322119484,13322119486),
  (13322721111,13322721113),
  (13323732810,13323732812),
  (13324253636,13324253638),
  (13325519379,13325519381),
  (13327041122,13327041124),
  (13327546126,13327546128),
  (13328119337,13328119339),
  (13329316817,13329316819),
  (13329897523,13329897525),
  (13330738041,13330738043),
  (13331534446,13331534448),
  (13332647388,13332647390),
  (13333135979,13333135981),
  (13334486368,13334486370),
  (13334932089,13334932091),
  (13335498687,13335498689),
  (13337269810,13337269812),
  (13338047169,13338047171),
  (13338864319,13338864321),
  (13339477257,13339477259),
  (13340305473,13340305475),
  (13341108611,13341108613),
  (13341895634,13341895636),
  (13342572748,13342572750),
  (13343638827,13343638829),
  (13344597338,13344597340),
  (13345914617,13345914619),
  (13346499233,13346499235),
  (13347399813,13347399815),
  (13348135323,13348135325),
  (13348703211,13348703213),
  (13350091324,13350091326),
  (13351006311,13351006313),
  (13351403481,13351403483),
  (13352324525,13352324527),
  (13352710483,13352710485),
  (13354140733,13354140735),
  (13355119479,13355119481),
  (13356109332,13356109334),
  (13357007619,13357007621),
  (13358035156,13358035158),
  (13358579225,13358579227),
  (13359112317,13359112319),
  (13360208141,13360208143),
  (13360579323,13360579325),
  (13362119211,13362119213),
  (13362776664,13362776666),
  (13363522685,13363522687),
  (13364677092,13364677094),
  (13365661748,13365661750),
  (13366064767,13366064769),
  (13367467442,13367467444),
  (13368399466,13368399468),
  (13368612673,13368612675),
  (13369705811,13369705813),
  (13370747794,13370747796),
  (13371244430,13371244432),
  (13371886057,13371886059),
  (13372822979,13372822981),
  (13374568140,13374568142),
  (13375398814,13375398816),
  (13375930641,13375930643),
  (13376635810,13376635812),
  (13377328080,13377328082),
  (13378495530,13378495532),
  (13379278524,13379278526),
  (13379837535,13379837537),
  (13381133181,13381133183),
  (13381651390,13381651392),
  (13382477641,13382477643),
  (13383878962,13383878964),
  (13384267926,13384267928),
  (13385560734,13385560736),
  (13386389696,13386389698),
  (13387271604,13387271606),
  (13388153707,13388153709),
  (13388586912,13388586914),
  (13389228027,13389228029),
  (13390182072,13390182074),
  (13391239474,13391239476),
  (13392420771,13392420773),
  (13393135787,13393135789),
  (13394139697,13394139699),
  (13395188912,13395188914),
  (13395900267,13395900269),
  (13396153964,13396153966),
  (13397345698,13397345700),
  (13398522458,13398522460),
  (13399228511,13399228513),
  (13399826481,13399826483),
  (13400612282,13400612284),
  (13401459195,13401459197),
  (13402530310,13402530312),
  (13404073628,13404073630),
  (13404505131,13404505133),
  (13405326478,13405326480),
  (13406234735,13406234737),
  (13406823063,13406823065),
  (13407588380,13407588382),
  (13408605380,13408605382),
  (13409358163,13409358165),
  (13409981502,13409981504),
  (13411702003,13411702005),
  (13412185658,13412185660),
  (13413279910,13413279912)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G12700.ClosedWindow
