import Psi094.EM.G12792.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G12792.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G12792.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G12792 Generated.Psi094.EM.G12792.Core Generated.Psi094.EM.G12792.Phase3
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
open Generated.Psi094.EM.G12792.Stencil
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
  ⟨13413472512, 13413472514, v16, v16⟩,
  ⟨13414963930, 13414963932, v46, v46⟩,
  ⟨13415661987, 13415661989, v60, v60⟩,
  ⟨13416917834, 13416917836, v86, v86⟩,
  ⟨13417043688, 13417043690, v88, v88⟩,
  ⟨13417939231, 13417939233, v107, v107⟩,
  ⟨13418948354, 13418948356, v127, v127⟩,
  ⟨13419720119, 13419720121, v143, v143⟩,
  ⟨13420341599, 13420341601, v155, v155⟩,
  ⟨13421906132, 13421906134, v187, v187⟩]
def setOfPairs1 : List Pair := [
  ⟨13422916305, 13422916307, v208, v208⟩,
  ⟨13423599250, 13423599252, v222, v222⟩,
  ⟨13424304011, 13424304013, v236, v236⟩,
  ⟨13425302031, 13425302033, v256, v256⟩,
  ⟨13425720097, 13425720099, v265, v265⟩,
  ⟨13426430805, 13426430807, v279, v279⟩,
  ⟨13427741848, 13427741850, v306, v306⟩,
  ⟨13428729051, 13428729053, v326, v326⟩,
  ⟨13429255059, 13429255061, v337, v337⟩,
  ⟨13429999408, 13429999410, v352, v352⟩]
def setOfPairs2 : List Pair := [
  ⟨13431146325, 13431146327, v375, v375⟩,
  ⟨13432464987, 13432464989, v402, v402⟩,
  ⟨13432797064, 13432797066, v409, v409⟩,
  ⟨13433862273, 13433862275, v430, v430⟩,
  ⟨13434769604, 13434769606, v449, v449⟩,
  ⟨13435597132, 13435597134, v466, v466⟩,
  ⟨13436416277, 13436416279, v482, v482⟩,
  ⟨13437194965, 13437194967, v498, v498⟩,
  ⟨13437410655, 13437410657, v503, v503⟩,
  ⟨13438545205, 13438545207, v526, v526⟩]
def setOfPairs3 : List Pair := [
  ⟨13440061318, 13440061320, v557, v557⟩,
  ⟨13440754464, 13440754466, v571, v571⟩,
  ⟨13442043362, 13442043364, v597, v597⟩,
  ⟨13442478695, 13442478697, v606, v606⟩,
  ⟨13443027208, 13443027210, v617, v617⟩,
  ⟨13444241671, 13444241673, v642, v642⟩,
  ⟨13444869341, 13444869343, v654, v654⟩,
  ⟨13445965061, 13445965063, v677, v677⟩,
  ⟨13446605025, 13446605027, v690, v690⟩,
  ⟨13447371366, 13447371368, v705, v705⟩]
def setOfPairs4 : List Pair := [
  ⟨13448504427, 13448504429, v728, v728⟩,
  ⟨13448977057, 13448977059, v738, v738⟩,
  ⟨13450289643, 13450289645, v765, v765⟩,
  ⟨13450860307, 13450860309, v776, v776⟩,
  ⟨13452481079, 13452481081, v809, v809⟩,
  ⟨13453175400, 13453175402, v823, v823⟩,
  ⟨13453791905, 13453791907, v836, v836⟩,
  ⟨13453990059, 13453990061, v840, v840⟩,
  ⟨13455441286, 13455441288, v869, v869⟩,
  ⟨13455942673, 13455942675, v880, v880⟩]
def setOfPairs5 : List Pair := [
  ⟨13456830992, 13456830994, v898, v898⟩,
  ⟨13457869632, 13457869634, v919, v919⟩,
  ⟨13458731118, 13458731120, v936, v936⟩,
  ⟨13460013000, 13460013002, v962, v962⟩,
  ⟨13460778516, 13460778518, v978, v978⟩,
  ⟨13461427860, 13461427862, v991, v991⟩,
  ⟨13462224982, 13462224984, v1008, v1008⟩,
  ⟨13463096677, 13463096679, v1025, v1025⟩,
  ⟨13464153610, 13464153612, v1047, v1047⟩,
  ⟨13464934579, 13464934581, v1063, v1063⟩]
def setOfPairs6 : List Pair := [
  ⟨13465815516, 13465815518, v1081, v1081⟩,
  ⟨13466383256, 13466383258, v1092, v1092⟩,
  ⟨13467036138, 13467036140, v1105, v1105⟩,
  ⟨13467906639, 13467906641, v1123, v1123⟩,
  ⟨13469779557, 13469779559, v1161, v1161⟩,
  ⟨13470157956, 13470157958, v1169, v1169⟩,
  ⟨13471102105, 13471102107, v1188, v1188⟩,
  ⟨13471843194, 13471843196, v1203, v1203⟩,
  ⟨13472895473, 13472895475, v1225, v1225⟩,
  ⟨13473551692, 13473551694, v1238, v1238⟩]
def setOfPairs7 : List Pair := [
  ⟨13473949849, 13473949851, v1246, v1246⟩,
  ⟨13474941444, 13474941446, v1266, v1266⟩,
  ⟨13476149486, 13476149488, v1291, v1291⟩,
  ⟨13476939884, 13476939886, v1307, v1307⟩,
  ⟨13477846989, 13477846991, v1325, v1325⟩,
  ⟨13478679702, 13478679704, v1342, v1342⟩,
  ⟨13479580870, 13479580872, v1361, v1361⟩,
  ⟨13480597222, 13480597224, v1381, v1381⟩,
  ⟨13481375371, 13481375373, v1397, v1397⟩,
  ⟨13482376187, 13482376189, v1417, v1417⟩]
def setOfPairs8 : List Pair := [
  ⟨13483132634, 13483132636, v1433, v1433⟩,
  ⟨13483926596, 13483926598, v1449, v1449⟩,
  ⟨13484347856, 13484347858, v1458, v1458⟩,
  ⟨13485434396, 13485434398, v1480, v1480⟩,
  ⟨13486524462, 13486524464, v1502, v1502⟩,
  ⟨13486699904, 13486699906, v1505, v1505⟩,
  ⟨13488673562, 13488673564, v1546, v1546⟩,
  ⟨13489453356, 13489453358, v1561, v1561⟩,
  ⟨13490098511, 13490098513, v1575, v1575⟩,
  ⟨13491019730, 13491019732, v1593, v1593⟩]
def setOfPairs9 : List Pair := [
  ⟨13491310504, 13491310506, v1599, v1599⟩,
  ⟨13492263571, 13492263573, v1619, v1619⟩,
  ⟨13493789132, 13493789134, v1650, v1650⟩,
  ⟨13494031748, 13494031750, v1655, v1655⟩,
  ⟨13495138691, 13495138693, v1677, v1677⟩,
  ⟨13495497651, 13495497653, v1684, v1684⟩,
  ⟨13496959334, 13496959336, v1714, v1714⟩,
  ⟨13497669460, 13497669462, v1729, v1729⟩,
  ⟨13498553306, 13498553308, v1747, v1747⟩,
  ⟨13499811455, 13499811457, v1772, v1772⟩]
def setOfPairs10 : List Pair := [
  ⟨13500392424, 13500392426, v1784, v1784⟩,
  ⟨13501378772, 13501378774, v1804, v1804⟩,
  ⟨13502145437, 13502145439, v1820, v1820⟩,
  ⟨13502767210, 13502767212, v1832, v1832⟩,
  ⟨13503462842, 13503462844, v1846, v1846⟩,
  ⟨13504214118, 13504214120, v1862, v1862⟩,
  ⟨13505255108, 13505255110, v1883, v1883⟩,
  ⟨13506623814, 13506623816, v1911, v1911⟩,
  ⟨13507576341, 13507576343, v1930, v1930⟩,
  ⟨13507889549, 13507889551, v1937, v1937⟩]
def setOfPairs11 : List Pair := [
  ⟨13509236915, 13509236917, v1964, v1964⟩,
  ⟨13509769801, 13509769803, v1975, v1975⟩]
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

def raw : List (Nat × Nat) := [(13413472512,13413472514),
  (13414963930,13414963932),
  (13415661987,13415661989),
  (13416917834,13416917836),
  (13417043688,13417043690),
  (13417939231,13417939233),
  (13418948354,13418948356),
  (13419720119,13419720121),
  (13420341599,13420341601),
  (13421906132,13421906134),
  (13422916305,13422916307),
  (13423599250,13423599252),
  (13424304011,13424304013),
  (13425302031,13425302033),
  (13425720097,13425720099),
  (13426430805,13426430807),
  (13427741848,13427741850),
  (13428729051,13428729053),
  (13429255059,13429255061),
  (13429999408,13429999410),
  (13431146325,13431146327),
  (13432464987,13432464989),
  (13432797064,13432797066),
  (13433862273,13433862275),
  (13434769604,13434769606),
  (13435597132,13435597134),
  (13436416277,13436416279),
  (13437194965,13437194967),
  (13437410655,13437410657),
  (13438545205,13438545207),
  (13440061318,13440061320),
  (13440754464,13440754466),
  (13442043362,13442043364),
  (13442478695,13442478697),
  (13443027208,13443027210),
  (13444241671,13444241673),
  (13444869341,13444869343),
  (13445965061,13445965063),
  (13446605025,13446605027),
  (13447371366,13447371368),
  (13448504427,13448504429),
  (13448977057,13448977059),
  (13450289643,13450289645),
  (13450860307,13450860309),
  (13452481079,13452481081),
  (13453175400,13453175402),
  (13453791905,13453791907),
  (13453990059,13453990061),
  (13455441286,13455441288),
  (13455942673,13455942675),
  (13456830992,13456830994),
  (13457869632,13457869634),
  (13458731118,13458731120),
  (13460013000,13460013002),
  (13460778516,13460778518),
  (13461427860,13461427862),
  (13462224982,13462224984),
  (13463096677,13463096679),
  (13464153610,13464153612),
  (13464934579,13464934581),
  (13465815516,13465815518),
  (13466383256,13466383258),
  (13467036138,13467036140),
  (13467906639,13467906641),
  (13469779557,13469779559),
  (13470157956,13470157958),
  (13471102105,13471102107),
  (13471843194,13471843196),
  (13472895473,13472895475),
  (13473551692,13473551694),
  (13473949849,13473949851),
  (13474941444,13474941446),
  (13476149486,13476149488),
  (13476939884,13476939886),
  (13477846989,13477846991),
  (13478679702,13478679704),
  (13479580870,13479580872),
  (13480597222,13480597224),
  (13481375371,13481375373),
  (13482376187,13482376189),
  (13483132634,13483132636),
  (13483926596,13483926598),
  (13484347856,13484347858),
  (13485434396,13485434398),
  (13486524462,13486524464),
  (13486699904,13486699906),
  (13488673562,13488673564),
  (13489453356,13489453358),
  (13490098511,13490098513),
  (13491019730,13491019732),
  (13491310504,13491310506),
  (13492263571,13492263573),
  (13493789132,13493789134),
  (13494031748,13494031750),
  (13495138691,13495138693),
  (13495497651,13495497653),
  (13496959334,13496959336),
  (13497669460,13497669462),
  (13498553306,13498553308),
  (13499811455,13499811457),
  (13500392424,13500392426),
  (13501378772,13501378774),
  (13502145437,13502145439),
  (13502767210,13502767212),
  (13503462842,13503462844),
  (13504214118,13504214120),
  (13505255108,13505255110),
  (13506623814,13506623816),
  (13507576341,13507576343),
  (13507889549,13507889551),
  (13509236915,13509236917),
  (13509769801,13509769803)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G12792.ClosedWindow
