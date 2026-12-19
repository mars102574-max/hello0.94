import Psi094.EM.G15460.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G15460.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G15460.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G15460 Generated.Psi094.EM.G15460.Core Generated.Psi094.EM.G15460.Phase3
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
open Generated.Psi094.EM.G15460.Stencil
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
  ⟨16211344996, 16211344998, v21, v21⟩,
  ⟨16212116836, 16212116838, v37, v37⟩,
  ⟨16212345913, 16212345915, v42, v42⟩,
  ⟨16213190904, 16213190906, v59, v59⟩,
  ⟨16213982031, 16213982033, v75, v75⟩,
  ⟨16214836072, 16214836074, v92, v92⟩,
  ⟨16216562771, 16216562773, v127, v127⟩,
  ⟨16216914655, 16216914657, v134, v134⟩,
  ⟨16217928430, 16217928432, v155, v155⟩,
  ⟨16218704471, 16218704473, v171, v171⟩]
def setOfPairs1 : List Pair := [
  ⟨16219620140, 16219620142, v190, v190⟩,
  ⟨16220075748, 16220075750, v199, v199⟩,
  ⟨16220842928, 16220842930, v214, v214⟩,
  ⟨16221688877, 16221688879, v232, v232⟩,
  ⟨16223096837, 16223096839, v260, v260⟩,
  ⟨16223167947, 16223167949, v262, v262⟩,
  ⟨16224533448, 16224533450, v289, v289⟩,
  ⟨16225310996, 16225310998, v305, v305⟩,
  ⟨16226164425, 16226164427, v323, v323⟩,
  ⟨16226876922, 16226876924, v337, v337⟩]
def setOfPairs2 : List Pair := [
  ⟨16228230554, 16228230556, v365, v365⟩,
  ⟨16228856732, 16228856734, v377, v377⟩,
  ⟨16229748053, 16229748055, v396, v396⟩,
  ⟨16230191954, 16230191956, v405, v405⟩,
  ⟨16230948084, 16230948086, v420, v420⟩,
  ⟨16232200150, 16232200152, v445, v445⟩,
  ⟨16232528422, 16232528424, v452, v452⟩,
  ⟨16233278313, 16233278315, v467, v467⟩,
  ⟨16234614821, 16234614823, v495, v495⟩,
  ⟨16235915724, 16235915726, v521, v521⟩]
def setOfPairs3 : List Pair := [
  ⟨16236677336, 16236677338, v537, v537⟩,
  ⟨16237251581, 16237251583, v548, v548⟩,
  ⟨16237589243, 16237589245, v555, v555⟩,
  ⟨16238831455, 16238831457, v580, v580⟩,
  ⟨16239636836, 16239636838, v597, v597⟩,
  ⟨16240413273, 16240413275, v613, v613⟩,
  ⟨16241511946, 16241511948, v635, v635⟩,
  ⟨16241978151, 16241978153, v644, v644⟩,
  ⟨16242762630, 16242762632, v660, v660⟩,
  ⟨16243616100, 16243616102, v678, v678⟩]
def setOfPairs4 : List Pair := [
  ⟨16244863766, 16244863768, v703, v703⟩,
  ⟨16245681136, 16245681138, v720, v720⟩,
  ⟨16246554064, 16246554066, v737, v737⟩,
  ⟨16247516551, 16247516553, v757, v757⟩,
  ⟨16248202383, 16248202385, v771, v771⟩,
  ⟨16248980183, 16248980185, v787, v787⟩,
  ⟨16249769392, 16249769394, v803, v803⟩,
  ⟨16250430369, 16250430371, v816, v816⟩,
  ⟨16250701221, 16250701223, v822, v822⟩,
  ⟨16252465764, 16252465766, v858, v858⟩]
def setOfPairs5 : List Pair := [
  ⟨16253282317, 16253282319, v874, v874⟩,
  ⟨16253913417, 16253913419, v887, v887⟩,
  ⟨16255003446, 16255003448, v909, v909⟩,
  ⟨16255953601, 16255953603, v929, v929⟩,
  ⟨16256437349, 16256437351, v939, v939⟩,
  ⟨16257371513, 16257371515, v958, v958⟩,
  ⟨16258244489, 16258244491, v975, v975⟩,
  ⟨16259005364, 16259005366, v991, v991⟩,
  ⟨16260019718, 16260019720, v1011, v1011⟩,
  ⟨16260683649, 16260683651, v1025, v1025⟩]
def setOfPairs6 : List Pair := [
  ⟨16261268160, 16261268162, v1037, v1037⟩,
  ⟨16262087298, 16262087300, v1054, v1054⟩,
  ⟨16263069055, 16263069057, v1073, v1073⟩,
  ⟨16264425277, 16264425279, v1101, v1101⟩,
  ⟨16265345582, 16265345584, v1120, v1120⟩,
  ⟨16266150014, 16266150016, v1136, v1136⟩,
  ⟨16266670540, 16266670542, v1147, v1147⟩,
  ⟨16267258444, 16267258446, v1159, v1159⟩,
  ⟨16268198492, 16268198494, v1178, v1178⟩,
  ⟨16269039580, 16269039582, v1195, v1195⟩]
def setOfPairs7 : List Pair := [
  ⟨16270115032, 16270115034, v1217, v1217⟩,
  ⟨16270495760, 16270495762, v1225, v1225⟩,
  ⟨16271501462, 16271501464, v1245, v1245⟩,
  ⟨16272819225, 16272819227, v1272, v1272⟩,
  ⟨16273466045, 16273466047, v1285, v1285⟩,
  ⟨16274433698, 16274433700, v1305, v1305⟩,
  ⟨16274764530, 16274764532, v1311, v1311⟩,
  ⟨16276114026, 16276114028, v1339, v1339⟩,
  ⟨16277095147, 16277095149, v1359, v1359⟩,
  ⟨16277740046, 16277740048, v1372, v1372⟩]
def setOfPairs8 : List Pair := [
  ⟨16278266895, 16278266897, v1383, v1383⟩,
  ⟨16279178907, 16279178909, v1401, v1401⟩,
  ⟨16279724733, 16279724735, v1412, v1412⟩,
  ⟨16280851711, 16280851713, v1435, v1435⟩,
  ⟨16281458182, 16281458184, v1448, v1448⟩,
  ⟨16283253735, 16283253737, v1484, v1484⟩,
  ⟨16283716738, 16283716740, v1494, v1494⟩,
  ⟨16284241818, 16284241820, v1504, v1504⟩,
  ⟨16285629290, 16285629292, v1532, v1532⟩,
  ⟨16286044582, 16286044584, v1541, v1541⟩]
def setOfPairs9 : List Pair := [
  ⟨16286579520, 16286579522, v1552, v1552⟩,
  ⟨16287481525, 16287481527, v1570, v1570⟩,
  ⟨16288571138, 16288571140, v1592, v1592⟩,
  ⟨16289562374, 16289562376, v1612, v1612⟩,
  ⟨16290084588, 16290084590, v1623, v1623⟩,
  ⟨16291040562, 16291040564, v1643, v1643⟩,
  ⟨16291532691, 16291532693, v1653, v1653⟩,
  ⟨16293031658, 16293031660, v1683, v1683⟩,
  ⟨16293910679, 16293910681, v1701, v1701⟩,
  ⟨16294712142, 16294712144, v1717, v1717⟩]
def setOfPairs10 : List Pair := [
  ⟨16295241926, 16295241928, v1728, v1728⟩,
  ⟨16296320923, 16296320925, v1750, v1750⟩,
  ⟨16297094098, 16297094100, v1766, v1766⟩,
  ⟨16297714632, 16297714634, v1778, v1778⟩,
  ⟨16298209569, 16298209571, v1788, v1788⟩,
  ⟨16299367141, 16299367143, v1812, v1812⟩,
  ⟨16300038103, 16300038105, v1826, v1826⟩,
  ⟨16301645159, 16301645161, v1858, v1858⟩,
  ⟨16302230959, 16302230961, v1870, v1870⟩,
  ⟨16303150456, 16303150458, v1889, v1889⟩]
def setOfPairs11 : List Pair := [
  ⟨16303704222, 16303704224, v1900, v1900⟩,
  ⟨16304524600, 16304524602, v1917, v1917⟩,
  ⟨16305254056, 16305254058, v1932, v1932⟩,
  ⟨16306771629, 16306771631, v1963, v1963⟩,
  ⟨16306938854, 16306938856, v1966, v1966⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111, 112, 112, 113, 113, 114, 114]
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

def raw : List (Nat × Nat) := [(16211344996,16211344998),
  (16212116836,16212116838),
  (16212345913,16212345915),
  (16213190904,16213190906),
  (16213982031,16213982033),
  (16214836072,16214836074),
  (16216562771,16216562773),
  (16216914655,16216914657),
  (16217928430,16217928432),
  (16218704471,16218704473),
  (16219620140,16219620142),
  (16220075748,16220075750),
  (16220842928,16220842930),
  (16221688877,16221688879),
  (16223096837,16223096839),
  (16223167947,16223167949),
  (16224533448,16224533450),
  (16225310996,16225310998),
  (16226164425,16226164427),
  (16226876922,16226876924),
  (16228230554,16228230556),
  (16228856732,16228856734),
  (16229748053,16229748055),
  (16230191954,16230191956),
  (16230948084,16230948086),
  (16232200150,16232200152),
  (16232528422,16232528424),
  (16233278313,16233278315),
  (16234614821,16234614823),
  (16235915724,16235915726),
  (16236677336,16236677338),
  (16237251581,16237251583),
  (16237589243,16237589245),
  (16238831455,16238831457),
  (16239636836,16239636838),
  (16240413273,16240413275),
  (16241511946,16241511948),
  (16241978151,16241978153),
  (16242762630,16242762632),
  (16243616100,16243616102),
  (16244863766,16244863768),
  (16245681136,16245681138),
  (16246554064,16246554066),
  (16247516551,16247516553),
  (16248202383,16248202385),
  (16248980183,16248980185),
  (16249769392,16249769394),
  (16250430369,16250430371),
  (16250701221,16250701223),
  (16252465764,16252465766),
  (16253282317,16253282319),
  (16253913417,16253913419),
  (16255003446,16255003448),
  (16255953601,16255953603),
  (16256437349,16256437351),
  (16257371513,16257371515),
  (16258244489,16258244491),
  (16259005364,16259005366),
  (16260019718,16260019720),
  (16260683649,16260683651),
  (16261268160,16261268162),
  (16262087298,16262087300),
  (16263069055,16263069057),
  (16264425277,16264425279),
  (16265345582,16265345584),
  (16266150014,16266150016),
  (16266670540,16266670542),
  (16267258444,16267258446),
  (16268198492,16268198494),
  (16269039580,16269039582),
  (16270115032,16270115034),
  (16270495760,16270495762),
  (16271501462,16271501464),
  (16272819225,16272819227),
  (16273466045,16273466047),
  (16274433698,16274433700),
  (16274764530,16274764532),
  (16276114026,16276114028),
  (16277095147,16277095149),
  (16277740046,16277740048),
  (16278266895,16278266897),
  (16279178907,16279178909),
  (16279724733,16279724735),
  (16280851711,16280851713),
  (16281458182,16281458184),
  (16283253735,16283253737),
  (16283716738,16283716740),
  (16284241818,16284241820),
  (16285629290,16285629292),
  (16286044582,16286044584),
  (16286579520,16286579522),
  (16287481525,16287481527),
  (16288571138,16288571140),
  (16289562374,16289562376),
  (16290084588,16290084590),
  (16291040562,16291040564),
  (16291532691,16291532693),
  (16293031658,16293031660),
  (16293910679,16293910681),
  (16294712142,16294712144),
  (16295241926,16295241928),
  (16296320923,16296320925),
  (16297094098,16297094100),
  (16297714632,16297714634),
  (16298209569,16298209571),
  (16299367141,16299367143),
  (16300038103,16300038105),
  (16301645159,16301645161),
  (16302230959,16302230961),
  (16303150456,16303150458),
  (16303704222,16303704224),
  (16304524600,16304524602),
  (16305254056,16305254058),
  (16306771629,16306771631),
  (16306938854,16306938856)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G15460.ClosedWindow
