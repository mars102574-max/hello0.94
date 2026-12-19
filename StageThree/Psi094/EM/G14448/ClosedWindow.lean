import Psi094.EM.G14448.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G14448.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G14448.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G14448 Generated.Psi094.EM.G14448.Core Generated.Psi094.EM.G14448.Phase3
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
open Generated.Psi094.EM.G14448.Stencil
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
  ⟨15151013868, 15151013870, v38, v38⟩,
  ⟨15151872473, 15151872475, v55, v55⟩,
  ⟨15152662574, 15152662576, v72, v72⟩,
  ⟨15153410361, 15153410363, v87, v87⟩,
  ⟨15154026298, 15154026300, v99, v99⟩,
  ⟨15155676227, 15155676229, v133, v133⟩,
  ⟨15156032725, 15156032727, v140, v140⟩,
  ⟨15156792216, 15156792218, v156, v156⟩,
  ⟨15157247599, 15157247601, v165, v165⟩,
  ⟨15158286268, 15158286270, v186, v186⟩]
def setOfPairs1 : List Pair := [
  ⟨15159130713, 15159130715, v203, v203⟩,
  ⟨15160002241, 15160002243, v221, v221⟩,
  ⟨15161247213, 15161247215, v246, v246⟩,
  ⟨15162255789, 15162255791, v267, v267⟩,
  ⟨15163167090, 15163167092, v285, v285⟩,
  ⟨15163516717, 15163516719, v292, v292⟩,
  ⟨15164558430, 15164558432, v314, v314⟩,
  ⟨15165152672, 15165152674, v326, v326⟩,
  ⟨15165858026, 15165858028, v340, v340⟩,
  ⟨15167079085, 15167079087, v365, v365⟩]
def setOfPairs2 : List Pair := [
  ⟨15167862600, 15167862602, v381, v381⟩,
  ⟨15168627405, 15168627407, v396, v396⟩,
  ⟨15169479725, 15169479727, v414, v414⟩,
  ⟨15170165850, 15170165852, v428, v428⟩,
  ⟨15171440590, 15171440592, v454, v454⟩,
  ⟨15172325296, 15172325298, v472, v472⟩,
  ⟨15173297805, 15173297807, v491, v491⟩,
  ⟨15174022514, 15174022516, v506, v506⟩,
  ⟨15174360128, 15174360130, v513, v513⟩,
  ⟨15175819422, 15175819424, v543, v543⟩]
def setOfPairs3 : List Pair := [
  ⟨15176425447, 15176425449, v555, v555⟩,
  ⟨15176691505, 15176691507, v560, v560⟩,
  ⟨15177557361, 15177557363, v578, v578⟩,
  ⟨15178932085, 15178932087, v606, v606⟩,
  ⟨15180110439, 15180110441, v630, v630⟩,
  ⟨15180990681, 15180990683, v648, v648⟩,
  ⟨15181511812, 15181511814, v658, v658⟩,
  ⟨15182321324, 15182321326, v675, v675⟩,
  ⟨15183080592, 15183080594, v690, v690⟩,
  ⟨15184263087, 15184263089, v714, v714⟩]
def setOfPairs4 : List Pair := [
  ⟨15184649282, 15184649284, v722, v722⟩,
  ⟨15185999154, 15185999156, v750, v750⟩,
  ⟨15186362788, 15186362790, v757, v757⟩,
  ⟨15187281954, 15187281956, v776, v776⟩,
  ⟨15187919660, 15187919662, v789, v789⟩,
  ⟨15189232701, 15189232703, v816, v816⟩,
  ⟨15189977931, 15189977933, v831, v831⟩,
  ⟨15190931904, 15190931906, v850, v850⟩,
  ⟨15192331079, 15192331081, v879, v879⟩,
  ⟨15192645417, 15192645419, v885, v885⟩]
def setOfPairs5 : List Pair := [
  ⟨15193395785, 15193395787, v900, v900⟩,
  ⟨15194132945, 15194132947, v915, v915⟩,
  ⟨15194686107, 15194686109, v927, v927⟩,
  ⟨15195742783, 15195742785, v948, v948⟩,
  ⟨15196846103, 15196846105, v970, v970⟩,
  ⟨15197596038, 15197596040, v986, v986⟩,
  ⟨15198278531, 15198278533, v1000, v1000⟩,
  ⟨15199852473, 15199852475, v1032, v1032⟩,
  ⟨15200194615, 15200194617, v1039, v1039⟩,
  ⟨15201230848, 15201230850, v1060, v1060⟩]
def setOfPairs6 : List Pair := [
  ⟨15201630828, 15201630830, v1068, v1068⟩,
  ⟨15202982217, 15202982219, v1095, v1095⟩,
  ⟨15203663671, 15203663673, v1109, v1109⟩,
  ⟨15204508971, 15204508973, v1126, v1126⟩,
  ⟨15205316871, 15205316873, v1143, v1143⟩,
  ⟨15205774380, 15205774382, v1152, v1152⟩,
  ⟨15206835906, 15206835908, v1174, v1174⟩,
  ⟨15207322734, 15207322736, v1184, v1184⟩,
  ⟨15209326537, 15209326539, v1224, v1224⟩,
  ⟨15209886785, 15209886787, v1236, v1236⟩]
def setOfPairs7 : List Pair := [
  ⟨15210415402, 15210415404, v1247, v1247⟩,
  ⟨15211397914, 15211397916, v1267, v1267⟩,
  ⟨15212066712, 15212066714, v1280, v1280⟩,
  ⟨15212901968, 15212901970, v1297, v1297⟩,
  ⟨15213823409, 15213823411, v1316, v1316⟩,
  ⟨15214326788, 15214326790, v1326, v1326⟩,
  ⟨15215340687, 15215340689, v1347, v1347⟩,
  ⟨15216431176, 15216431178, v1369, v1369⟩,
  ⟨15217321828, 15217321830, v1387, v1387⟩,
  ⟨15217960020, 15217960022, v1400, v1400⟩]
def setOfPairs8 : List Pair := [
  ⟨15218835681, 15218835683, v1418, v1418⟩,
  ⟨15219927359, 15219927361, v1440, v1440⟩,
  ⟨15221004492, 15221004494, v1462, v1462⟩,
  ⟨15221411704, 15221411706, v1470, v1470⟩,
  ⟨15222642100, 15222642102, v1495, v1495⟩,
  ⟨15223113702, 15223113704, v1505, v1505⟩,
  ⟨15223568337, 15223568339, v1514, v1514⟩,
  ⟨15224941348, 15224941350, v1542, v1542⟩,
  ⟨15225225668, 15225225670, v1548, v1548⟩,
  ⟨15226360552, 15226360554, v1571, v1571⟩]
def setOfPairs9 : List Pair := [
  ⟨15227820833, 15227820835, v1601, v1601⟩,
  ⟨15228397546, 15228397548, v1612, v1612⟩,
  ⟨15229387474, 15229387476, v1633, v1633⟩,
  ⟨15230294038, 15230294040, v1651, v1651⟩,
  ⟨15230816293, 15230816295, v1662, v1662⟩,
  ⟨15231100961, 15231100963, v1667, v1667⟩,
  ⟨15232626979, 15232626981, v1698, v1698⟩,
  ⟨15233572444, 15233572446, v1718, v1718⟩,
  ⟨15234314541, 15234314543, v1733, v1733⟩,
  ⟨15234676200, 15234676202, v1740, v1740⟩]
def setOfPairs10 : List Pair := [
  ⟨15235561969, 15235561971, v1758, v1758⟩,
  ⟨15236920910, 15236920912, v1786, v1786⟩,
  ⟨15237639547, 15237639549, v1800, v1800⟩,
  ⟨15238834423, 15238834425, v1825, v1825⟩,
  ⟨15239328507, 15239328509, v1835, v1835⟩,
  ⟨15240528026, 15240528028, v1859, v1859⟩,
  ⟨15241114051, 15241114053, v1871, v1871⟩,
  ⟨15241872375, 15241872377, v1887, v1887⟩,
  ⟨15242399233, 15242399235, v1897, v1897⟩,
  ⟨15243352670, 15243352672, v1917, v1917⟩]
def setOfPairs11 : List Pair := [
  ⟨15244070097, 15244070099, v1931, v1931⟩,
  ⟨15245326546, 15245326548, v1957, v1957⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111]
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

def raw : List (Nat × Nat) := [(15151013868,15151013870),
  (15151872473,15151872475),
  (15152662574,15152662576),
  (15153410361,15153410363),
  (15154026298,15154026300),
  (15155676227,15155676229),
  (15156032725,15156032727),
  (15156792216,15156792218),
  (15157247599,15157247601),
  (15158286268,15158286270),
  (15159130713,15159130715),
  (15160002241,15160002243),
  (15161247213,15161247215),
  (15162255789,15162255791),
  (15163167090,15163167092),
  (15163516717,15163516719),
  (15164558430,15164558432),
  (15165152672,15165152674),
  (15165858026,15165858028),
  (15167079085,15167079087),
  (15167862600,15167862602),
  (15168627405,15168627407),
  (15169479725,15169479727),
  (15170165850,15170165852),
  (15171440590,15171440592),
  (15172325296,15172325298),
  (15173297805,15173297807),
  (15174022514,15174022516),
  (15174360128,15174360130),
  (15175819422,15175819424),
  (15176425447,15176425449),
  (15176691505,15176691507),
  (15177557361,15177557363),
  (15178932085,15178932087),
  (15180110439,15180110441),
  (15180990681,15180990683),
  (15181511812,15181511814),
  (15182321324,15182321326),
  (15183080592,15183080594),
  (15184263087,15184263089),
  (15184649282,15184649284),
  (15185999154,15185999156),
  (15186362788,15186362790),
  (15187281954,15187281956),
  (15187919660,15187919662),
  (15189232701,15189232703),
  (15189977931,15189977933),
  (15190931904,15190931906),
  (15192331079,15192331081),
  (15192645417,15192645419),
  (15193395785,15193395787),
  (15194132945,15194132947),
  (15194686107,15194686109),
  (15195742783,15195742785),
  (15196846103,15196846105),
  (15197596038,15197596040),
  (15198278531,15198278533),
  (15199852473,15199852475),
  (15200194615,15200194617),
  (15201230848,15201230850),
  (15201630828,15201630830),
  (15202982217,15202982219),
  (15203663671,15203663673),
  (15204508971,15204508973),
  (15205316871,15205316873),
  (15205774380,15205774382),
  (15206835906,15206835908),
  (15207322734,15207322736),
  (15209326537,15209326539),
  (15209886785,15209886787),
  (15210415402,15210415404),
  (15211397914,15211397916),
  (15212066712,15212066714),
  (15212901968,15212901970),
  (15213823409,15213823411),
  (15214326788,15214326790),
  (15215340687,15215340689),
  (15216431176,15216431178),
  (15217321828,15217321830),
  (15217960020,15217960022),
  (15218835681,15218835683),
  (15219927359,15219927361),
  (15221004492,15221004494),
  (15221411704,15221411706),
  (15222642100,15222642102),
  (15223113702,15223113704),
  (15223568337,15223568339),
  (15224941348,15224941350),
  (15225225668,15225225670),
  (15226360552,15226360554),
  (15227820833,15227820835),
  (15228397546,15228397548),
  (15229387474,15229387476),
  (15230294038,15230294040),
  (15230816293,15230816295),
  (15231100961,15231100963),
  (15232626979,15232626981),
  (15233572444,15233572446),
  (15234314541,15234314543),
  (15234676200,15234676202),
  (15235561969,15235561971),
  (15236920910,15236920912),
  (15237639547,15237639549),
  (15238834423,15238834425),
  (15239328507,15239328509),
  (15240528026,15240528028),
  (15241114051,15241114053),
  (15241872375,15241872377),
  (15242399233,15242399235),
  (15243352670,15243352672),
  (15244070097,15244070099),
  (15245326546,15245326548)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G14448.ClosedWindow
