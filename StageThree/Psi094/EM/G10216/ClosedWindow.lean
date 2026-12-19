import Psi094.EM.G10216.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G10216.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G10216.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G10216 Generated.Psi094.EM.G10216.Core Generated.Psi094.EM.G10216.Phase3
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


def anc := _root_.Psi094.Tail.anchor 12 8
open Generated.Psi094.EM.G10216.Stencil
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
  ⟨10713229117, 10713229119, v34, v34⟩,
  ⟨10714294678, 10714294680, v55, v55⟩,
  ⟨10714646398, 10714646400, v63, v63⟩,
  ⟨10715199739, 10715199741, v74, v74⟩,
  ⟨10716579273, 10716579275, v102, v102⟩,
  ⟨10717462550, 10717462552, v120, v120⟩,
  ⟨10718283161, 10718283163, v137, v137⟩,
  ⟨10719137785, 10719137787, v154, v154⟩,
  ⟨10719706768, 10719706770, v165, v165⟩,
  ⟨10720513400, 10720513402, v182, v182⟩]
def setOfPairs1 : List Pair := [
  ⟨10721678984, 10721678986, v206, v206⟩,
  ⟨10723111302, 10723111304, v235, v235⟩,
  ⟨10723845160, 10723845162, v250, v250⟩,
  ⟨10724628677, 10724628679, v266, v266⟩,
  ⟨10725571357, 10725571359, v285, v285⟩,
  ⟨10726053608, 10726053610, v295, v295⟩,
  ⟨10727414056, 10727414058, v322, v322⟩,
  ⟨10727622176, 10727622178, v327, v327⟩,
  ⟨10728386083, 10728386085, v342, v342⟩,
  ⟨10730163585, 10730163587, v378, v378⟩]
def setOfPairs2 : List Pair := [
  ⟨10730641438, 10730641440, v388, v388⟩,
  ⟨10731579221, 10731579223, v407, v407⟩,
  ⟨10732633611, 10732633613, v428, v428⟩,
  ⟨10733326147, 10733326149, v443, v443⟩,
  ⟨10734525781, 10734525783, v467, v467⟩,
  ⟨10735352208, 10735352210, v484, v484⟩,
  ⟨10736021667, 10736021669, v497, v497⟩,
  ⟨10736936395, 10736936397, v516, v516⟩,
  ⟨10737761966, 10737761968, v533, v533⟩,
  ⟨10738691397, 10738691399, v552, v552⟩]
def setOfPairs3 : List Pair := [
  ⟨10738982561, 10738982563, v558, v558⟩,
  ⟨10740388138, 10740388140, v586, v586⟩,
  ⟨10741793993, 10741793995, v615, v615⟩,
  ⟨10742570301, 10742570303, v631, v631⟩,
  ⟨10743536449, 10743536451, v650, v650⟩,
  ⟨10744163915, 10744163917, v663, v663⟩,
  ⟨10744688359, 10744688361, v674, v674⟩,
  ⟨10745570303, 10745570305, v692, v692⟩,
  ⟨10746924198, 10746924200, v719, v719⟩,
  ⟨10747579233, 10747579235, v733, v733⟩]
def setOfPairs4 : List Pair := [
  ⟨10748593743, 10748593745, v753, v753⟩,
  ⟨10748842136, 10748842138, v758, v758⟩,
  ⟨10750555634, 10750555636, v793, v793⟩,
  ⟨10751246231, 10751246233, v807, v807⟩,
  ⟨10752143299, 10752143301, v825, v825⟩,
  ⟨10753031376, 10753031378, v843, v843⟩,
  ⟨10754275161, 10754275163, v869, v869⟩,
  ⟨10754928557, 10754928559, v882, v882⟩,
  ⟨10755649657, 10755649659, v897, v897⟩,
  ⟨10756182189, 10756182191, v908, v908⟩]
def setOfPairs5 : List Pair := [
  ⟨10757076886, 10757076888, v926, v926⟩,
  ⟨10758110137, 10758110139, v947, v947⟩,
  ⟨10759085873, 10759085875, v967, v967⟩,
  ⟨10760649465, 10760649467, v998, v998⟩,
  ⟨10761100591, 10761100593, v1008, v1008⟩,
  ⟨10761856743, 10761856745, v1023, v1023⟩,
  ⟨10762917292, 10762917294, v1045, v1045⟩,
  ⟨10763799260, 10763799262, v1063, v1063⟩,
  ⟨10764254015, 10764254017, v1072, v1072⟩,
  ⟨10765664853, 10765664855, v1101, v1101⟩]
def setOfPairs6 : List Pair := [
  ⟨10766108828, 10766108830, v1110, v1110⟩,
  ⟨10767232815, 10767232817, v1132, v1132⟩,
  ⟨10768185215, 10768185217, v1152, v1152⟩,
  ⟨10768450211, 10768450213, v1157, v1157⟩,
  ⟨10769770630, 10769770632, v1184, v1184⟩,
  ⟨10771530863, 10771530865, v1220, v1220⟩,
  ⟨10771912419, 10771912421, v1228, v1228⟩,
  ⟨10772505364, 10772505366, v1240, v1240⟩,
  ⟨10773484968, 10773484970, v1260, v1260⟩,
  ⟨10774392124, 10774392126, v1278, v1278⟩]
def setOfPairs7 : List Pair := [
  ⟨10775043558, 10775043560, v1291, v1291⟩,
  ⟨10775799733, 10775799735, v1307, v1307⟩,
  ⟨10776929139, 10776929141, v1330, v1330⟩,
  ⟨10777698087, 10777698089, v1345, v1345⟩,
  ⟨10779143920, 10779143922, v1375, v1375⟩,
  ⟨10779844282, 10779844284, v1389, v1389⟩,
  ⟨10780613623, 10780613625, v1405, v1405⟩,
  ⟨10781631809, 10781631811, v1425, v1425⟩,
  ⟨10782102392, 10782102394, v1435, v1435⟩,
  ⟨10783572495, 10783572497, v1465, v1465⟩]
def setOfPairs8 : List Pair := [
  ⟨10784369364, 10784369366, v1481, v1481⟩,
  ⟨10784864291, 10784864293, v1491, v1491⟩,
  ⟨10785798629, 10785798631, v1510, v1510⟩,
  ⟨10786245411, 10786245413, v1519, v1519⟩,
  ⟨10787580759, 10787580761, v1546, v1546⟩,
  ⟨10788830934, 10788830936, v1572, v1572⟩,
  ⟨10789536674, 10789536676, v1586, v1586⟩,
  ⟨10790848650, 10790848652, v1613, v1613⟩,
  ⟨10791473033, 10791473035, v1626, v1626⟩,
  ⟨10792146077, 10792146079, v1639, v1639⟩]
def setOfPairs9 : List Pair := [
  ⟨10793100037, 10793100039, v1659, v1659⟩,
  ⟨10793349681, 10793349683, v1664, v1664⟩,
  ⟨10794881115, 10794881117, v1695, v1695⟩,
  ⟨10795672223, 10795672225, v1711, v1711⟩,
  ⟨10796655154, 10796655156, v1731, v1731⟩,
  ⟨10797210887, 10797210889, v1742, v1742⟩,
  ⟨10798514118, 10798514120, v1769, v1769⟩,
  ⟨10799447065, 10799447067, v1788, v1788⟩,
  ⟨10800109384, 10800109386, v1801, v1801⟩,
  ⟨10801494509, 10801494511, v1829, v1829⟩]
def setOfPairs10 : List Pair := [
  ⟨10802073057, 10802073059, v1841, v1841⟩,
  ⟨10802647509, 10802647511, v1853, v1853⟩,
  ⟨10803706185, 10803706187, v1874, v1874⟩,
  ⟨10804713355, 10804713357, v1895, v1895⟩,
  ⟨10805082098, 10805082100, v1902, v1902⟩,
  ⟨10805789659, 10805789661, v1917, v1917⟩,
  ⟨10807607537, 10807607539, v1954, v1954⟩,
  ⟨10808672410, 10808672412, v1976, v1976⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107]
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

def raw : List (Nat × Nat) := [(10713229117,10713229119),
  (10714294678,10714294680),
  (10714646398,10714646400),
  (10715199739,10715199741),
  (10716579273,10716579275),
  (10717462550,10717462552),
  (10718283161,10718283163),
  (10719137785,10719137787),
  (10719706768,10719706770),
  (10720513400,10720513402),
  (10721678984,10721678986),
  (10723111302,10723111304),
  (10723845160,10723845162),
  (10724628677,10724628679),
  (10725571357,10725571359),
  (10726053608,10726053610),
  (10727414056,10727414058),
  (10727622176,10727622178),
  (10728386083,10728386085),
  (10730163585,10730163587),
  (10730641438,10730641440),
  (10731579221,10731579223),
  (10732633611,10732633613),
  (10733326147,10733326149),
  (10734525781,10734525783),
  (10735352208,10735352210),
  (10736021667,10736021669),
  (10736936395,10736936397),
  (10737761966,10737761968),
  (10738691397,10738691399),
  (10738982561,10738982563),
  (10740388138,10740388140),
  (10741793993,10741793995),
  (10742570301,10742570303),
  (10743536449,10743536451),
  (10744163915,10744163917),
  (10744688359,10744688361),
  (10745570303,10745570305),
  (10746924198,10746924200),
  (10747579233,10747579235),
  (10748593743,10748593745),
  (10748842136,10748842138),
  (10750555634,10750555636),
  (10751246231,10751246233),
  (10752143299,10752143301),
  (10753031376,10753031378),
  (10754275161,10754275163),
  (10754928557,10754928559),
  (10755649657,10755649659),
  (10756182189,10756182191),
  (10757076886,10757076888),
  (10758110137,10758110139),
  (10759085873,10759085875),
  (10760649465,10760649467),
  (10761100591,10761100593),
  (10761856743,10761856745),
  (10762917292,10762917294),
  (10763799260,10763799262),
  (10764254015,10764254017),
  (10765664853,10765664855),
  (10766108828,10766108830),
  (10767232815,10767232817),
  (10768185215,10768185217),
  (10768450211,10768450213),
  (10769770630,10769770632),
  (10771530863,10771530865),
  (10771912419,10771912421),
  (10772505364,10772505366),
  (10773484968,10773484970),
  (10774392124,10774392126),
  (10775043558,10775043560),
  (10775799733,10775799735),
  (10776929139,10776929141),
  (10777698087,10777698089),
  (10779143920,10779143922),
  (10779844282,10779844284),
  (10780613623,10780613625),
  (10781631809,10781631811),
  (10782102392,10782102394),
  (10783572495,10783572497),
  (10784369364,10784369366),
  (10784864291,10784864293),
  (10785798629,10785798631),
  (10786245411,10786245413),
  (10787580759,10787580761),
  (10788830934,10788830936),
  (10789536674,10789536676),
  (10790848650,10790848652),
  (10791473033,10791473035),
  (10792146077,10792146079),
  (10793100037,10793100039),
  (10793349681,10793349683),
  (10794881115,10794881117),
  (10795672223,10795672225),
  (10796655154,10796655156),
  (10797210887,10797210889),
  (10798514118,10798514120),
  (10799447065,10799447067),
  (10800109384,10800109386),
  (10801494509,10801494511),
  (10802073057,10802073059),
  (10802647509,10802647511),
  (10803706185,10803706187),
  (10804713355,10804713357),
  (10805082098,10805082100),
  (10805789659,10805789661),
  (10807607537,10807607539),
  (10808672410,10808672412)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G10216.ClosedWindow
