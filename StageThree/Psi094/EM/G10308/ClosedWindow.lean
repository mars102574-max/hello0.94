import Psi094.EM.G10308.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G10308.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G10308.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G10308 Generated.Psi094.EM.G10308.Core Generated.Psi094.EM.G10308.Phase3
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
open Generated.Psi094.EM.G10308.Stencil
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
  ⟨10809252104, 10809252106, v25, v25⟩,
  ⟨10810054223, 10810054225, v41, v41⟩,
  ⟨10810519377, 10810519379, v50, v50⟩,
  ⟨10811919168, 10811919170, v79, v79⟩,
  ⟨10812601189, 10812601191, v93, v93⟩,
  ⟨10813423748, 10813423750, v110, v110⟩,
  ⟨10814247121, 10814247123, v126, v126⟩,
  ⟨10815357392, 10815357394, v149, v149⟩,
  ⟨10815867222, 10815867224, v159, v159⟩,
  ⟨10817038738, 10817038740, v183, v183⟩]
def setOfPairs1 : List Pair := [
  ⟨10818073218, 10818073220, v204, v204⟩,
  ⟨10819039738, 10819039740, v224, v224⟩,
  ⟨10820109079, 10820109081, v246, v246⟩,
  ⟨10820814602, 10820814604, v260, v260⟩,
  ⟨10821606920, 10821606922, v276, v276⟩,
  ⟨10822218482, 10822218484, v288, v288⟩,
  ⟨10822909149, 10822909151, v302, v302⟩,
  ⟨10823916058, 10823916060, v323, v323⟩,
  ⟨10825083405, 10825083407, v347, v347⟩,
  ⟨10826121572, 10826121574, v368, v368⟩]
def setOfPairs2 : List Pair := [
  ⟨10826780312, 10826780314, v381, v381⟩,
  ⟨10828221956, 10828221958, v411, v411⟩,
  ⟨10828707606, 10828707608, v420, v420⟩,
  ⟨10829550546, 10829550548, v438, v438⟩,
  ⟨10830211446, 10830211448, v451, v451⟩,
  ⟨10831342850, 10831342852, v474, v474⟩,
  ⟨10832648058, 10832648060, v501, v501⟩,
  ⟨10832989305, 10832989307, v508, v508⟩,
  ⟨10833458156, 10833458158, v517, v517⟩,
  ⟨10834700671, 10834700673, v542, v542⟩]
def setOfPairs3 : List Pair := [
  ⟨10835425236, 10835425238, v557, v557⟩,
  ⟨10837120794, 10837120796, v592, v592⟩,
  ⟨10837851387, 10837851389, v606, v606⟩,
  ⟨10838616234, 10838616236, v622, v622⟩,
  ⟨10839347762, 10839347764, v637, v637⟩,
  ⟨10840331248, 10840331250, v657, v657⟩,
  ⟨10840821081, 10840821083, v667, v667⟩,
  ⟨10841853633, 10841853635, v688, v688⟩,
  ⟨10842746761, 10842746763, v706, v706⟩,
  ⟨10843513633, 10843513635, v722, v722⟩]
def setOfPairs4 : List Pair := [
  ⟨10844681735, 10844681737, v745, v745⟩,
  ⟨10846063377, 10846063379, v774, v774⟩,
  ⟨10846280367, 10846280369, v778, v778⟩,
  ⟨10847077752, 10847077754, v794, v794⟩,
  ⟨10848535105, 10848535107, v824, v824⟩,
  ⟨10849380132, 10849380134, v841, v841⟩,
  ⟨10850008112, 10850008114, v854, v854⟩,
  ⟨10850950016, 10850950018, v873, v873⟩,
  ⟨10851487533, 10851487535, v884, v884⟩,
  ⟨10852423726, 10852423728, v903, v903⟩]
def setOfPairs5 : List Pair := [
  ⟨10853569528, 10853569530, v926, v926⟩,
  ⟨10853861062, 10853861064, v932, v932⟩,
  ⟨10855813047, 10855813049, v972, v972⟩,
  ⟨10856543423, 10856543425, v987, v987⟩,
  ⟨10857267208, 10857267210, v1002, v1002⟩,
  ⟨10858192499, 10858192501, v1020, v1020⟩,
  ⟨10858722800, 10858722802, v1031, v1031⟩,
  ⟨10859626608, 10859626610, v1050, v1050⟩,
  ⟨10860426303, 10860426305, v1066, v1066⟩,
  ⟨10861868247, 10861868249, v1095, v1095⟩]
def setOfPairs6 : List Pair := [
  ⟨10862332868, 10862332870, v1105, v1105⟩,
  ⟨10863067443, 10863067445, v1120, v1120⟩,
  ⟨10863968771, 10863968773, v1138, v1138⟩,
  ⟨10865367735, 10865367737, v1166, v1166⟩,
  ⟨10866197105, 10866197107, v1183, v1183⟩,
  ⟨10866989753, 10866989755, v1199, v1199⟩,
  ⟨10867932159, 10867932161, v1218, v1218⟩,
  ⟨10868816285, 10868816287, v1236, v1236⟩,
  ⟨10869847242, 10869847244, v1257, v1257⟩,
  ⟨10870126845, 10870126847, v1263, v1263⟩]
def setOfPairs7 : List Pair := [
  ⟨10871012889, 10871012891, v1281, v1281⟩,
  ⟨10871689262, 10871689264, v1295, v1295⟩,
  ⟨10873330960, 10873330962, v1328, v1328⟩,
  ⟨10874148759, 10874148761, v1345, v1345⟩,
  ⟨10875203335, 10875203337, v1366, v1366⟩,
  ⟨10875838609, 10875838611, v1379, v1379⟩,
  ⟨10876931353, 10876931355, v1402, v1402⟩,
  ⟨10877235113, 10877235115, v1408, v1408⟩,
  ⟨10878592465, 10878592467, v1435, v1435⟩,
  ⟨10879608608, 10879608610, v1456, v1456⟩]
def setOfPairs8 : List Pair := [
  ⟨10879824205, 10879824207, v1460, v1460⟩,
  ⟨10881199036, 10881199038, v1488, v1488⟩,
  ⟨10881793453, 10881793455, v1500, v1500⟩,
  ⟨10882645138, 10882645140, v1518, v1518⟩,
  ⟨10883724202, 10883724204, v1540, v1540⟩,
  ⟨10884813628, 10884813630, v1562, v1562⟩,
  ⟨10886165396, 10886165398, v1589, v1589⟩,
  ⟨10886804068, 10886804070, v1602, v1602⟩,
  ⟨10887306635, 10887306637, v1613, v1613⟩,
  ⟨10887804947, 10887804949, v1623, v1623⟩]
def setOfPairs9 : List Pair := [
  ⟨10889205790, 10889205792, v1651, v1651⟩,
  ⟨10889726707, 10889726709, v1662, v1662⟩,
  ⟨10890797132, 10890797134, v1684, v1684⟩,
  ⟨10891563804, 10891563806, v1699, v1699⟩,
  ⟨10892814670, 10892814672, v1725, v1725⟩,
  ⟨10893855056, 10893855058, v1746, v1746⟩,
  ⟨10894535901, 10894535903, v1760, v1760⟩,
  ⟨10895454007, 10895454009, v1778, v1778⟩,
  ⟨10896010591, 10896010593, v1790, v1790⟩,
  ⟨10897508827, 10897508829, v1820, v1820⟩]
def setOfPairs10 : List Pair := [
  ⟨10898041585, 10898041587, v1831, v1831⟩,
  ⟨10898833074, 10898833076, v1847, v1847⟩,
  ⟨10899846934, 10899846936, v1868, v1868⟩,
  ⟨10900270596, 10900270598, v1876, v1876⟩,
  ⟨10900990679, 10900990681, v1891, v1891⟩,
  ⟨10902775544, 10902775546, v1927, v1927⟩,
  ⟨10903667356, 10903667358, v1946, v1946⟩,
  ⟨10904548956, 10904548958, v1963, v1963⟩,
  ⟨10905004631, 10905004633, v1973, v1973⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108]
private theorem covered : covers (bank0 ++ bank1 ++ bank2 ++ bank3 ++ bank4 ++ bank5 ++ bank6 ++ bank7 ++ bank8 ++ bank9) keys (runs data) = true := by decide +kernel
private theorem samples : certified (sampleOK cert epsGrid48) (runs data) :=
  covers_sound covered (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append (_root_.Psi094.Interp.Cache.append bank0_ok bank1_ok) bank2_ok) bank3_ok) bank4_ok) bank5_ok) bank6_ok) bank7_ok) bank8_ok) bank9_ok)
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

def raw : List (Nat × Nat) := [(10809252104,10809252106),
  (10810054223,10810054225),
  (10810519377,10810519379),
  (10811919168,10811919170),
  (10812601189,10812601191),
  (10813423748,10813423750),
  (10814247121,10814247123),
  (10815357392,10815357394),
  (10815867222,10815867224),
  (10817038738,10817038740),
  (10818073218,10818073220),
  (10819039738,10819039740),
  (10820109079,10820109081),
  (10820814602,10820814604),
  (10821606920,10821606922),
  (10822218482,10822218484),
  (10822909149,10822909151),
  (10823916058,10823916060),
  (10825083405,10825083407),
  (10826121572,10826121574),
  (10826780312,10826780314),
  (10828221956,10828221958),
  (10828707606,10828707608),
  (10829550546,10829550548),
  (10830211446,10830211448),
  (10831342850,10831342852),
  (10832648058,10832648060),
  (10832989305,10832989307),
  (10833458156,10833458158),
  (10834700671,10834700673),
  (10835425236,10835425238),
  (10837120794,10837120796),
  (10837851387,10837851389),
  (10838616234,10838616236),
  (10839347762,10839347764),
  (10840331248,10840331250),
  (10840821081,10840821083),
  (10841853633,10841853635),
  (10842746761,10842746763),
  (10843513633,10843513635),
  (10844681735,10844681737),
  (10846063377,10846063379),
  (10846280367,10846280369),
  (10847077752,10847077754),
  (10848535105,10848535107),
  (10849380132,10849380134),
  (10850008112,10850008114),
  (10850950016,10850950018),
  (10851487533,10851487535),
  (10852423726,10852423728),
  (10853569528,10853569530),
  (10853861062,10853861064),
  (10855813047,10855813049),
  (10856543423,10856543425),
  (10857267208,10857267210),
  (10858192499,10858192501),
  (10858722800,10858722802),
  (10859626608,10859626610),
  (10860426303,10860426305),
  (10861868247,10861868249),
  (10862332868,10862332870),
  (10863067443,10863067445),
  (10863968771,10863968773),
  (10865367735,10865367737),
  (10866197105,10866197107),
  (10866989753,10866989755),
  (10867932159,10867932161),
  (10868816285,10868816287),
  (10869847242,10869847244),
  (10870126845,10870126847),
  (10871012889,10871012891),
  (10871689262,10871689264),
  (10873330960,10873330962),
  (10874148759,10874148761),
  (10875203335,10875203337),
  (10875838609,10875838611),
  (10876931353,10876931355),
  (10877235113,10877235115),
  (10878592465,10878592467),
  (10879608608,10879608610),
  (10879824205,10879824207),
  (10881199036,10881199038),
  (10881793453,10881793455),
  (10882645138,10882645140),
  (10883724202,10883724204),
  (10884813628,10884813630),
  (10886165396,10886165398),
  (10886804068,10886804070),
  (10887306635,10887306637),
  (10887804947,10887804949),
  (10889205790,10889205792),
  (10889726707,10889726709),
  (10890797132,10890797134),
  (10891563804,10891563806),
  (10892814670,10892814672),
  (10893855056,10893855058),
  (10894535901,10894535903),
  (10895454007,10895454009),
  (10896010591,10896010593),
  (10897508827,10897508829),
  (10898041585,10898041587),
  (10898833074,10898833076),
  (10899846934,10899846936),
  (10900270596,10900270598),
  (10900990679,10900990681),
  (10902775544,10902775546),
  (10903667356,10903667358),
  (10904548956,10904548958),
  (10905004631,10905004633)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G10308.ClosedWindow
