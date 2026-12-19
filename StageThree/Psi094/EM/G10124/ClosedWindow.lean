import Psi094.EM.G10124.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G10124.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G10124.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G10124 Generated.Psi094.EM.G10124.Core Generated.Psi094.EM.G10124.Phase3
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


def anc := _root_.Psi094.Tail.anchor 4 13
open Generated.Psi094.EM.G10124.Stencil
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
  ⟨10615892143, 10615892145, v16, v16⟩,
  ⟨10616431658, 10616431660, v27, v27⟩,
  ⟨10617550881, 10617550883, v50, v50⟩,
  ⟨10618506100, 10618506102, v69, v69⟩,
  ⟨10619398007, 10619398009, v87, v87⟩,
  ⟨10620272673, 10620272675, v105, v105⟩,
  ⟨10621055988, 10621055990, v121, v121⟩,
  ⟨10622122856, 10622122858, v143, v143⟩,
  ⟨10622965970, 10622965972, v160, v160⟩,
  ⟨10623475208, 10623475210, v170, v170⟩]
def setOfPairs1 : List Pair := [
  ⟨10624486514, 10624486516, v191, v191⟩,
  ⟨10625217571, 10625217573, v206, v206⟩,
  ⟨10625998653, 10625998655, v222, v222⟩,
  ⟨10627743519, 10627743521, v257, v257⟩,
  ⟨10628684039, 10628684041, v276, v276⟩,
  ⟨10629375020, 10629375022, v290, v290⟩,
  ⟨10629779521, 10629779523, v299, v299⟩,
  ⟨10630734105, 10630734107, v318, v318⟩,
  ⟨10631699245, 10631699247, v338, v338⟩,
  ⟨10632740759, 10632740761, v359, v359⟩]
def setOfPairs2 : List Pair := [
  ⟨10633347067, 10633347069, v371, v371⟩,
  ⟨10634264767, 10634264769, v390, v390⟩,
  ⟨10635242187, 10635242189, v410, v410⟩,
  ⟨10636287104, 10636287106, v431, v431⟩,
  ⟨10637341267, 10637341269, v452, v452⟩,
  ⟨10637721546, 10637721548, v460, v460⟩,
  ⟨10639245870, 10639245872, v491, v491⟩,
  ⟨10640279136, 10640279138, v512, v512⟩,
  ⟨10640537203, 10640537205, v517, v517⟩,
  ⟨10641535465, 10641535467, v538, v538⟩]
def setOfPairs3 : List Pair := [
  ⟨10642471889, 10642471891, v557, v557⟩,
  ⟨10642872481, 10642872483, v565, v565⟩,
  ⟨10643843521, 10643843523, v585, v585⟩,
  ⟨10645331739, 10645331741, v615, v615⟩,
  ⟨10646131228, 10646131230, v631, v631⟩,
  ⟨10647204795, 10647204797, v653, v653⟩,
  ⟨10647954423, 10647954425, v668, v668⟩,
  ⟨10648965128, 10648965130, v689, v689⟩,
  ⟨10649402106, 10649402108, v698, v698⟩,
  ⟨10650384427, 10650384429, v718, v718⟩]
def setOfPairs4 : List Pair := [
  ⟨10651247756, 10651247758, v735, v735⟩,
  ⟨10652590291, 10652590293, v763, v763⟩,
  ⟨10653061665, 10653061667, v772, v772⟩,
  ⟨10653894629, 10653894631, v789, v789⟩,
  ⟨10654312474, 10654312476, v798, v798⟩,
  ⟨10656393195, 10656393197, v840, v840⟩,
  ⟨10656628254, 10656628256, v845, v845⟩,
  ⟨10658247653, 10658247655, v878, v878⟩,
  ⟨10658442365, 10658442367, v882, v882⟩,
  ⟨10659394352, 10659394354, v901, v901⟩]
def setOfPairs5 : List Pair := [
  ⟨10660468748, 10660468750, v923, v923⟩,
  ⟨10660885792, 10660885794, v931, v931⟩,
  ⟨10661755789, 10661755791, v949, v949⟩,
  ⟨10662800285, 10662800287, v970, v970⟩,
  ⟨10663744530, 10663744532, v990, v990⟩,
  ⟨10665059047, 10665059049, v1016, v1016⟩,
  ⟨10665856641, 10665856643, v1033, v1033⟩,
  ⟨10666746555, 10666746557, v1051, v1051⟩,
  ⟨10667153478, 10667153480, v1059, v1059⟩,
  ⟨10668347740, 10668347742, v1083, v1083⟩]
def setOfPairs6 : List Pair := [
  ⟨10669646138, 10669646140, v1110, v1110⟩,
  ⟨10670218323, 10670218325, v1121, v1121⟩,
  ⟨10670652328, 10670652330, v1130, v1130⟩,
  ⟨10671675594, 10671675596, v1151, v1151⟩,
  ⟨10672688304, 10672688306, v1172, v1172⟩,
  ⟨10673386923, 10673386925, v1186, v1186⟩,
  ⟨10674448454, 10674448456, v1207, v1207⟩,
  ⟨10675975649, 10675975651, v1238, v1238⟩,
  ⟨10676617164, 10676617166, v1251, v1251⟩,
  ⟨10677581774, 10677581776, v1271, v1271⟩]
def setOfPairs7 : List Pair := [
  ⟨10677933510, 10677933512, v1278, v1278⟩,
  ⟨10679086065, 10679086067, v1302, v1302⟩,
  ⟨10679394550, 10679394552, v1308, v1308⟩,
  ⟨10680911708, 10680911710, v1339, v1339⟩,
  ⟨10681631062, 10681631064, v1354, v1354⟩,
  ⟨10682372687, 10682372689, v1369, v1369⟩,
  ⟨10683683080, 10683683082, v1395, v1395⟩,
  ⟨10684129858, 10684129860, v1404, v1404⟩,
  ⟨10685559028, 10685559030, v1433, v1433⟩,
  ⟨10686271553, 10686271555, v1448, v1448⟩]
def setOfPairs8 : List Pair := [
  ⟨10687193177, 10687193179, v1467, v1467⟩,
  ⟨10687854753, 10687854755, v1480, v1480⟩,
  ⟨10689207934, 10689207936, v1508, v1508⟩,
  ⟨10689638253, 10689638255, v1516, v1516⟩,
  ⟨10690335349, 10690335351, v1531, v1531⟩,
  ⟨10691130400, 10691130402, v1547, v1547⟩,
  ⟨10691892218, 10691892220, v1562, v1562⟩,
  ⟨10693804576, 10693804578, v1601, v1601⟩,
  ⟨10694537305, 10694537307, v1616, v1616⟩,
  ⟨10695037642, 10695037644, v1626, v1626⟩]
def setOfPairs9 : List Pair := [
  ⟨10696030826, 10696030828, v1646, v1646⟩,
  ⟨10697063822, 10697063824, v1667, v1667⟩,
  ⟨10697549154, 10697549156, v1677, v1677⟩,
  ⟨10698466901, 10698466903, v1696, v1696⟩,
  ⟨10699579587, 10699579589, v1719, v1719⟩,
  ⟨10700427792, 10700427794, v1736, v1736⟩,
  ⟨10701015198, 10701015200, v1748, v1748⟩,
  ⟨10702147184, 10702147186, v1771, v1771⟩,
  ⟨10703051191, 10703051193, v1789, v1789⟩,
  ⟨10703927122, 10703927124, v1807, v1807⟩]
def setOfPairs10 : List Pair := [
  ⟨10705194130, 10705194132, v1833, v1833⟩,
  ⟨10706075764, 10706075766, v1851, v1851⟩,
  ⟨10707008314, 10707008316, v1870, v1870⟩,
  ⟨10707411275, 10707411277, v1878, v1878⟩,
  ⟨10708077821, 10708077823, v1892, v1892⟩,
  ⟨10709152072, 10709152074, v1913, v1913⟩,
  ⟨10710035351, 10710035353, v1931, v1931⟩,
  ⟨10710975221, 10710975223, v1951, v1951⟩,
  ⟨10711893119, 10711893121, v1969, v1969⟩]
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

def raw : List (Nat × Nat) := [(10615892143,10615892145),
  (10616431658,10616431660),
  (10617550881,10617550883),
  (10618506100,10618506102),
  (10619398007,10619398009),
  (10620272673,10620272675),
  (10621055988,10621055990),
  (10622122856,10622122858),
  (10622965970,10622965972),
  (10623475208,10623475210),
  (10624486514,10624486516),
  (10625217571,10625217573),
  (10625998653,10625998655),
  (10627743519,10627743521),
  (10628684039,10628684041),
  (10629375020,10629375022),
  (10629779521,10629779523),
  (10630734105,10630734107),
  (10631699245,10631699247),
  (10632740759,10632740761),
  (10633347067,10633347069),
  (10634264767,10634264769),
  (10635242187,10635242189),
  (10636287104,10636287106),
  (10637341267,10637341269),
  (10637721546,10637721548),
  (10639245870,10639245872),
  (10640279136,10640279138),
  (10640537203,10640537205),
  (10641535465,10641535467),
  (10642471889,10642471891),
  (10642872481,10642872483),
  (10643843521,10643843523),
  (10645331739,10645331741),
  (10646131228,10646131230),
  (10647204795,10647204797),
  (10647954423,10647954425),
  (10648965128,10648965130),
  (10649402106,10649402108),
  (10650384427,10650384429),
  (10651247756,10651247758),
  (10652590291,10652590293),
  (10653061665,10653061667),
  (10653894629,10653894631),
  (10654312474,10654312476),
  (10656393195,10656393197),
  (10656628254,10656628256),
  (10658247653,10658247655),
  (10658442365,10658442367),
  (10659394352,10659394354),
  (10660468748,10660468750),
  (10660885792,10660885794),
  (10661755789,10661755791),
  (10662800285,10662800287),
  (10663744530,10663744532),
  (10665059047,10665059049),
  (10665856641,10665856643),
  (10666746555,10666746557),
  (10667153478,10667153480),
  (10668347740,10668347742),
  (10669646138,10669646140),
  (10670218323,10670218325),
  (10670652328,10670652330),
  (10671675594,10671675596),
  (10672688304,10672688306),
  (10673386923,10673386925),
  (10674448454,10674448456),
  (10675975649,10675975651),
  (10676617164,10676617166),
  (10677581774,10677581776),
  (10677933510,10677933512),
  (10679086065,10679086067),
  (10679394550,10679394552),
  (10680911708,10680911710),
  (10681631062,10681631064),
  (10682372687,10682372689),
  (10683683080,10683683082),
  (10684129858,10684129860),
  (10685559028,10685559030),
  (10686271553,10686271555),
  (10687193177,10687193179),
  (10687854753,10687854755),
  (10689207934,10689207936),
  (10689638253,10689638255),
  (10690335349,10690335351),
  (10691130400,10691130402),
  (10691892218,10691892220),
  (10693804576,10693804578),
  (10694537305,10694537307),
  (10695037642,10695037644),
  (10696030826,10696030828),
  (10697063822,10697063824),
  (10697549154,10697549156),
  (10698466901,10698466903),
  (10699579587,10699579589),
  (10700427792,10700427794),
  (10701015198,10701015200),
  (10702147184,10702147186),
  (10703051191,10703051193),
  (10703927122,10703927124),
  (10705194130,10705194132),
  (10706075764,10706075766),
  (10707008314,10707008316),
  (10707411275,10707411277),
  (10708077821,10708077823),
  (10709152072,10709152074),
  (10710035351,10710035353),
  (10710975221,10710975223),
  (10711893119,10711893121)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G10124.ClosedWindow
