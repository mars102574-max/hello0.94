import Psi094.EM.G12240.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G12240.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G12240.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G12240 Generated.Psi094.EM.G12240.Core Generated.Psi094.EM.G12240.Phase3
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


def anc := _root_.Psi094.Tail.anchor 22 2
open Generated.Psi094.EM.G12240.Stencil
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
  ⟨12835068560, 12835068562, v24, v24⟩,
  ⟨12835330753, 12835330755, v29, v29⟩,
  ⟨12836494114, 12836494116, v53, v53⟩,
  ⟨12836837937, 12836837939, v60, v60⟩,
  ⟨12837936182, 12837936184, v82, v82⟩,
  ⟨12838450522, 12838450524, v93, v93⟩,
  ⟨12839859015, 12839859017, v121, v121⟩,
  ⟨12840269390, 12840269392, v130, v130⟩,
  ⟨12841677128, 12841677130, v158, v158⟩,
  ⟨12842676851, 12842676853, v179, v179⟩]
def setOfPairs1 : List Pair := [
  ⟨12843517786, 12843517788, v196, v196⟩,
  ⟨12844201056, 12844201058, v210, v210⟩,
  ⟨12844431411, 12844431413, v214, v214⟩,
  ⟨12846170361, 12846170363, v250, v250⟩,
  ⟨12846906055, 12846906057, v265, v265⟩,
  ⟨12847571727, 12847571729, v278, v278⟩,
  ⟨12848105246, 12848105248, v289, v289⟩,
  ⟨12849219002, 12849219004, v312, v312⟩,
  ⟨12849671729, 12849671731, v321, v321⟩,
  ⟨12851279592, 12851279594, v354, v354⟩]
def setOfPairs2 : List Pair := [
  ⟨12852023519, 12852023521, v369, v369⟩,
  ⟨12853115348, 12853115350, v391, v391⟩,
  ⟨12854063141, 12854063143, v410, v410⟩,
  ⟨12854473570, 12854473572, v419, v419⟩,
  ⟨12855373491, 12855373493, v437, v437⟩,
  ⟨12856140012, 12856140014, v453, v453⟩,
  ⟨12856888953, 12856888955, v468, v468⟩,
  ⟨12857774647, 12857774649, v486, v486⟩,
  ⟨12858874138, 12858874140, v508, v508⟩,
  ⟨12860010199, 12860010201, v531, v531⟩]
def setOfPairs3 : List Pair := [
  ⟨12860452663, 12860452665, v540, v540⟩,
  ⟨12861452680, 12861452682, v561, v561⟩,
  ⟨12862595042, 12862595044, v584, v584⟩,
  ⟨12863257528, 12863257530, v597, v597⟩,
  ⟨12864421285, 12864421287, v621, v621⟩,
  ⟨12865108487, 12865108489, v635, v635⟩,
  ⟨12865481287, 12865481289, v643, v643⟩,
  ⟨12866970457, 12866970459, v673, v673⟩,
  ⟨12867413853, 12867413855, v682, v682⟩,
  ⟨12867956384, 12867956386, v693, v693⟩]
def setOfPairs4 : List Pair := [
  ⟨12868863227, 12868863229, v712, v712⟩,
  ⟨12870652312, 12870652314, v748, v748⟩,
  ⟨12871433902, 12871433904, v764, v764⟩,
  ⟨12872057242, 12872057244, v777, v777⟩,
  ⟨12872942998, 12872943000, v795, v795⟩,
  ⟨12873547181, 12873547183, v807, v807⟩,
  ⟨12874396366, 12874396368, v824, v824⟩,
  ⟨12875294158, 12875294160, v842, v842⟩,
  ⟨12876365648, 12876365650, v864, v864⟩,
  ⟨12877202187, 12877202189, v881, v881⟩]
def setOfPairs5 : List Pair := [
  ⟨12877611243, 12877611245, v890, v890⟩,
  ⟨12878762747, 12878762749, v913, v913⟩,
  ⟨12879853672, 12879853674, v935, v935⟩,
  ⟨12880774146, 12880774148, v954, v954⟩,
  ⟨12881444650, 12881444652, v967, v967⟩,
  ⟨12882621235, 12882621237, v991, v991⟩,
  ⟨12883508525, 12883508527, v1009, v1009⟩,
  ⟨12884422780, 12884422782, v1028, v1028⟩,
  ⟨12884692201, 12884692203, v1034, v1034⟩,
  ⟨12885443942, 12885443944, v1049, v1049⟩]
def setOfPairs6 : List Pair := [
  ⟨12886295461, 12886295463, v1066, v1066⟩,
  ⟨12887697359, 12887697361, v1095, v1095⟩,
  ⟨12888227926, 12888227928, v1106, v1106⟩,
  ⟨12889633764, 12889633766, v1134, v1134⟩,
  ⟨12890353848, 12890353850, v1149, v1149⟩,
  ⟨12891309574, 12891309576, v1168, v1168⟩,
  ⟨12891814899, 12891814901, v1178, v1178⟩,
  ⟨12892863643, 12892863645, v1200, v1200⟩,
  ⟨12893471562, 12893471564, v1212, v1212⟩,
  ⟨12894609336, 12894609338, v1235, v1235⟩]
def setOfPairs7 : List Pair := [
  ⟨12895576870, 12895576872, v1255, v1255⟩,
  ⟨12896035364, 12896035366, v1264, v1264⟩,
  ⟨12896865628, 12896865630, v1281, v1281⟩,
  ⟨12897900419, 12897900421, v1302, v1302⟩,
  ⟨12898532171, 12898532173, v1315, v1315⟩,
  ⟨12900475030, 12900475032, v1355, v1355⟩,
  ⟨12900887457, 12900887459, v1363, v1363⟩,
  ⟨12901481900, 12901481902, v1375, v1375⟩,
  ⟨12902340685, 12902340687, v1393, v1393⟩,
  ⟨12903142572, 12903142574, v1409, v1409⟩]
def setOfPairs8 : List Pair := [
  ⟨12904189548, 12904189550, v1430, v1430⟩,
  ⟨12904620394, 12904620396, v1439, v1439⟩,
  ⟨12905515024, 12905515026, v1457, v1457⟩,
  ⟨12906604056, 12906604058, v1479, v1479⟩,
  ⟨12907670895, 12907670897, v1501, v1501⟩,
  ⟨12908926206, 12908926208, v1527, v1527⟩,
  ⟨12909149614, 12909149616, v1531, v1531⟩,
  ⟨12910058150, 12910058152, v1550, v1550⟩,
  ⟨12911186829, 12911186831, v1573, v1573⟩,
  ⟨12912105806, 12912105808, v1591, v1591⟩]
def setOfPairs9 : List Pair := [
  ⟨12912830917, 12912830919, v1606, v1606⟩,
  ⟨12913782034, 12913782036, v1625, v1625⟩,
  ⟨12914350388, 12914350390, v1637, v1637⟩,
  ⟨12915034613, 12915034615, v1651, v1651⟩,
  ⟨12915975157, 12915975159, v1670, v1670⟩,
  ⟨12916935971, 12916935973, v1690, v1690⟩,
  ⟨12918497455, 12918497457, v1721, v1721⟩,
  ⟨12918824156, 12918824158, v1728, v1728⟩,
  ⟨12920114662, 12920114664, v1754, v1754⟩,
  ⟨12920987935, 12920987937, v1772, v1772⟩]
def setOfPairs10 : List Pair := [
  ⟨12921283254, 12921283256, v1778, v1778⟩,
  ⟨12922063230, 12922063232, v1794, v1794⟩,
  ⟨12922930568, 12922930570, v1812, v1812⟩,
  ⟨12924157602, 12924157604, v1836, v1836⟩,
  ⟨12925023295, 12925023297, v1854, v1854⟩,
  ⟨12925829752, 12925829754, v1871, v1871⟩,
  ⟨12926180102, 12926180104, v1878, v1878⟩,
  ⟨12927872094, 12927872096, v1912, v1912⟩,
  ⟨12928515384, 12928515386, v1925, v1925⟩,
  ⟨12929357598, 12929357600, v1942, v1942⟩]
def setOfPairs11 : List Pair := [
  ⟨12930295408, 12930295410, v1961, v1961⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110]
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

def raw : List (Nat × Nat) := [(12835068560,12835068562),
  (12835330753,12835330755),
  (12836494114,12836494116),
  (12836837937,12836837939),
  (12837936182,12837936184),
  (12838450522,12838450524),
  (12839859015,12839859017),
  (12840269390,12840269392),
  (12841677128,12841677130),
  (12842676851,12842676853),
  (12843517786,12843517788),
  (12844201056,12844201058),
  (12844431411,12844431413),
  (12846170361,12846170363),
  (12846906055,12846906057),
  (12847571727,12847571729),
  (12848105246,12848105248),
  (12849219002,12849219004),
  (12849671729,12849671731),
  (12851279592,12851279594),
  (12852023519,12852023521),
  (12853115348,12853115350),
  (12854063141,12854063143),
  (12854473570,12854473572),
  (12855373491,12855373493),
  (12856140012,12856140014),
  (12856888953,12856888955),
  (12857774647,12857774649),
  (12858874138,12858874140),
  (12860010199,12860010201),
  (12860452663,12860452665),
  (12861452680,12861452682),
  (12862595042,12862595044),
  (12863257528,12863257530),
  (12864421285,12864421287),
  (12865108487,12865108489),
  (12865481287,12865481289),
  (12866970457,12866970459),
  (12867413853,12867413855),
  (12867956384,12867956386),
  (12868863227,12868863229),
  (12870652312,12870652314),
  (12871433902,12871433904),
  (12872057242,12872057244),
  (12872942998,12872943000),
  (12873547181,12873547183),
  (12874396366,12874396368),
  (12875294158,12875294160),
  (12876365648,12876365650),
  (12877202187,12877202189),
  (12877611243,12877611245),
  (12878762747,12878762749),
  (12879853672,12879853674),
  (12880774146,12880774148),
  (12881444650,12881444652),
  (12882621235,12882621237),
  (12883508525,12883508527),
  (12884422780,12884422782),
  (12884692201,12884692203),
  (12885443942,12885443944),
  (12886295461,12886295463),
  (12887697359,12887697361),
  (12888227926,12888227928),
  (12889633764,12889633766),
  (12890353848,12890353850),
  (12891309574,12891309576),
  (12891814899,12891814901),
  (12892863643,12892863645),
  (12893471562,12893471564),
  (12894609336,12894609338),
  (12895576870,12895576872),
  (12896035364,12896035366),
  (12896865628,12896865630),
  (12897900419,12897900421),
  (12898532171,12898532173),
  (12900475030,12900475032),
  (12900887457,12900887459),
  (12901481900,12901481902),
  (12902340685,12902340687),
  (12903142572,12903142574),
  (12904189548,12904189550),
  (12904620394,12904620396),
  (12905515024,12905515026),
  (12906604056,12906604058),
  (12907670895,12907670897),
  (12908926206,12908926208),
  (12909149614,12909149616),
  (12910058150,12910058152),
  (12911186829,12911186831),
  (12912105806,12912105808),
  (12912830917,12912830919),
  (12913782034,12913782036),
  (12914350388,12914350390),
  (12915034613,12915034615),
  (12915975157,12915975159),
  (12916935971,12916935973),
  (12918497455,12918497457),
  (12918824156,12918824158),
  (12920114662,12920114664),
  (12920987935,12920987937),
  (12921283254,12921283256),
  (12922063230,12922063232),
  (12922930568,12922930570),
  (12924157602,12924157604),
  (12925023295,12925023297),
  (12925829752,12925829754),
  (12926180102,12926180104),
  (12927872094,12927872096),
  (12928515384,12928515386),
  (12929357598,12929357600),
  (12930295408,12930295410)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G12240.ClosedWindow
