import Psi094.EM.G11596.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G11596.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G11596.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G11596 Generated.Psi094.EM.G11596.Core Generated.Psi094.EM.G11596.Phase3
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


def anc := _root_.Psi094.Tail.anchor 6 12
open Generated.Psi094.EM.G11596.Stencil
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
  ⟨12159787590, 12159787592, v24, v24⟩,
  ⟨12160619622, 12160619624, v41, v41⟩,
  ⟨12161160664, 12161160666, v52, v52⟩,
  ⟨12162907917, 12162907919, v87, v87⟩,
  ⟨12163098513, 12163098515, v91, v91⟩,
  ⟨12164273162, 12164273164, v115, v115⟩,
  ⟨12164597666, 12164597668, v122, v122⟩,
  ⟨12165609267, 12165609269, v142, v142⟩,
  ⟨12166916719, 12166916721, v169, v169⟩,
  ⟨12167743177, 12167743179, v186, v186⟩]
def setOfPairs1 : List Pair := [
  ⟨12169016109, 12169016111, v212, v212⟩,
  ⟨12169475126, 12169475128, v221, v221⟩,
  ⟨12170561225, 12170561227, v243, v243⟩,
  ⟨12171093089, 12171093091, v254, v254⟩,
  ⟨12171909309, 12171909311, v271, v271⟩,
  ⟨12172902947, 12172902949, v291, v291⟩,
  ⟨12173250532, 12173250534, v298, v298⟩,
  ⟨12174536447, 12174536449, v324, v324⟩,
  ⟨12175887736, 12175887738, v352, v352⟩,
  ⟨12176575055, 12176575057, v366, v366⟩]
def setOfPairs2 : List Pair := [
  ⟨12177293117, 12177293119, v380, v380⟩,
  ⟨12178179677, 12178179679, v398, v398⟩,
  ⟨12179194160, 12179194162, v419, v419⟩,
  ⟨12180065064, 12180065066, v437, v437⟩,
  ⟨12180906747, 12180906749, v454, v454⟩,
  ⟨12181670978, 12181670980, v469, v469⟩,
  ⟨12182308862, 12182308864, v482, v482⟩,
  ⟨12183645616, 12183645618, v509, v509⟩,
  ⟨12184005846, 12184005848, v517, v517⟩,
  ⟨12184543860, 12184543862, v528, v528⟩]
def setOfPairs3 : List Pair := [
  ⟨12186493881, 12186493883, v567, v567⟩,
  ⟨12187278011, 12187278013, v583, v583⟩,
  ⟨12188010237, 12188010239, v598, v598⟩,
  ⟨12189065676, 12189065678, v620, v620⟩,
  ⟨12189354028, 12189354030, v626, v626⟩,
  ⟨12190234252, 12190234254, v643, v643⟩,
  ⟨12191110918, 12191110920, v661, v661⟩,
  ⟨12192247598, 12192247600, v684, v684⟩,
  ⟨12193010320, 12193010322, v700, v700⟩,
  ⟨12193795385, 12193795387, v716, v716⟩]
def setOfPairs4 : List Pair := [
  ⟨12194652460, 12194652462, v733, v733⟩,
  ⟨12196009450, 12196009452, v761, v761⟩,
  ⟨12196646278, 12196646280, v774, v774⟩,
  ⟨12197547802, 12197547804, v792, v792⟩,
  ⟨12198190699, 12198190701, v805, v805⟩,
  ⟨12199691736, 12199691738, v836, v836⟩,
  ⟨12200326566, 12200326568, v849, v849⟩,
  ⟨12200667740, 12200667742, v856, v856⟩,
  ⟨12201506910, 12201506912, v873, v873⟩,
  ⟨12202362508, 12202362510, v890, v890⟩]
def setOfPairs5 : List Pair := [
  ⟨12203276645, 12203276647, v909, v909⟩,
  ⟨12204791507, 12204791509, v940, v940⟩,
  ⟨12205412780, 12205412782, v952, v952⟩,
  ⟨12206635219, 12206635221, v977, v977⟩,
  ⟨12207124244, 12207124246, v987, v987⟩,
  ⟨12207941425, 12207941427, v1004, v1004⟩,
  ⟨12208845455, 12208845457, v1022, v1022⟩,
  ⟨12209518558, 12209518560, v1036, v1036⟩,
  ⟨12210533256, 12210533258, v1056, v1056⟩,
  ⟨12211575314, 12211575316, v1078, v1078⟩]
def setOfPairs6 : List Pair := [
  ⟨12212111915, 12212111917, v1089, v1089⟩,
  ⟨12213132582, 12213132584, v1109, v1109⟩,
  ⟨12213997600, 12213997602, v1127, v1127⟩,
  ⟨12214740974, 12214740976, v1142, v1142⟩,
  ⟨12216272141, 12216272143, v1173, v1173⟩,
  ⟨12217197731, 12217197733, v1192, v1192⟩,
  ⟨12217683522, 12217683524, v1202, v1202⟩,
  ⟨12218247631, 12218247633, v1213, v1213⟩,
  ⟨12219309532, 12219309534, v1235, v1235⟩,
  ⟨12220362191, 12220362193, v1256, v1256⟩]
def setOfPairs7 : List Pair := [
  ⟨12220585640, 12220585642, v1261, v1261⟩,
  ⟨12221696946, 12221696948, v1284, v1284⟩,
  ⟨12222698435, 12222698437, v1304, v1304⟩,
  ⟨12224091587, 12224091589, v1332, v1332⟩,
  ⟨12224885912, 12224885914, v1348, v1348⟩,
  ⟨12225743786, 12225743788, v1366, v1366⟩,
  ⟨12225933361, 12225933363, v1370, v1370⟩,
  ⟨12227413975, 12227413977, v1400, v1400⟩,
  ⟨12228046903, 12228046905, v1413, v1413⟩,
  ⟨12229064228, 12229064230, v1433, v1433⟩]
def setOfPairs8 : List Pair := [
  ⟨12229987882, 12229987884, v1452, v1452⟩,
  ⟨12230620285, 12230620287, v1465, v1465⟩,
  ⟨12231063756, 12231063758, v1474, v1474⟩,
  ⟨12232236673, 12232236675, v1498, v1498⟩,
  ⟨12233513544, 12233513546, v1524, v1524⟩,
  ⟨12234383969, 12234383971, v1542, v1542⟩,
  ⟨12235397351, 12235397353, v1562, v1562⟩,
  ⟨12236156840, 12236156842, v1578, v1578⟩,
  ⟨12237095661, 12237095663, v1597, v1597⟩,
  ⟨12237702747, 12237702749, v1609, v1609⟩]
def setOfPairs9 : List Pair := [
  ⟨12238353540, 12238353542, v1622, v1622⟩,
  ⟨12238949752, 12238949754, v1635, v1635⟩,
  ⟨12240485946, 12240485948, v1666, v1666⟩,
  ⟨12241291948, 12241291950, v1682, v1682⟩,
  ⟨12241895545, 12241895547, v1695, v1695⟩,
  ⟨12243007648, 12243007650, v1717, v1717⟩,
  ⟨12244059859, 12244059861, v1739, v1739⟩,
  ⟨12244912916, 12244912918, v1756, v1756⟩,
  ⟨12245451483, 12245451485, v1767, v1767⟩,
  ⟨12246864752, 12246864754, v1796, v1796⟩]
def setOfPairs10 : List Pair := [
  ⟨12247293270, 12247293272, v1804, v1804⟩,
  ⟨12248196003, 12248196005, v1823, v1823⟩,
  ⟨12249234034, 12249234036, v1844, v1844⟩,
  ⟨12249500367, 12249500369, v1849, v1849⟩,
  ⟨12250690816, 12250690818, v1873, v1873⟩,
  ⟨12251233344, 12251233346, v1884, v1884⟩,
  ⟨12253270572, 12253270574, v1926, v1926⟩,
  ⟨12253679498, 12253679500, v1934, v1934⟩,
  ⟨12254658527, 12254658529, v1954, v1954⟩,
  ⟨12255139386, 12255139388, v1964, v1964⟩]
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

def raw : List (Nat × Nat) := [(12159787590,12159787592),
  (12160619622,12160619624),
  (12161160664,12161160666),
  (12162907917,12162907919),
  (12163098513,12163098515),
  (12164273162,12164273164),
  (12164597666,12164597668),
  (12165609267,12165609269),
  (12166916719,12166916721),
  (12167743177,12167743179),
  (12169016109,12169016111),
  (12169475126,12169475128),
  (12170561225,12170561227),
  (12171093089,12171093091),
  (12171909309,12171909311),
  (12172902947,12172902949),
  (12173250532,12173250534),
  (12174536447,12174536449),
  (12175887736,12175887738),
  (12176575055,12176575057),
  (12177293117,12177293119),
  (12178179677,12178179679),
  (12179194160,12179194162),
  (12180065064,12180065066),
  (12180906747,12180906749),
  (12181670978,12181670980),
  (12182308862,12182308864),
  (12183645616,12183645618),
  (12184005846,12184005848),
  (12184543860,12184543862),
  (12186493881,12186493883),
  (12187278011,12187278013),
  (12188010237,12188010239),
  (12189065676,12189065678),
  (12189354028,12189354030),
  (12190234252,12190234254),
  (12191110918,12191110920),
  (12192247598,12192247600),
  (12193010320,12193010322),
  (12193795385,12193795387),
  (12194652460,12194652462),
  (12196009450,12196009452),
  (12196646278,12196646280),
  (12197547802,12197547804),
  (12198190699,12198190701),
  (12199691736,12199691738),
  (12200326566,12200326568),
  (12200667740,12200667742),
  (12201506910,12201506912),
  (12202362508,12202362510),
  (12203276645,12203276647),
  (12204791507,12204791509),
  (12205412780,12205412782),
  (12206635219,12206635221),
  (12207124244,12207124246),
  (12207941425,12207941427),
  (12208845455,12208845457),
  (12209518558,12209518560),
  (12210533256,12210533258),
  (12211575314,12211575316),
  (12212111915,12212111917),
  (12213132582,12213132584),
  (12213997600,12213997602),
  (12214740974,12214740976),
  (12216272141,12216272143),
  (12217197731,12217197733),
  (12217683522,12217683524),
  (12218247631,12218247633),
  (12219309532,12219309534),
  (12220362191,12220362193),
  (12220585640,12220585642),
  (12221696946,12221696948),
  (12222698435,12222698437),
  (12224091587,12224091589),
  (12224885912,12224885914),
  (12225743786,12225743788),
  (12225933361,12225933363),
  (12227413975,12227413977),
  (12228046903,12228046905),
  (12229064228,12229064230),
  (12229987882,12229987884),
  (12230620285,12230620287),
  (12231063756,12231063758),
  (12232236673,12232236675),
  (12233513544,12233513546),
  (12234383969,12234383971),
  (12235397351,12235397353),
  (12236156840,12236156842),
  (12237095661,12237095663),
  (12237702747,12237702749),
  (12238353540,12238353542),
  (12238949752,12238949754),
  (12240485946,12240485948),
  (12241291948,12241291950),
  (12241895545,12241895547),
  (12243007648,12243007650),
  (12244059859,12244059861),
  (12244912916,12244912918),
  (12245451483,12245451485),
  (12246864752,12246864754),
  (12247293270,12247293272),
  (12248196003,12248196005),
  (12249234034,12249234036),
  (12249500367,12249500369),
  (12250690816,12250690818),
  (12251233344,12251233346),
  (12253270572,12253270574),
  (12253679498,12253679500),
  (12254658527,12254658529),
  (12255139386,12255139388)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G11596.ClosedWindow
