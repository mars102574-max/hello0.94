import Psi094.EM.G9572.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G9572.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G9572.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G9572 Generated.Psi094.EM.G9572.Core Generated.Psi094.EM.G9572.Phase3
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


def anc := _root_.Psi094.Tail.anchor 7 11
open Generated.Psi094.EM.G9572.Stencil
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
  ⟨10038197174, 10038197176, v39, v39⟩,
  ⟨10039339475, 10039339477, v62, v62⟩,
  ⟨10040282548, 10040282550, v81, v81⟩,
  ⟨10040773383, 10040773385, v91, v91⟩,
  ⟨10041692384, 10041692386, v110, v110⟩,
  ⟨10042697549, 10042697551, v130, v130⟩,
  ⟨10043347192, 10043347194, v144, v144⟩,
  ⟨10044050439, 10044050441, v158, v158⟩,
  ⟨10044780919, 10044780921, v173, v173⟩,
  ⟨10046538025, 10046538027, v209, v209⟩]
def setOfPairs1 : List Pair := [
  ⟨10047260124, 10047260126, v223, v223⟩,
  ⟨10048012038, 10048012040, v238, v238⟩,
  ⟨10049015970, 10049015972, v259, v259⟩,
  ⟨10049723652, 10049723654, v273, v273⟩,
  ⟨10050750972, 10050750974, v294, v294⟩,
  ⟨10051917167, 10051917169, v318, v318⟩,
  ⟨10052249554, 10052249556, v325, v325⟩,
  ⟨10053307894, 10053307896, v346, v346⟩,
  ⟨10054336430, 10054336432, v367, v367⟩,
  ⟨10054688252, 10054688254, v374, v374⟩]
def setOfPairs2 : List Pair := [
  ⟨10055787782, 10055787784, v397, v397⟩,
  ⟨10057221479, 10057221481, v426, v426⟩,
  ⟨10058077591, 10058077593, v443, v443⟩,
  ⟨10059204714, 10059204716, v466, v466⟩,
  ⟨10059943945, 10059943947, v481, v481⟩,
  ⟨10060490530, 10060490532, v492, v492⟩,
  ⟨10061074436, 10061074438, v504, v504⟩,
  ⟨10062128684, 10062128686, v526, v526⟩,
  ⟨10063540645, 10063540647, v554, v554⟩,
  ⟨10063832250, 10063832252, v560, v560⟩]
def setOfPairs3 : List Pair := [
  ⟨10065035834, 10065035836, v585, v585⟩,
  ⟨10065752227, 10065752229, v599, v599⟩,
  ⟨10067402916, 10067402918, v633, v633⟩,
  ⟨10067770397, 10067770399, v640, v640⟩,
  ⟨10068398390, 10068398392, v653, v653⟩,
  ⟨10069881462, 10069881464, v683, v683⟩,
  ⟨10070642870, 10070642872, v699, v699⟩,
  ⟨10071395617, 10071395619, v714, v714⟩,
  ⟨10072106289, 10072106291, v729, v729⟩,
  ⟨10072839777, 10072839779, v744, v744⟩]
def setOfPairs4 : List Pair := [
  ⟨10073615988, 10073615990, v759, v759⟩,
  ⟨10074756422, 10074756424, v783, v783⟩,
  ⟨10076375283, 10076375285, v816, v816⟩,
  ⟨10077036364, 10077036366, v829, v829⟩,
  ⟨10077657180, 10077657182, v842, v842⟩,
  ⟨10078562169, 10078562171, v860, v860⟩,
  ⟨10079548315, 10079548317, v880, v880⟩,
  ⟨10080137209, 10080137211, v892, v892⟩,
  ⟨10081274243, 10081274245, v915, v915⟩,
  ⟨10081839011, 10081839013, v927, v927⟩]
def setOfPairs5 : List Pair := [
  ⟨10083190832, 10083190834, v954, v954⟩,
  ⟨10083711114, 10083711116, v965, v965⟩,
  ⟨10084901519, 10084901521, v989, v989⟩,
  ⟨10085358950, 10085358952, v998, v998⟩,
  ⟨10086947390, 10086947392, v1031, v1031⟩,
  ⟨10088047254, 10088047256, v1053, v1053⟩,
  ⟨10088523506, 10088523508, v1063, v1063⟩,
  ⟨10089143894, 10089143896, v1075, v1075⟩,
  ⟨10090405325, 10090405327, v1101, v1101⟩,
  ⟨10090843664, 10090843666, v1110, v1110⟩]
def setOfPairs6 : List Pair := [
  ⟨10091636923, 10091636925, v1126, v1126⟩,
  ⟨10092776862, 10092776864, v1149, v1149⟩,
  ⟨10093608856, 10093608858, v1166, v1166⟩,
  ⟨10095072035, 10095072037, v1196, v1196⟩,
  ⟨10095925355, 10095925357, v1213, v1213⟩,
  ⟨10096543452, 10096543454, v1226, v1226⟩,
  ⟨10097497856, 10097497858, v1245, v1245⟩,
  ⟨10098103514, 10098103516, v1258, v1258⟩,
  ⟨10099129276, 10099129278, v1278, v1278⟩,
  ⟨10100473609, 10100473611, v1306, v1306⟩]
def setOfPairs7 : List Pair := [
  ⟨10101049151, 10101049153, v1318, v1318⟩,
  ⟨10101551183, 10101551185, v1328, v1328⟩,
  ⟨10102269699, 10102269701, v1342, v1342⟩,
  ⟨10103713157, 10103713159, v1372, v1372⟩,
  ⟨10104693001, 10104693003, v1392, v1392⟩,
  ⟨10105794676, 10105794678, v1414, v1414⟩,
  ⟨10106525680, 10106525682, v1429, v1429⟩,
  ⟨10107643884, 10107643886, v1452, v1452⟩,
  ⟨10108211436, 10108211438, v1463, v1463⟩,
  ⟨10108972694, 10108972696, v1479, v1479⟩]
def setOfPairs8 : List Pair := [
  ⟨10109606352, 10109606354, v1492, v1492⟩,
  ⟨10110550758, 10110550760, v1511, v1511⟩,
  ⟨10112101525, 10112101527, v1542, v1542⟩,
  ⟨10112309972, 10112309974, v1547, v1547⟩,
  ⟨10113796542, 10113796544, v1577, v1577⟩,
  ⟨10114599329, 10114599331, v1593, v1593⟩,
  ⟨10115279350, 10115279352, v1607, v1607⟩,
  ⟨10116427283, 10116427285, v1630, v1630⟩,
  ⟨10117283186, 10117283188, v1648, v1648⟩,
  ⟨10118441339, 10118441341, v1671, v1671⟩]
def setOfPairs9 : List Pair := [
  ⟨10118605088, 10118605090, v1675, v1675⟩,
  ⟨10119806056, 10119806058, v1699, v1699⟩,
  ⟨10120720763, 10120720765, v1718, v1718⟩,
  ⟨10121420171, 10121420173, v1732, v1732⟩,
  ⟨10121919724, 10121919726, v1742, v1742⟩,
  ⟨10123962844, 10123962846, v1784, v1784⟩,
  ⟨10124704079, 10124704081, v1799, v1799⟩,
  ⟨10125583744, 10125583746, v1817, v1817⟩,
  ⟨10126104800, 10126104802, v1827, v1827⟩,
  ⟨10126754648, 10126754650, v1841, v1841⟩]
def setOfPairs10 : List Pair := [
  ⟨10127965607, 10127965609, v1865, v1865⟩,
  ⟨10128863648, 10128863650, v1883, v1883⟩,
  ⟨10129457019, 10129457021, v1895, v1895⟩,
  ⟨10130682316, 10130682318, v1920, v1920⟩,
  ⟨10131297099, 10131297101, v1933, v1933⟩,
  ⟨10132479821, 10132479823, v1957, v1957⟩,
  ⟨10133313763, 10133313765, v1974, v1974⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106]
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

def raw : List (Nat × Nat) := [(10038197174,10038197176),
  (10039339475,10039339477),
  (10040282548,10040282550),
  (10040773383,10040773385),
  (10041692384,10041692386),
  (10042697549,10042697551),
  (10043347192,10043347194),
  (10044050439,10044050441),
  (10044780919,10044780921),
  (10046538025,10046538027),
  (10047260124,10047260126),
  (10048012038,10048012040),
  (10049015970,10049015972),
  (10049723652,10049723654),
  (10050750972,10050750974),
  (10051917167,10051917169),
  (10052249554,10052249556),
  (10053307894,10053307896),
  (10054336430,10054336432),
  (10054688252,10054688254),
  (10055787782,10055787784),
  (10057221479,10057221481),
  (10058077591,10058077593),
  (10059204714,10059204716),
  (10059943945,10059943947),
  (10060490530,10060490532),
  (10061074436,10061074438),
  (10062128684,10062128686),
  (10063540645,10063540647),
  (10063832250,10063832252),
  (10065035834,10065035836),
  (10065752227,10065752229),
  (10067402916,10067402918),
  (10067770397,10067770399),
  (10068398390,10068398392),
  (10069881462,10069881464),
  (10070642870,10070642872),
  (10071395617,10071395619),
  (10072106289,10072106291),
  (10072839777,10072839779),
  (10073615988,10073615990),
  (10074756422,10074756424),
  (10076375283,10076375285),
  (10077036364,10077036366),
  (10077657180,10077657182),
  (10078562169,10078562171),
  (10079548315,10079548317),
  (10080137209,10080137211),
  (10081274243,10081274245),
  (10081839011,10081839013),
  (10083190832,10083190834),
  (10083711114,10083711116),
  (10084901519,10084901521),
  (10085358950,10085358952),
  (10086947390,10086947392),
  (10088047254,10088047256),
  (10088523506,10088523508),
  (10089143894,10089143896),
  (10090405325,10090405327),
  (10090843664,10090843666),
  (10091636923,10091636925),
  (10092776862,10092776864),
  (10093608856,10093608858),
  (10095072035,10095072037),
  (10095925355,10095925357),
  (10096543452,10096543454),
  (10097497856,10097497858),
  (10098103514,10098103516),
  (10099129276,10099129278),
  (10100473609,10100473611),
  (10101049151,10101049153),
  (10101551183,10101551185),
  (10102269699,10102269701),
  (10103713157,10103713159),
  (10104693001,10104693003),
  (10105794676,10105794678),
  (10106525680,10106525682),
  (10107643884,10107643886),
  (10108211436,10108211438),
  (10108972694,10108972696),
  (10109606352,10109606354),
  (10110550758,10110550760),
  (10112101525,10112101527),
  (10112309972,10112309974),
  (10113796542,10113796544),
  (10114599329,10114599331),
  (10115279350,10115279352),
  (10116427283,10116427285),
  (10117283186,10117283188),
  (10118441339,10118441341),
  (10118605088,10118605090),
  (10119806056,10119806058),
  (10120720763,10120720765),
  (10121420171,10121420173),
  (10121919724,10121919726),
  (10123962844,10123962846),
  (10124704079,10124704081),
  (10125583744,10125583746),
  (10126104800,10126104802),
  (10126754648,10126754650),
  (10127965607,10127965609),
  (10128863648,10128863650),
  (10129457019,10129457021),
  (10130682316,10130682318),
  (10131297099,10131297101),
  (10132479821,10132479823),
  (10133313763,10133313765)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .low ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G9572.ClosedWindow
