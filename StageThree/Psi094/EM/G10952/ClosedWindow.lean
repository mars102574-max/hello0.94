import Psi094.EM.G10952.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G10952.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G10952.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G10952 Generated.Psi094.EM.G10952.Core Generated.Psi094.EM.G10952.Phase3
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


def anc := _root_.Psi094.Tail.anchor 9 10
open Generated.Psi094.EM.G10952.Stencil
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
  ⟨11484593954, 11484593956, v26, v26⟩,
  ⟨11485823513, 11485823515, v51, v51⟩,
  ⟨11486146605, 11486146607, v57, v57⟩,
  ⟨11486943927, 11486943929, v74, v74⟩,
  ⟨11488138786, 11488138788, v98, v98⟩,
  ⟨11488681811, 11488681813, v109, v109⟩,
  ⟨11489136676, 11489136678, v118, v118⟩,
  ⟨11490381388, 11490381390, v144, v144⟩,
  ⟨11491839114, 11491839116, v173, v173⟩,
  ⟨11492749848, 11492749850, v192, v192⟩]
def setOfPairs1 : List Pair := [
  ⟨11493540811, 11493540813, v208, v208⟩,
  ⟨11493782070, 11493782072, v213, v213⟩,
  ⟨11495247996, 11495247998, v243, v243⟩,
  ⟨11495861846, 11495861848, v255, v255⟩,
  ⟨11497003181, 11497003183, v278, v278⟩,
  ⟨11497492699, 11497492701, v288, v288⟩,
  ⟨11498450388, 11498450390, v308, v308⟩,
  ⟨11499412166, 11499412168, v327, v327⟩,
  ⟨11500142864, 11500142866, v342, v342⟩,
  ⟨11500824777, 11500824779, v356, v356⟩]
def setOfPairs2 : List Pair := [
  ⟨11502389387, 11502389389, v388, v388⟩,
  ⟨11503320342, 11503320344, v407, v407⟩,
  ⟨11504075918, 11504075920, v422, v422⟩,
  ⟨11505079418, 11505079420, v443, v443⟩,
  ⟨11505471809, 11505471811, v451, v451⟩,
  ⟨11506343291, 11506343293, v468, v468⟩,
  ⟨11506994896, 11506994898, v482, v482⟩,
  ⟨11508228546, 11508228548, v507, v507⟩,
  ⟨11509214731, 11509214733, v527, v527⟩,
  ⟨11509795869, 11509795871, v539, v539⟩]
def setOfPairs3 : List Pair := [
  ⟨11511055343, 11511055345, v564, v564⟩,
  ⟨11511963081, 11511963083, v583, v583⟩,
  ⟨11512953729, 11512953731, v603, v603⟩,
  ⟨11513612474, 11513612476, v616, v616⟩,
  ⟨11514129426, 11514129428, v627, v627⟩,
  ⟨11515838010, 11515838012, v661, v661⟩,
  ⟨11516296658, 11516296660, v671, v671⟩,
  ⟨11516953836, 11516953838, v684, v684⟩,
  ⟨11517615576, 11517615578, v698, v698⟩,
  ⟨11518518575, 11518518577, v716, v716⟩]
def setOfPairs4 : List Pair := [
  ⟨11519469243, 11519469245, v735, v735⟩,
  ⟨11521023468, 11521023470, v767, v767⟩,
  ⟨11521939958, 11521939960, v786, v786⟩,
  ⟨11522359368, 11522359370, v794, v794⟩,
  ⟨11523543633, 11523543635, v818, v818⟩,
  ⟨11524134196, 11524134198, v830, v830⟩,
  ⟨11524828524, 11524828526, v844, v844⟩,
  ⟨11525809285, 11525809287, v864, v864⟩,
  ⟨11526765042, 11526765044, v884, v884⟩,
  ⟨11527460989, 11527460991, v898, v898⟩]
def setOfPairs5 : List Pair := [
  ⟨11528610071, 11528610073, v921, v921⟩,
  ⟨11529455580, 11529455582, v939, v939⟩,
  ⟨11530396831, 11530396833, v958, v958⟩,
  ⟨11530966876, 11530966878, v969, v969⟩,
  ⟨11532528238, 11532528240, v1001, v1001⟩,
  ⟨11533321064, 11533321066, v1017, v1017⟩,
  ⟨11533896505, 11533896507, v1029, v1029⟩,
  ⟨11534654611, 11534654613, v1044, v1044⟩,
  ⟨11535477733, 11535477735, v1061, v1061⟩,
  ⟨11536395793, 11536395795, v1080, v1080⟩]
def setOfPairs6 : List Pair := [
  ⟨11537199151, 11537199153, v1096, v1096⟩,
  ⟨11537779044, 11537779046, v1108, v1108⟩,
  ⟨11539348434, 11539348436, v1140, v1140⟩,
  ⟨11540521669, 11540521671, v1164, v1164⟩,
  ⟨11541111991, 11541111993, v1176, v1176⟩,
  ⟨11541846926, 11541846928, v1191, v1191⟩,
  ⟨11542644453, 11542644455, v1207, v1207⟩,
  ⟨11543345590, 11543345592, v1221, v1221⟩,
  ⟨11544622158, 11544622160, v1247, v1247⟩,
  ⟨11545190825, 11545190827, v1259, v1259⟩]
def setOfPairs7 : List Pair := [
  ⟨11546539498, 11546539500, v1286, v1286⟩,
  ⟨11546831672, 11546831674, v1292, v1292⟩,
  ⟨11547333451, 11547333453, v1302, v1302⟩,
  ⟨11549087502, 11549087504, v1338, v1338⟩,
  ⟨11549811416, 11549811418, v1353, v1353⟩,
  ⟨11550875233, 11550875235, v1374, v1374⟩,
  ⟨11551668337, 11551668339, v1390, v1390⟩,
  ⟨11552581867, 11552581869, v1409, v1409⟩,
  ⟨11553450529, 11553450531, v1427, v1427⟩,
  ⟨11554082583, 11554082585, v1440, v1440⟩]
def setOfPairs8 : List Pair := [
  ⟨11554621322, 11554621324, v1451, v1451⟩,
  ⟨11555450551, 11555450553, v1467, v1467⟩,
  ⟨11556892430, 11556892432, v1497, v1497⟩,
  ⟨11557870452, 11557870454, v1517, v1517⟩,
  ⟨11558412797, 11558412799, v1528, v1528⟩,
  ⟨11559860118, 11559860120, v1557, v1557⟩,
  ⟨11560350999, 11560351001, v1567, v1567⟩,
  ⟨11561068891, 11561068893, v1582, v1582⟩,
  ⟨11562269584, 11562269586, v1606, v1606⟩,
  ⟨11563100699, 11563100701, v1623, v1623⟩]
def setOfPairs9 : List Pair := [
  ⟨11563721923, 11563721925, v1636, v1636⟩,
  ⟨11564799371, 11564799373, v1658, v1658⟩,
  ⟨11565413487, 11565413489, v1670, v1670⟩,
  ⟨11566256375, 11566256377, v1687, v1687⟩,
  ⟨11567018781, 11567018783, v1703, v1703⟩,
  ⟨11568318278, 11568318280, v1729, v1729⟩,
  ⟨11569787063, 11569787065, v1759, v1759⟩,
  ⟨11570407625, 11570407627, v1772, v1772⟩,
  ⟨11570821668, 11570821670, v1780, v1780⟩,
  ⟨11571749801, 11571749803, v1799, v1799⟩]
def setOfPairs10 : List Pair := [
  ⟨11572366209, 11572366211, v1812, v1812⟩,
  ⟨11573685181, 11573685183, v1838, v1838⟩,
  ⟨11574235651, 11574235653, v1850, v1850⟩,
  ⟨11575144996, 11575144998, v1868, v1868⟩,
  ⟨11576026620, 11576026622, v1886, v1886⟩,
  ⟨11577270540, 11577270542, v1911, v1911⟩,
  ⟨11578093912, 11578093914, v1928, v1928⟩,
  ⟨11578817778, 11578817780, v1943, v1943⟩,
  ⟨11579739123, 11579739125, v1962, v1962⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108]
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

def raw : List (Nat × Nat) := [(11484593954,11484593956),
  (11485823513,11485823515),
  (11486146605,11486146607),
  (11486943927,11486943929),
  (11488138786,11488138788),
  (11488681811,11488681813),
  (11489136676,11489136678),
  (11490381388,11490381390),
  (11491839114,11491839116),
  (11492749848,11492749850),
  (11493540811,11493540813),
  (11493782070,11493782072),
  (11495247996,11495247998),
  (11495861846,11495861848),
  (11497003181,11497003183),
  (11497492699,11497492701),
  (11498450388,11498450390),
  (11499412166,11499412168),
  (11500142864,11500142866),
  (11500824777,11500824779),
  (11502389387,11502389389),
  (11503320342,11503320344),
  (11504075918,11504075920),
  (11505079418,11505079420),
  (11505471809,11505471811),
  (11506343291,11506343293),
  (11506994896,11506994898),
  (11508228546,11508228548),
  (11509214731,11509214733),
  (11509795869,11509795871),
  (11511055343,11511055345),
  (11511963081,11511963083),
  (11512953729,11512953731),
  (11513612474,11513612476),
  (11514129426,11514129428),
  (11515838010,11515838012),
  (11516296658,11516296660),
  (11516953836,11516953838),
  (11517615576,11517615578),
  (11518518575,11518518577),
  (11519469243,11519469245),
  (11521023468,11521023470),
  (11521939958,11521939960),
  (11522359368,11522359370),
  (11523543633,11523543635),
  (11524134196,11524134198),
  (11524828524,11524828526),
  (11525809285,11525809287),
  (11526765042,11526765044),
  (11527460989,11527460991),
  (11528610071,11528610073),
  (11529455580,11529455582),
  (11530396831,11530396833),
  (11530966876,11530966878),
  (11532528238,11532528240),
  (11533321064,11533321066),
  (11533896505,11533896507),
  (11534654611,11534654613),
  (11535477733,11535477735),
  (11536395793,11536395795),
  (11537199151,11537199153),
  (11537779044,11537779046),
  (11539348434,11539348436),
  (11540521669,11540521671),
  (11541111991,11541111993),
  (11541846926,11541846928),
  (11542644453,11542644455),
  (11543345590,11543345592),
  (11544622158,11544622160),
  (11545190825,11545190827),
  (11546539498,11546539500),
  (11546831672,11546831674),
  (11547333451,11547333453),
  (11549087502,11549087504),
  (11549811416,11549811418),
  (11550875233,11550875235),
  (11551668337,11551668339),
  (11552581867,11552581869),
  (11553450529,11553450531),
  (11554082583,11554082585),
  (11554621322,11554621324),
  (11555450551,11555450553),
  (11556892430,11556892432),
  (11557870452,11557870454),
  (11558412797,11558412799),
  (11559860118,11559860120),
  (11560350999,11560351001),
  (11561068891,11561068893),
  (11562269584,11562269586),
  (11563100699,11563100701),
  (11563721923,11563721925),
  (11564799371,11564799373),
  (11565413487,11565413489),
  (11566256375,11566256377),
  (11567018781,11567018783),
  (11568318278,11568318280),
  (11569787063,11569787065),
  (11570407625,11570407627),
  (11570821668,11570821670),
  (11571749801,11571749803),
  (11572366209,11572366211),
  (11573685181,11573685183),
  (11574235651,11574235653),
  (11575144996,11575144998),
  (11576026620,11576026622),
  (11577270540,11577270542),
  (11578093912,11578093914),
  (11578817778,11578817780),
  (11579739123,11579739125)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G10952.ClosedWindow
