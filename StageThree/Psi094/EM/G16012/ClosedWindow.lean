import Psi094.EM.G16012.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G16012.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G16012.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G16012 Generated.Psi094.EM.G16012.Core Generated.Psi094.EM.G16012.Phase3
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


def anc := _root_.Psi094.Tail.anchor 18 5
open Generated.Psi094.EM.G16012.Stencil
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
  ⟨16790179585, 16790179587, v22, v22⟩,
  ⟨16790684062, 16790684064, v32, v32⟩,
  ⟨16791976955, 16791976957, v58, v58⟩,
  ⟨16792513605, 16792513607, v69, v69⟩,
  ⟨16793593596, 16793593598, v91, v91⟩,
  ⟨16794551512, 16794551514, v111, v111⟩,
  ⟨16794637061, 16794637063, v112, v112⟩,
  ⟨16796020699, 16796020701, v140, v140⟩,
  ⟨16797163036, 16797163038, v164, v164⟩,
  ⟨16798216854, 16798216856, v185, v185⟩]
def setOfPairs1 : List Pair := [
  ⟨16798389688, 16798389690, v189, v189⟩,
  ⟨16799763496, 16799763498, v217, v217⟩,
  ⟨16800087287, 16800087289, v223, v223⟩,
  ⟨16801120194, 16801120196, v244, v244⟩,
  ⟨16801889310, 16801889312, v260, v260⟩,
  ⟨16802471100, 16802471102, v272, v272⟩,
  ⟨16802951950, 16802951952, v281, v281⟩,
  ⟨16804787773, 16804787775, v319, v319⟩,
  ⟨16805588461, 16805588463, v335, v335⟩,
  ⟨16806179921, 16806179923, v347, v347⟩]
def setOfPairs2 : List Pair := [
  ⟨16807160180, 16807160182, v367, v367⟩,
  ⟨16807810754, 16807810756, v380, v380⟩,
  ⟨16808566544, 16808566546, v396, v396⟩,
  ⟨16809507366, 16809507368, v415, v415⟩,
  ⟨16810457179, 16810457181, v434, v434⟩,
  ⟨16811253455, 16811253457, v450, v450⟩,
  ⟨16811737710, 16811737712, v460, v460⟩,
  ⟨16812687818, 16812687820, v480, v480⟩,
  ⟨16813517516, 16813517518, v496, v496⟩,
  ⟨16814355763, 16814355765, v513, v513⟩]
def setOfPairs3 : List Pair := [
  ⟨16815531709, 16815531711, v537, v537⟩,
  ⟨16816374922, 16816374924, v555, v555⟩,
  ⟨16817473802, 16817473804, v577, v577⟩,
  ⟨16818170129, 16818170131, v591, v591⟩,
  ⟨16818865497, 16818865499, v605, v605⟩,
  ⟨16819151977, 16819151979, v611, v611⟩,
  ⟨16820083316, 16820083318, v630, v630⟩,
  ⟨16821225797, 16821225799, v653, v653⟩,
  ⟨16821989862, 16821989864, v669, v669⟩,
  ⟨16822977120, 16822977122, v689, v689⟩]
def setOfPairs4 : List Pair := [
  ⟨16823454700, 16823454702, v699, v699⟩,
  ⟨16825121812, 16825121814, v732, v732⟩,
  ⟨16825566826, 16825566828, v742, v742⟩,
  ⟨16826096477, 16826096479, v752, v752⟩,
  ⟨16827317282, 16827317284, v777, v777⟩,
  ⟨16827890055, 16827890057, v789, v789⟩,
  ⟨16829038769, 16829038771, v812, v812⟩,
  ⟨16829695576, 16829695578, v826, v826⟩,
  ⟨16830589072, 16830589074, v844, v844⟩,
  ⟨16830839956, 16830839958, v849, v849⟩]
def setOfPairs5 : List Pair := [
  ⟨16832026493, 16832026495, v873, v873⟩,
  ⟨16832475395, 16832475397, v882, v882⟩,
  ⟨16834185517, 16834185519, v917, v917⟩,
  ⟨16835171631, 16835171633, v937, v937⟩,
  ⟨16835816533, 16835816535, v950, v950⟩,
  ⟨16836178936, 16836178938, v957, v957⟩,
  ⟨16837202341, 16837202343, v978, v978⟩,
  ⟨16838303963, 16838303965, v1001, v1001⟩,
  ⟨16838683616, 16838683618, v1008, v1008⟩,
  ⟨16839351849, 16839351851, v1022, v1022⟩]
def setOfPairs6 : List Pair := [
  ⟨16840513448, 16840513450, v1046, v1046⟩,
  ⟨16841516758, 16841516760, v1066, v1066⟩,
  ⟨16842053520, 16842053522, v1077, v1077⟩,
  ⟨16843204538, 16843204540, v1100, v1100⟩,
  ⟨16843811043, 16843811045, v1113, v1113⟩,
  ⟨16844703375, 16844703377, v1131, v1131⟩,
  ⟨16846142665, 16846142667, v1160, v1160⟩,
  ⟨16846537305, 16846537307, v1168, v1168⟩,
  ⟨16847273454, 16847273456, v1183, v1183⟩,
  ⟨16848211773, 16848211775, v1202, v1202⟩]
def setOfPairs7 : List Pair := [
  ⟨16848893847, 16848893849, v1216, v1216⟩,
  ⟨16849485114, 16849485116, v1228, v1228⟩,
  ⟨16850334792, 16850334794, v1245, v1245⟩,
  ⟨16851281932, 16851281934, v1265, v1265⟩,
  ⟨16852337063, 16852337065, v1286, v1286⟩,
  ⟨16853398188, 16853398190, v1308, v1308⟩,
  ⟨16854396174, 16854396176, v1328, v1328⟩,
  ⟨16855049512, 16855049514, v1341, v1341⟩,
  ⟨16855645606, 16855645608, v1353, v1353⟩,
  ⟨16856324279, 16856324281, v1367, v1367⟩]
def setOfPairs8 : List Pair := [
  ⟨16857115581, 16857115583, v1383, v1383⟩,
  ⟨16858525989, 16858525991, v1412, v1412⟩,
  ⟨16859088812, 16859088814, v1424, v1424⟩,
  ⟨16859711799, 16859711801, v1436, v1436⟩,
  ⟨16860377972, 16860377974, v1450, v1450⟩,
  ⟨16861256450, 16861256452, v1468, v1468⟩,
  ⟨16862655694, 16862655696, v1496, v1496⟩,
  ⟨16863290445, 16863290447, v1509, v1509⟩,
  ⟨16864186735, 16864186737, v1527, v1527⟩,
  ⟨16865300503, 16865300505, v1550, v1550⟩]
def setOfPairs9 : List Pair := [
  ⟨16865852846, 16865852848, v1561, v1561⟩,
  ⟨16866705227, 16866705229, v1578, v1578⟩,
  ⟨16867291619, 16867291621, v1590, v1590⟩,
  ⟨16867941114, 16867941116, v1604, v1604⟩,
  ⟨16868917098, 16868917100, v1623, v1623⟩,
  ⟨16869635254, 16869635256, v1638, v1638⟩,
  ⟨16870890279, 16870890281, v1664, v1664⟩,
  ⟨16871995691, 16871995693, v1686, v1686⟩,
  ⟨16872453527, 16872453529, v1695, v1695⟩,
  ⟨16873301418, 16873301420, v1713, v1713⟩]
def setOfPairs10 : List Pair := [
  ⟨16874413648, 16874413650, v1735, v1735⟩,
  ⟨16874758214, 16874758216, v1742, v1742⟩,
  ⟨16876158435, 16876158437, v1771, v1771⟩,
  ⟨16876879737, 16876879739, v1785, v1785⟩,
  ⟨16877001706, 16877001708, v1788, v1788⟩,
  ⟨16878486060, 16878486062, v1818, v1818⟩,
  ⟨16879059137, 16879059139, v1830, v1830⟩,
  ⟨16879931614, 16879931616, v1848, v1848⟩,
  ⟨16880166734, 16880166736, v1852, v1852⟩,
  ⟨16882125372, 16882125374, v1892, v1892⟩]
def setOfPairs11 : List Pair := [
  ⟨16882945415, 16882945417, v1909, v1909⟩,
  ⟨16883678191, 16883678193, v1924, v1924⟩,
  ⟨16884213241, 16884213243, v1935, v1935⟩,
  ⟨16885084630, 16885084632, v1952, v1952⟩,
  ⟨16885707925, 16885707927, v1965, v1965⟩]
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

def raw : List (Nat × Nat) := [(16790179585,16790179587),
  (16790684062,16790684064),
  (16791976955,16791976957),
  (16792513605,16792513607),
  (16793593596,16793593598),
  (16794551512,16794551514),
  (16794637061,16794637063),
  (16796020699,16796020701),
  (16797163036,16797163038),
  (16798216854,16798216856),
  (16798389688,16798389690),
  (16799763496,16799763498),
  (16800087287,16800087289),
  (16801120194,16801120196),
  (16801889310,16801889312),
  (16802471100,16802471102),
  (16802951950,16802951952),
  (16804787773,16804787775),
  (16805588461,16805588463),
  (16806179921,16806179923),
  (16807160180,16807160182),
  (16807810754,16807810756),
  (16808566544,16808566546),
  (16809507366,16809507368),
  (16810457179,16810457181),
  (16811253455,16811253457),
  (16811737710,16811737712),
  (16812687818,16812687820),
  (16813517516,16813517518),
  (16814355763,16814355765),
  (16815531709,16815531711),
  (16816374922,16816374924),
  (16817473802,16817473804),
  (16818170129,16818170131),
  (16818865497,16818865499),
  (16819151977,16819151979),
  (16820083316,16820083318),
  (16821225797,16821225799),
  (16821989862,16821989864),
  (16822977120,16822977122),
  (16823454700,16823454702),
  (16825121812,16825121814),
  (16825566826,16825566828),
  (16826096477,16826096479),
  (16827317282,16827317284),
  (16827890055,16827890057),
  (16829038769,16829038771),
  (16829695576,16829695578),
  (16830589072,16830589074),
  (16830839956,16830839958),
  (16832026493,16832026495),
  (16832475395,16832475397),
  (16834185517,16834185519),
  (16835171631,16835171633),
  (16835816533,16835816535),
  (16836178936,16836178938),
  (16837202341,16837202343),
  (16838303963,16838303965),
  (16838683616,16838683618),
  (16839351849,16839351851),
  (16840513448,16840513450),
  (16841516758,16841516760),
  (16842053520,16842053522),
  (16843204538,16843204540),
  (16843811043,16843811045),
  (16844703375,16844703377),
  (16846142665,16846142667),
  (16846537305,16846537307),
  (16847273454,16847273456),
  (16848211773,16848211775),
  (16848893847,16848893849),
  (16849485114,16849485116),
  (16850334792,16850334794),
  (16851281932,16851281934),
  (16852337063,16852337065),
  (16853398188,16853398190),
  (16854396174,16854396176),
  (16855049512,16855049514),
  (16855645606,16855645608),
  (16856324279,16856324281),
  (16857115581,16857115583),
  (16858525989,16858525991),
  (16859088812,16859088814),
  (16859711799,16859711801),
  (16860377972,16860377974),
  (16861256450,16861256452),
  (16862655694,16862655696),
  (16863290445,16863290447),
  (16864186735,16864186737),
  (16865300503,16865300505),
  (16865852846,16865852848),
  (16866705227,16866705229),
  (16867291619,16867291621),
  (16867941114,16867941116),
  (16868917098,16868917100),
  (16869635254,16869635256),
  (16870890279,16870890281),
  (16871995691,16871995693),
  (16872453527,16872453529),
  (16873301418,16873301420),
  (16874413648,16874413650),
  (16874758214,16874758216),
  (16876158435,16876158437),
  (16876879737,16876879739),
  (16877001706,16877001708),
  (16878486060,16878486062),
  (16879059137,16879059139),
  (16879931614,16879931616),
  (16880166734,16880166736),
  (16882125372,16882125374),
  (16882945415,16882945417),
  (16883678191,16883678193),
  (16884213241,16884213243),
  (16885084630,16885084632),
  (16885707925,16885707927)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G16012.ClosedWindow
