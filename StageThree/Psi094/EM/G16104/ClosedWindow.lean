import Psi094.EM.G16104.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G16104.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G16104.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G16104 Generated.Psi094.EM.G16104.Core Generated.Psi094.EM.G16104.Phase3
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
open Generated.Psi094.EM.G16104.Stencil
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
  ⟨16886584362, 16886584364, v20, v20⟩,
  ⟨16887493098, 16887493100, v39, v39⟩,
  ⟨16888381886, 16888381888, v57, v57⟩,
  ⟨16889009625, 16889009627, v70, v70⟩,
  ⟨16890294348, 16890294350, v96, v96⟩,
  ⟨16890740226, 16890740228, v105, v105⟩,
  ⟨16892255322, 16892255324, v136, v136⟩,
  ⟨16892515192, 16892515194, v141, v141⟩,
  ⟨16893340456, 16893340458, v158, v158⟩,
  ⟨16894480167, 16894480169, v181, v181⟩]
def setOfPairs1 : List Pair := [
  ⟨16895553282, 16895553284, v203, v203⟩,
  ⟨16895882537, 16895882539, v209, v209⟩,
  ⟨16896803962, 16896803964, v228, v228⟩,
  ⟨16897191409, 16897191411, v236, v236⟩,
  ⟨16898021442, 16898021444, v253, v253⟩,
  ⟨16899333953, 16899333955, v280, v280⟩,
  ⟨16900309123, 16900309125, v300, v300⟩,
  ⟨16901310057, 16901310059, v320, v320⟩,
  ⟨16901971305, 16901971307, v333, v333⟩,
  ⟨16902917565, 16902917567, v353, v353⟩]
def setOfPairs2 : List Pair := [
  ⟨16903718446, 16903718448, v369, v369⟩,
  ⟨16904096117, 16904096119, v377, v377⟩,
  ⟨16905017056, 16905017058, v395, v395⟩,
  ⟨16905960101, 16905960103, v414, v414⟩,
  ⟨16907086292, 16907086294, v437, v437⟩,
  ⟨16907614840, 16907614842, v448, v448⟩,
  ⟨16908238283, 16908238285, v461, v461⟩,
  ⟨16909469278, 16909469280, v486, v486⟩,
  ⟨16910056961, 16910056963, v498, v498⟩,
  ⟨16911187924, 16911187926, v521, v521⟩]
def setOfPairs3 : List Pair := [
  ⟨16912386374, 16912386376, v545, v545⟩,
  ⟨16913067220, 16913067222, v559, v559⟩,
  ⟨16913532751, 16913532753, v569, v569⟩,
  ⟨16914247486, 16914247488, v583, v583⟩,
  ⟨16915447174, 16915447176, v607, v607⟩,
  ⟨16915811608, 16915811610, v615, v615⟩,
  ⟨16916700702, 16916700704, v633, v633⟩,
  ⟨16917464282, 16917464284, v649, v649⟩,
  ⟨16918562519, 16918562521, v671, v671⟩,
  ⟨16920115227, 16920115229, v702, v702⟩]
def setOfPairs4 : List Pair := [
  ⟨16920454621, 16920454623, v709, v709⟩,
  ⟨16921240628, 16921240630, v725, v725⟩,
  ⟨16921644827, 16921644829, v734, v734⟩,
  ⟨16922995703, 16922995705, v761, v761⟩,
  ⟨16923761522, 16923761524, v777, v777⟩,
  ⟨16924463144, 16924463146, v791, v791⟩,
  ⟨16925432792, 16925432794, v811, v811⟩,
  ⟨16926110335, 16926110337, v824, v824⟩,
  ⟨16926612485, 16926612487, v835, v835⟩,
  ⟨16927702791, 16927702793, v857, v857⟩]
def setOfPairs5 : List Pair := [
  ⟨16928592739, 16928592741, v875, v875⟩,
  ⟨16929766585, 16929766587, v899, v899⟩,
  ⟨16930726846, 16930726848, v918, v918⟩,
  ⟨16931313231, 16931313233, v930, v930⟩,
  ⟨16932393334, 16932393336, v952, v952⟩,
  ⟨16932923868, 16932923870, v963, v963⟩,
  ⟨16933530531, 16933530533, v975, v975⟩,
  ⟨16934373248, 16934373250, v993, v993⟩,
  ⟨16934926652, 16934926654, v1004, v1004⟩,
  ⟨16936603121, 16936603123, v1038, v1038⟩]
def setOfPairs6 : List Pair := [
  ⟨16936992008, 16936992010, v1046, v1046⟩,
  ⟨16937735196, 16937735198, v1061, v1061⟩,
  ⟨16938894799, 16938894801, v1085, v1085⟩,
  ⟨16939862899, 16939862901, v1104, v1104⟩,
  ⟨16940503312, 16940503314, v1117, v1117⟩,
  ⟨16941342657, 16941342659, v1134, v1134⟩,
  ⟨16942067350, 16942067352, v1149, v1149⟩,
  ⟨16943200998, 16943201000, v1172, v1172⟩,
  ⟨16943939198, 16943939200, v1187, v1187⟩,
  ⟨16944385839, 16944385841, v1196, v1196⟩]
def setOfPairs7 : List Pair := [
  ⟨16945381033, 16945381035, v1216, v1216⟩,
  ⟨16945896506, 16945896508, v1227, v1227⟩,
  ⟨16946780270, 16946780272, v1245, v1245⟩,
  ⟨16948549916, 16948549918, v1281, v1281⟩,
  ⟨16949022997, 16949022999, v1291, v1291⟩,
  ⟨16949950085, 16949950087, v1309, v1309⟩,
  ⟨16950685032, 16950685034, v1324, v1324⟩,
  ⟨16951258492, 16951258494, v1336, v1336⟩,
  ⟨16951893530, 16951893532, v1349, v1349⟩,
  ⟨16953235116, 16953235118, v1376, v1376⟩]
def setOfPairs8 : List Pair := [
  ⟨16953734312, 16953734314, v1386, v1386⟩,
  ⟨16954556488, 16954556490, v1403, v1403⟩,
  ⟨16955302669, 16955302671, v1418, v1418⟩,
  ⟨16956529593, 16956529595, v1443, v1443⟩,
  ⟨16957243714, 16957243716, v1458, v1458⟩,
  ⟨16958048861, 16958048863, v1474, v1474⟩,
  ⟨16958828892, 16958828894, v1490, v1490⟩,
  ⟨16960064474, 16960064476, v1515, v1515⟩,
  ⟨16960846412, 16960846414, v1531, v1531⟩,
  ⟨16961775924, 16961775926, v1550, v1550⟩]
def setOfPairs9 : List Pair := [
  ⟨16962066987, 16962066989, v1556, v1556⟩,
  ⟨16962727295, 16962727297, v1569, v1569⟩,
  ⟨16963902063, 16963902065, v1593, v1593⟩,
  ⟨16964538761, 16964538763, v1606, v1606⟩,
  ⟨16965204376, 16965204378, v1620, v1620⟩,
  ⟨16966785234, 16966785236, v1652, v1652⟩,
  ⟨16967455931, 16967455933, v1666, v1666⟩,
  ⟨16968363042, 16968363044, v1684, v1684⟩,
  ⟨16969097554, 16969097556, v1699, v1699⟩,
  ⟨16969991902, 16969991904, v1717, v1717⟩]
def setOfPairs10 : List Pair := [
  ⟨16970463764, 16970463766, v1727, v1727⟩,
  ⟨16971231741, 16971231743, v1742, v1742⟩,
  ⟨16972574477, 16972574479, v1770, v1770⟩,
  ⟨16973094608, 16973094610, v1780, v1780⟩,
  ⟨16974129170, 16974129172, v1801, v1801⟩,
  ⟨16974584136, 16974584138, v1811, v1811⟩,
  ⟨16975139042, 16975139044, v1822, v1822⟩,
  ⟨16976648005, 16976648007, v1853, v1853⟩,
  ⟨16977732154, 16977732156, v1875, v1875⟩,
  ⟨16978451289, 16978451291, v1889, v1889⟩]
def setOfPairs11 : List Pair := [
  ⟨16979096230, 16979096232, v1902, v1902⟩,
  ⟨16979950497, 16979950499, v1920, v1920⟩,
  ⟨16980922858, 16980922860, v1940, v1940⟩,
  ⟨16981521988, 16981521990, v1952, v1952⟩,
  ⟨16982013126, 16982013128, v1962, v1962⟩]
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

def raw : List (Nat × Nat) := [(16886584362,16886584364),
  (16887493098,16887493100),
  (16888381886,16888381888),
  (16889009625,16889009627),
  (16890294348,16890294350),
  (16890740226,16890740228),
  (16892255322,16892255324),
  (16892515192,16892515194),
  (16893340456,16893340458),
  (16894480167,16894480169),
  (16895553282,16895553284),
  (16895882537,16895882539),
  (16896803962,16896803964),
  (16897191409,16897191411),
  (16898021442,16898021444),
  (16899333953,16899333955),
  (16900309123,16900309125),
  (16901310057,16901310059),
  (16901971305,16901971307),
  (16902917565,16902917567),
  (16903718446,16903718448),
  (16904096117,16904096119),
  (16905017056,16905017058),
  (16905960101,16905960103),
  (16907086292,16907086294),
  (16907614840,16907614842),
  (16908238283,16908238285),
  (16909469278,16909469280),
  (16910056961,16910056963),
  (16911187924,16911187926),
  (16912386374,16912386376),
  (16913067220,16913067222),
  (16913532751,16913532753),
  (16914247486,16914247488),
  (16915447174,16915447176),
  (16915811608,16915811610),
  (16916700702,16916700704),
  (16917464282,16917464284),
  (16918562519,16918562521),
  (16920115227,16920115229),
  (16920454621,16920454623),
  (16921240628,16921240630),
  (16921644827,16921644829),
  (16922995703,16922995705),
  (16923761522,16923761524),
  (16924463144,16924463146),
  (16925432792,16925432794),
  (16926110335,16926110337),
  (16926612485,16926612487),
  (16927702791,16927702793),
  (16928592739,16928592741),
  (16929766585,16929766587),
  (16930726846,16930726848),
  (16931313231,16931313233),
  (16932393334,16932393336),
  (16932923868,16932923870),
  (16933530531,16933530533),
  (16934373248,16934373250),
  (16934926652,16934926654),
  (16936603121,16936603123),
  (16936992008,16936992010),
  (16937735196,16937735198),
  (16938894799,16938894801),
  (16939862899,16939862901),
  (16940503312,16940503314),
  (16941342657,16941342659),
  (16942067350,16942067352),
  (16943200998,16943201000),
  (16943939198,16943939200),
  (16944385839,16944385841),
  (16945381033,16945381035),
  (16945896506,16945896508),
  (16946780270,16946780272),
  (16948549916,16948549918),
  (16949022997,16949022999),
  (16949950085,16949950087),
  (16950685032,16950685034),
  (16951258492,16951258494),
  (16951893530,16951893532),
  (16953235116,16953235118),
  (16953734312,16953734314),
  (16954556488,16954556490),
  (16955302669,16955302671),
  (16956529593,16956529595),
  (16957243714,16957243716),
  (16958048861,16958048863),
  (16958828892,16958828894),
  (16960064474,16960064476),
  (16960846412,16960846414),
  (16961775924,16961775926),
  (16962066987,16962066989),
  (16962727295,16962727297),
  (16963902063,16963902065),
  (16964538761,16964538763),
  (16965204376,16965204378),
  (16966785234,16966785236),
  (16967455931,16967455933),
  (16968363042,16968363044),
  (16969097554,16969097556),
  (16969991902,16969991904),
  (16970463764,16970463766),
  (16971231741,16971231743),
  (16972574477,16972574479),
  (16973094608,16973094610),
  (16974129170,16974129172),
  (16974584136,16974584138),
  (16975139042,16975139044),
  (16976648005,16976648007),
  (16977732154,16977732156),
  (16978451289,16978451291),
  (16979096230,16979096232),
  (16979950497,16979950499),
  (16980922858,16980922860),
  (16981521988,16981521990),
  (16982013126,16982013128)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G16104.ClosedWindow
