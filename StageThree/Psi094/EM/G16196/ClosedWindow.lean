import Psi094.EM.G16196.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G16196.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G16196.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G16196 Generated.Psi094.EM.G16196.Core Generated.Psi094.EM.G16196.Phase3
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


def anc := _root_.Psi094.Tail.anchor 26 0
open Generated.Psi094.EM.G16196.Stencil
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
  ⟨16982833407, 16982833409, v16, v16⟩,
  ⟨16984075011, 16984075013, v41, v41⟩,
  ⟨16984849696, 16984849698, v57, v57⟩,
  ⟨16986040963, 16986040965, v81, v81⟩,
  ⟨16986697296, 16986697298, v94, v94⟩,
  ⟨16987640327, 16987640329, v114, v114⟩,
  ⟨16988012527, 16988012529, v121, v121⟩,
  ⟨16989199668, 16989199670, v145, v145⟩,
  ⟨16990239285, 16990239287, v166, v166⟩,
  ⟨16990743993, 16990743995, v177, v177⟩]
def setOfPairs1 : List Pair := [
  ⟨16991700039, 16991700041, v196, v196⟩,
  ⟨16992117231, 16992117233, v205, v205⟩,
  ⟨16993208195, 16993208197, v227, v227⟩,
  ⟨16993796940, 16993796942, v239, v239⟩,
  ⟨16995002756, 16995002758, v263, v263⟩,
  ⟨16995642627, 16995642629, v276, v276⟩,
  ⟨16997455797, 16997455799, v313, v313⟩,
  ⟨16997766738, 16997766740, v320, v320⟩,
  ⟨16998245968, 16998245970, v329, v329⟩,
  ⟨16999052471, 16999052473, v346, v346⟩]
def setOfPairs2 : List Pair := [
  ⟨16999987701, 16999987703, v365, v365⟩,
  ⟨17000467105, 17000467107, v375, v375⟩,
  ⟨17001829054, 17001829056, v402, v402⟩,
  ⟨17002395974, 17002395976, v414, v414⟩,
  ⟨17003243872, 17003243874, v431, v431⟩,
  ⟨17004042560, 17004042562, v447, v447⟩,
  ⟨17005237836, 17005237838, v472, v472⟩,
  ⟨17006039881, 17006039883, v488, v488⟩,
  ⟨17006622198, 17006622200, v500, v500⟩,
  ⟨17007775294, 17007775296, v523, v523⟩]
def setOfPairs3 : List Pair := [
  ⟨17008560174, 17008560176, v539, v539⟩,
  ⟨17009261978, 17009261980, v553, v553⟩,
  ⟨17010106493, 17010106495, v571, v571⟩,
  ⟨17011164247, 17011164249, v592, v592⟩,
  ⟨17011326163, 17011326165, v595, v595⟩,
  ⟨17011927851, 17011927853, v608, v608⟩,
  ⟨17013273926, 17013273928, v635, v635⟩,
  ⟨17014879292, 17014879294, v668, v668⟩,
  ⟨17015166769, 17015166771, v674, v674⟩,
  ⟨17016111020, 17016111022, v693, v693⟩]
def setOfPairs4 : List Pair := [
  ⟨17016747567, 17016747569, v706, v706⟩,
  ⟨17017808577, 17017808579, v727, v727⟩,
  ⟨17018503757, 17018503759, v742, v742⟩,
  ⟨17018971435, 17018971437, v751, v751⟩,
  ⟨17020128120, 17020128122, v775, v775⟩,
  ⟨17020935306, 17020935308, v791, v791⟩,
  ⟨17021801881, 17021801883, v809, v809⟩,
  ⟨17022614926, 17022614928, v825, v825⟩,
  ⟨17023137282, 17023137284, v836, v836⟩,
  ⟨17024359275, 17024359277, v861, v861⟩]
def setOfPairs5 : List Pair := [
  ⟨17025388763, 17025388765, v882, v882⟩,
  ⟨17026193560, 17026193562, v898, v898⟩,
  ⟨17027269455, 17027269457, v920, v920⟩,
  ⟨17027698308, 17027698310, v929, v929⟩,
  ⟨17028641456, 17028641458, v948, v948⟩,
  ⟨17028902995, 17028902997, v953, v953⟩,
  ⟨17030034291, 17030034293, v976, v976⟩,
  ⟨17030986945, 17030986947, v995, v995⟩,
  ⟨17031534366, 17031534368, v1007, v1007⟩,
  ⟨17032679233, 17032679235, v1030, v1030⟩]
def setOfPairs6 : List Pair := [
  ⟨17033858496, 17033858498, v1054, v1054⟩,
  ⟨17034677395, 17034677397, v1071, v1071⟩,
  ⟨17035436600, 17035436602, v1086, v1086⟩,
  ⟨17036057265, 17036057267, v1099, v1099⟩,
  ⟨17036490637, 17036490639, v1107, v1107⟩,
  ⟨17037976919, 17037976921, v1138, v1138⟩,
  ⟨17038910232, 17038910234, v1157, v1157⟩,
  ⟨17039397278, 17039397280, v1167, v1167⟩,
  ⟨17039821305, 17039821307, v1175, v1175⟩,
  ⟨17040938089, 17040938091, v1198, v1198⟩]
def setOfPairs7 : List Pair := [
  ⟨17041737580, 17041737582, v1214, v1214⟩,
  ⟨17042566774, 17042566776, v1231, v1231⟩,
  ⟨17044174969, 17044174971, v1264, v1264⟩,
  ⟨17044507982, 17044507984, v1271, v1271⟩,
  ⟨17045450950, 17045450952, v1290, v1290⟩,
  ⟨17046559785, 17046559787, v1312, v1312⟩,
  ⟨17046735907, 17046735909, v1316, v1316⟩,
  ⟨17047713649, 17047713651, v1336, v1336⟩,
  ⟨17048475374, 17048475376, v1351, v1351⟩,
  ⟨17049116410, 17049116412, v1364, v1364⟩]
def setOfPairs8 : List Pair := [
  ⟨17050230830, 17050230832, v1387, v1387⟩,
  ⟨17051347536, 17051347538, v1410, v1410⟩,
  ⟨17051974034, 17051974036, v1422, v1422⟩,
  ⟨17052959848, 17052959850, v1443, v1443⟩,
  ⟨17053500323, 17053500325, v1454, v1454⟩,
  ⟨17054816262, 17054816264, v1480, v1480⟩,
  ⟨17055455859, 17055455861, v1493, v1493⟩,
  ⟨17056376349, 17056376351, v1512, v1512⟩,
  ⟨17056843090, 17056843092, v1522, v1522⟩,
  ⟨17058013850, 17058013852, v1545, v1545⟩]
def setOfPairs9 : List Pair := [
  ⟨17058651254, 17058651256, v1558, v1558⟩,
  ⟨17059306741, 17059306743, v1572, v1572⟩,
  ⟨17060040356, 17060040358, v1587, v1587⟩,
  ⟨17060792301, 17060792303, v1602, v1602⟩,
  ⟨17062639801, 17062639803, v1639, v1639⟩,
  ⟨17063047668, 17063047670, v1648, v1648⟩,
  ⟨17064045828, 17064045830, v1668, v1668⟩,
  ⟨17064786486, 17064786488, v1683, v1683⟩,
  ⟨17065102692, 17065102694, v1690, v1690⟩,
  ⟨17066254303, 17066254305, v1713, v1713⟩]
def setOfPairs10 : List Pair := [
  ⟨17066899839, 17066899841, v1726, v1726⟩,
  ⟨17067876687, 17067876689, v1746, v1746⟩,
  ⟨17068963948, 17068963950, v1768, v1768⟩,
  ⟨17069412941, 17069412943, v1777, v1777⟩,
  ⟨17069964098, 17069964100, v1788, v1788⟩,
  ⟨17071689590, 17071689592, v1824, v1824⟩,
  ⟨17072133510, 17072133512, v1833, v1833⟩,
  ⟨17072809785, 17072809787, v1846, v1846⟩,
  ⟨17073962847, 17073962849, v1870, v1870⟩,
  ⟨17075021264, 17075021266, v1891, v1891⟩]
def setOfPairs11 : List Pair := [
  ⟨17075615934, 17075615936, v1903, v1903⟩,
  ⟨17076357329, 17076357331, v1919, v1919⟩,
  ⟨17076892812, 17076892814, v1929, v1929⟩,
  ⟨17077633978, 17077633980, v1945, v1945⟩,
  ⟨17078446669, 17078446671, v1961, v1961⟩,
  ⟨17079780500, 17079780502, v1988, v1988⟩,
  ⟨17080404054, 17080404056, v2001, v2001⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111, 112, 112, 113, 113, 114, 114, 115, 115, 116, 116]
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

def raw : List (Nat × Nat) := [(16982833407,16982833409),
  (16984075011,16984075013),
  (16984849696,16984849698),
  (16986040963,16986040965),
  (16986697296,16986697298),
  (16987640327,16987640329),
  (16988012527,16988012529),
  (16989199668,16989199670),
  (16990239285,16990239287),
  (16990743993,16990743995),
  (16991700039,16991700041),
  (16992117231,16992117233),
  (16993208195,16993208197),
  (16993796940,16993796942),
  (16995002756,16995002758),
  (16995642627,16995642629),
  (16997455797,16997455799),
  (16997766738,16997766740),
  (16998245968,16998245970),
  (16999052471,16999052473),
  (16999987701,16999987703),
  (17000467105,17000467107),
  (17001829054,17001829056),
  (17002395974,17002395976),
  (17003243872,17003243874),
  (17004042560,17004042562),
  (17005237836,17005237838),
  (17006039881,17006039883),
  (17006622198,17006622200),
  (17007775294,17007775296),
  (17008560174,17008560176),
  (17009261978,17009261980),
  (17010106493,17010106495),
  (17011164247,17011164249),
  (17011326163,17011326165),
  (17011927851,17011927853),
  (17013273926,17013273928),
  (17014879292,17014879294),
  (17015166769,17015166771),
  (17016111020,17016111022),
  (17016747567,17016747569),
  (17017808577,17017808579),
  (17018503757,17018503759),
  (17018971435,17018971437),
  (17020128120,17020128122),
  (17020935306,17020935308),
  (17021801881,17021801883),
  (17022614926,17022614928),
  (17023137282,17023137284),
  (17024359275,17024359277),
  (17025388763,17025388765),
  (17026193560,17026193562),
  (17027269455,17027269457),
  (17027698308,17027698310),
  (17028641456,17028641458),
  (17028902995,17028902997),
  (17030034291,17030034293),
  (17030986945,17030986947),
  (17031534366,17031534368),
  (17032679233,17032679235),
  (17033858496,17033858498),
  (17034677395,17034677397),
  (17035436600,17035436602),
  (17036057265,17036057267),
  (17036490637,17036490639),
  (17037976919,17037976921),
  (17038910232,17038910234),
  (17039397278,17039397280),
  (17039821305,17039821307),
  (17040938089,17040938091),
  (17041737580,17041737582),
  (17042566774,17042566776),
  (17044174969,17044174971),
  (17044507982,17044507984),
  (17045450950,17045450952),
  (17046559785,17046559787),
  (17046735907,17046735909),
  (17047713649,17047713651),
  (17048475374,17048475376),
  (17049116410,17049116412),
  (17050230830,17050230832),
  (17051347536,17051347538),
  (17051974034,17051974036),
  (17052959848,17052959850),
  (17053500323,17053500325),
  (17054816262,17054816264),
  (17055455859,17055455861),
  (17056376349,17056376351),
  (17056843090,17056843092),
  (17058013850,17058013852),
  (17058651254,17058651256),
  (17059306741,17059306743),
  (17060040356,17060040358),
  (17060792301,17060792303),
  (17062639801,17062639803),
  (17063047668,17063047670),
  (17064045828,17064045830),
  (17064786486,17064786488),
  (17065102692,17065102694),
  (17066254303,17066254305),
  (17066899839,17066899841),
  (17067876687,17067876689),
  (17068963948,17068963950),
  (17069412941,17069412943),
  (17069964098,17069964100),
  (17071689590,17071689592),
  (17072133510,17072133512),
  (17072809785,17072809787),
  (17073962847,17073962849),
  (17075021264,17075021266),
  (17075615934,17075615936),
  (17076357329,17076357331),
  (17076892812,17076892814),
  (17077633978,17077633980),
  (17078446669,17078446671),
  (17079780500,17079780502),
  (17080404054,17080404056)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G16196.ClosedWindow
