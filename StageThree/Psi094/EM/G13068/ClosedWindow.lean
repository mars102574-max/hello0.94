import Psi094.EM.G13068.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G13068.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G13068.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G13068 Generated.Psi094.EM.G13068.Core Generated.Psi094.EM.G13068.Phase3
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


def anc := _root_.Psi094.Tail.anchor 0 16
open Generated.Psi094.EM.G13068.Stencil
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
  ⟨13703053153, 13703053155, v19, v19⟩,
  ⟨13704005414, 13704005416, v39, v39⟩,
  ⟨13704535045, 13704535047, v49, v49⟩,
  ⟨13705700077, 13705700079, v73, v73⟩,
  ⟨13707087602, 13707087604, v101, v101⟩,
  ⟨13707235825, 13707235827, v104, v104⟩,
  ⟨13708208780, 13708208782, v124, v124⟩,
  ⟨13709381926, 13709381928, v148, v148⟩,
  ⟨13710383991, 13710383993, v168, v168⟩,
  ⟨13711218907, 13711218909, v185, v185⟩]
def setOfPairs1 : List Pair := [
  ⟨13711498016, 13711498018, v191, v191⟩,
  ⟨13712516444, 13712516446, v212, v212⟩,
  ⟨13713103482, 13713103484, v224, v224⟩,
  ⟨13714263822, 13714263824, v247, v247⟩,
  ⟨13714852711, 13714852713, v259, v259⟩,
  ⟨13716449059, 13716449061, v292, v292⟩,
  ⟨13717237530, 13717237532, v308, v308⟩,
  ⟨13717954872, 13717954874, v322, v322⟩,
  ⟨13718705248, 13718705250, v338, v338⟩,
  ⟨13719845714, 13719845716, v361, v361⟩]
def setOfPairs2 : List Pair := [
  ⟨13720048994, 13720048996, v365, v365⟩,
  ⟨13720984477, 13720984479, v384, v384⟩,
  ⟨13722319410, 13722319412, v411, v411⟩,
  ⟨13722996012, 13722996014, v425, v425⟩,
  ⟨13723785846, 13723785848, v441, v441⟩,
  ⟨13724302799, 13724302801, v451, v451⟩,
  ⟨13725403250, 13725403252, v474, v474⟩,
  ⟨13726601876, 13726601878, v498, v498⟩,
  ⟨13727834457, 13727834459, v523, v523⟩,
  ⟨13728311193, 13728311195, v533, v533⟩]
def setOfPairs3 : List Pair := [
  ⟨13728780732, 13728780734, v543, v543⟩,
  ⟨13730311314, 13730311316, v574, v574⟩,
  ⟨13730704199, 13730704201, v582, v582⟩,
  ⟨13731173223, 13731173225, v591, v591⟩,
  ⟨13732215242, 13732215244, v612, v612⟩,
  ⟨13732993774, 13732993776, v628, v628⟩,
  ⟨13734251604, 13734251606, v654, v654⟩,
  ⟨13735320516, 13735320518, v676, v676⟩,
  ⟨13736182217, 13736182219, v693, v693⟩,
  ⟨13736790249, 13736790251, v706, v706⟩]
def setOfPairs4 : List Pair := [
  ⟨13737643996, 13737643998, v723, v723⟩,
  ⟨13738349611, 13738349613, v737, v737⟩,
  ⟨13739655773, 13739655775, v764, v764⟩,
  ⟨13740217571, 13740217573, v775, v775⟩,
  ⟨13741179509, 13741179511, v795, v795⟩,
  ⟨13741627216, 13741627218, v804, v804⟩,
  ⟨13742499087, 13742499089, v822, v822⟩,
  ⟨13743654419, 13743654421, v845, v845⟩,
  ⟨13744334362, 13744334364, v859, v859⟩,
  ⟨13745502589, 13745502591, v883, v883⟩]
def setOfPairs5 : List Pair := [
  ⟨13746742112, 13746742114, v908, v908⟩,
  ⟨13747510910, 13747510912, v924, v924⟩,
  ⟨13747978731, 13747978733, v933, v933⟩,
  ⟨13748844929, 13748844931, v951, v951⟩,
  ⟨13749236146, 13749236148, v959, v959⟩,
  ⟨13750511187, 13750511189, v985, v985⟩,
  ⟨13751380547, 13751380549, v1002, v1002⟩,
  ⟨13752113365, 13752113367, v1017, v1017⟩,
  ⟨13753244877, 13753244879, v1040, v1040⟩,
  ⟨13753818968, 13753818970, v1052, v1052⟩]
def setOfPairs6 : List Pair := [
  ⟨13755385936, 13755385938, v1084, v1084⟩,
  ⟨13755618585, 13755618587, v1089, v1089⟩,
  ⟨13756527881, 13756527883, v1107, v1107⟩,
  ⟨13757797267, 13757797269, v1133, v1133⟩,
  ⟨13758292992, 13758292994, v1143, v1143⟩,
  ⟨13759248212, 13759248214, v1162, v1162⟩,
  ⟨13760040316, 13760040318, v1179, v1179⟩,
  ⟨13760935986, 13760935988, v1197, v1197⟩,
  ⟨13761270889, 13761270891, v1204, v1204⟩,
  ⟨13762028908, 13762028910, v1219, v1219⟩]
def setOfPairs7 : List Pair := [
  ⟨13764167817, 13764167819, v1263, v1263⟩,
  ⟨13764448412, 13764448414, v1268, v1268⟩,
  ⟨13765476992, 13765476994, v1289, v1289⟩,
  ⟨13766035779, 13766035781, v1301, v1301⟩,
  ⟨13767112510, 13767112512, v1322, v1322⟩,
  ⟨13767647515, 13767647517, v1333, v1333⟩,
  ⟨13768761905, 13768761907, v1356, v1356⟩,
  ⟨13769170285, 13769170287, v1364, v1364⟩,
  ⟨13770346070, 13770346072, v1388, v1388⟩,
  ⟨13771319488, 13771319490, v1408, v1408⟩]
def setOfPairs8 : List Pair := [
  ⟨13772044948, 13772044950, v1423, v1423⟩,
  ⟨13772697602, 13772697604, v1436, v1436⟩,
  ⟨13774032616, 13774032618, v1463, v1463⟩,
  ⟨13774703360, 13774703362, v1477, v1477⟩,
  ⟨13775824558, 13775824560, v1500, v1500⟩,
  ⟨13776821659, 13776821661, v1520, v1520⟩,
  ⟨13777326007, 13777326009, v1530, v1530⟩,
  ⟨13778017807, 13778017809, v1544, v1544⟩,
  ⟨13778772759, 13778772761, v1560, v1560⟩,
  ⟨13779616319, 13779616321, v1577, v1577⟩]
def setOfPairs9 : List Pair := [
  ⟨13780516035, 13780516037, v1595, v1595⟩,
  ⟨13781485858, 13781485860, v1615, v1615⟩,
  ⟨13782464514, 13782464516, v1635, v1635⟩,
  ⟨13783732510, 13783732512, v1661, v1661⟩,
  ⟨13784507228, 13784507230, v1676, v1676⟩,
  ⟨13785068745, 13785068747, v1688, v1688⟩,
  ⟨13785742650, 13785742652, v1701, v1701⟩,
  ⟨13786507670, 13786507672, v1717, v1717⟩,
  ⟨13787868275, 13787868277, v1745, v1745⟩,
  ⟨13788765621, 13788765623, v1763, v1763⟩]
def setOfPairs10 : List Pair := [
  ⟨13789137175, 13789137177, v1771, v1771⟩,
  ⟨13789773734, 13789773736, v1783, v1783⟩,
  ⟨13790959334, 13790959336, v1808, v1808⟩,
  ⟨13791734244, 13791734246, v1823, v1823⟩,
  ⟨13793033084, 13793033086, v1850, v1850⟩,
  ⟨13793906921, 13793906923, v1868, v1868⟩,
  ⟨13794892373, 13794892375, v1888, v1888⟩,
  ⟨13795342490, 13795342492, v1897, v1897⟩,
  ⟨13796351358, 13796351360, v1917, v1917⟩,
  ⟨13797074021, 13797074023, v1932, v1932⟩]
def setOfPairs11 : List Pair := [
  ⟨13797783521, 13797783523, v1946, v1946⟩,
  ⟨13798320979, 13798320981, v1957, v1957⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111]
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

def raw : List (Nat × Nat) := [(13703053153,13703053155),
  (13704005414,13704005416),
  (13704535045,13704535047),
  (13705700077,13705700079),
  (13707087602,13707087604),
  (13707235825,13707235827),
  (13708208780,13708208782),
  (13709381926,13709381928),
  (13710383991,13710383993),
  (13711218907,13711218909),
  (13711498016,13711498018),
  (13712516444,13712516446),
  (13713103482,13713103484),
  (13714263822,13714263824),
  (13714852711,13714852713),
  (13716449059,13716449061),
  (13717237530,13717237532),
  (13717954872,13717954874),
  (13718705248,13718705250),
  (13719845714,13719845716),
  (13720048994,13720048996),
  (13720984477,13720984479),
  (13722319410,13722319412),
  (13722996012,13722996014),
  (13723785846,13723785848),
  (13724302799,13724302801),
  (13725403250,13725403252),
  (13726601876,13726601878),
  (13727834457,13727834459),
  (13728311193,13728311195),
  (13728780732,13728780734),
  (13730311314,13730311316),
  (13730704199,13730704201),
  (13731173223,13731173225),
  (13732215242,13732215244),
  (13732993774,13732993776),
  (13734251604,13734251606),
  (13735320516,13735320518),
  (13736182217,13736182219),
  (13736790249,13736790251),
  (13737643996,13737643998),
  (13738349611,13738349613),
  (13739655773,13739655775),
  (13740217571,13740217573),
  (13741179509,13741179511),
  (13741627216,13741627218),
  (13742499087,13742499089),
  (13743654419,13743654421),
  (13744334362,13744334364),
  (13745502589,13745502591),
  (13746742112,13746742114),
  (13747510910,13747510912),
  (13747978731,13747978733),
  (13748844929,13748844931),
  (13749236146,13749236148),
  (13750511187,13750511189),
  (13751380547,13751380549),
  (13752113365,13752113367),
  (13753244877,13753244879),
  (13753818968,13753818970),
  (13755385936,13755385938),
  (13755618585,13755618587),
  (13756527881,13756527883),
  (13757797267,13757797269),
  (13758292992,13758292994),
  (13759248212,13759248214),
  (13760040316,13760040318),
  (13760935986,13760935988),
  (13761270889,13761270891),
  (13762028908,13762028910),
  (13764167817,13764167819),
  (13764448412,13764448414),
  (13765476992,13765476994),
  (13766035779,13766035781),
  (13767112510,13767112512),
  (13767647515,13767647517),
  (13768761905,13768761907),
  (13769170285,13769170287),
  (13770346070,13770346072),
  (13771319488,13771319490),
  (13772044948,13772044950),
  (13772697602,13772697604),
  (13774032616,13774032618),
  (13774703360,13774703362),
  (13775824558,13775824560),
  (13776821659,13776821661),
  (13777326007,13777326009),
  (13778017807,13778017809),
  (13778772759,13778772761),
  (13779616319,13779616321),
  (13780516035,13780516037),
  (13781485858,13781485860),
  (13782464514,13782464516),
  (13783732510,13783732512),
  (13784507228,13784507230),
  (13785068745,13785068747),
  (13785742650,13785742652),
  (13786507670,13786507672),
  (13787868275,13787868277),
  (13788765621,13788765623),
  (13789137175,13789137177),
  (13789773734,13789773736),
  (13790959334,13790959336),
  (13791734244,13791734246),
  (13793033084,13793033086),
  (13793906921,13793906923),
  (13794892373,13794892375),
  (13795342490,13795342492),
  (13796351358,13796351360),
  (13797074021,13797074023),
  (13797783521,13797783523),
  (13798320979,13798320981)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .mid ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G13068.ClosedWindow
