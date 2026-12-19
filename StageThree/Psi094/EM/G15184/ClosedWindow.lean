import Psi094.EM.G15184.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G15184.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G15184.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G15184 Generated.Psi094.EM.G15184.Core Generated.Psi094.EM.G15184.Phase3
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


def anc := _root_.Psi094.Tail.anchor 2 15
open Generated.Psi094.EM.G15184.Stencil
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
  ⟨15921967574, 15921967576, v22, v22⟩,
  ⟨15923434640, 15923434642, v52, v52⟩,
  ⟨15923769094, 15923769096, v58, v58⟩,
  ⟨15924817285, 15924817287, v80, v80⟩,
  ⟨15925581840, 15925581842, v95, v95⟩,
  ⟨15926027255, 15926027257, v104, v104⟩,
  ⟨15926774920, 15926774922, v120, v120⟩,
  ⟨15927739424, 15927739426, v139, v139⟩,
  ⟨15928913668, 15928913670, v163, v163⟩,
  ⟨15929501718, 15929501720, v175, v175⟩]
def setOfPairs1 : List Pair := [
  ⟨15930665004, 15930665006, v199, v199⟩,
  ⟨15931472595, 15931472597, v215, v215⟩,
  ⟨15932267905, 15932267907, v231, v231⟩,
  ⟨15932908545, 15932908547, v244, v244⟩,
  ⟨15934393151, 15934393153, v275, v275⟩,
  ⟨15934760412, 15934760414, v282, v282⟩,
  ⟨15935335263, 15935335265, v294, v294⟩,
  ⟨15936547098, 15936547100, v318, v318⟩,
  ⟨15937407753, 15937407755, v336, v336⟩,
  ⟨15937633765, 15937633767, v340, v340⟩]
def setOfPairs2 : List Pair := [
  ⟨15938804816, 15938804818, v364, v364⟩,
  ⟨15939304725, 15939304727, v374, v374⟩,
  ⟨15941231246, 15941231248, v414, v414⟩,
  ⟨15941949022, 15941949024, v428, v428⟩,
  ⟨15942491630, 15942491632, v439, v439⟩,
  ⟨15943052403, 15943052405, v451, v451⟩,
  ⟨15944021728, 15944021730, v470, v470⟩,
  ⟨15944846171, 15944846173, v487, v487⟩,
  ⟨15945595414, 15945595416, v502, v502⟩,
  ⟨15946465206, 15946465208, v520, v520⟩]
def setOfPairs3 : List Pair := [
  ⟨15947437435, 15947437437, v540, v540⟩,
  ⟨15948098565, 15948098567, v553, v553⟩,
  ⟨15948969879, 15948969881, v571, v571⟩,
  ⟨15950063497, 15950063499, v593, v593⟩,
  ⟨15951012342, 15951012344, v613, v613⟩,
  ⟨15951518072, 15951518074, v623, v623⟩,
  ⟨15952723885, 15952723887, v647, v647⟩,
  ⟨15953598894, 15953598896, v665, v665⟩,
  ⟨15954330079, 15954330081, v680, v680⟩,
  ⟨15955166157, 15955166159, v697, v697⟩]
def setOfPairs4 : List Pair := [
  ⟨15955474622, 15955474624, v703, v703⟩,
  ⟨15956277805, 15956277807, v720, v720⟩,
  ⟨15957345371, 15957345373, v742, v742⟩,
  ⟨15958438647, 15958438649, v764, v764⟩,
  ⟨15959552724, 15959552726, v786, v786⟩,
  ⟨15960075435, 15960075437, v797, v797⟩,
  ⟨15961309881, 15961309883, v822, v822⟩,
  ⟨15962053831, 15962053833, v837, v837⟩,
  ⟨15962545073, 15962545075, v847, v847⟩,
  ⟨15963131572, 15963131574, v859, v859⟩]
def setOfPairs5 : List Pair := [
  ⟨15964428591, 15964428593, v886, v886⟩,
  ⟨15965254814, 15965254816, v902, v902⟩,
  ⟨15966019101, 15966019103, v918, v918⟩,
  ⟨15966636756, 15966636758, v931, v931⟩,
  ⟨15967661942, 15967661944, v951, v951⟩,
  ⟨15968109015, 15968109017, v961, v961⟩,
  ⟨15969629549, 15969629551, v991, v991⟩,
  ⟨15970583239, 15970583241, v1011, v1011⟩,
  ⟨15971301076, 15971301078, v1025, v1025⟩,
  ⟨15972243088, 15972243090, v1045, v1045⟩]
def setOfPairs6 : List Pair := [
  ⟨15972762044, 15972762046, v1055, v1055⟩,
  ⟨15973319626, 15973319628, v1067, v1067⟩,
  ⟨15974658521, 15974658523, v1094, v1094⟩,
  ⟨15974996633, 15974996635, v1101, v1101⟩,
  ⟨15975853596, 15975853598, v1118, v1118⟩,
  ⟨15976735173, 15976735175, v1136, v1136⟩,
  ⟨15978292966, 15978292968, v1168, v1168⟩,
  ⟨15978982540, 15978982542, v1182, v1182⟩,
  ⟨15979437139, 15979437141, v1191, v1191⟩,
  ⟨15980458598, 15980458600, v1212, v1212⟩]
def setOfPairs7 : List Pair := [
  ⟨15981106300, 15981106302, v1225, v1225⟩,
  ⟨15982325148, 15982325150, v1250, v1250⟩,
  ⟨15983095875, 15983095877, v1265, v1265⟩,
  ⟨15983817894, 15983817896, v1280, v1280⟩,
  ⟨15984307561, 15984307563, v1290, v1290⟩,
  ⟨15985356755, 15985356757, v1311, v1311⟩,
  ⟨15986250612, 15986250614, v1330, v1330⟩,
  ⟨15986604607, 15986604609, v1337, v1337⟩,
  ⟨15988298781, 15988298783, v1371, v1371⟩,
  ⟨15989075388, 15989075390, v1387, v1387⟩]
def setOfPairs8 : List Pair := [
  ⟨15989964193, 15989964195, v1405, v1405⟩,
  ⟨15990811322, 15990811324, v1422, v1422⟩,
  ⟨15991372556, 15991372558, v1434, v1434⟩,
  ⟨15992280163, 15992280165, v1452, v1452⟩,
  ⟨15992670786, 15992670788, v1460, v1460⟩,
  ⟨15993591481, 15993591483, v1479, v1479⟩,
  ⟨15995064475, 15995064477, v1509, v1509⟩,
  ⟨15995597252, 15995597254, v1520, v1520⟩,
  ⟨15996084594, 15996084596, v1530, v1530⟩,
  ⟨15997328651, 15997328653, v1555, v1555⟩]
def setOfPairs9 : List Pair := [
  ⟨15998323144, 15998323146, v1575, v1575⟩,
  ⟨15999124593, 15999124595, v1592, v1592⟩,
  ⟨16000018659, 16000018661, v1610, v1610⟩,
  ⟨16000551115, 16000551117, v1621, v1621⟩,
  ⟨16001873804, 16001873806, v1647, v1647⟩,
  ⟨16002335392, 16002335394, v1657, v1657⟩,
  ⟨16003256776, 16003256778, v1676, v1676⟩,
  ⟨16003927329, 16003927331, v1689, v1689⟩,
  ⟨16004212914, 16004212916, v1695, v1695⟩,
  ⟨16005598577, 16005598579, v1723, v1723⟩]
def setOfPairs10 : List Pair := [
  ⟨16006719615, 16006719617, v1746, v1746⟩,
  ⟨16007897186, 16007897188, v1770, v1770⟩,
  ⟨16008555836, 16008555838, v1783, v1783⟩,
  ⟨16009266948, 16009266950, v1798, v1798⟩,
  ⟨16009679329, 16009679331, v1806, v1806⟩,
  ⟨16010999261, 16010999263, v1833, v1833⟩,
  ⟨16011510869, 16011510871, v1844, v1844⟩,
  ⟨16012477908, 16012477910, v1863, v1863⟩,
  ⟨16013368092, 16013368094, v1881, v1881⟩,
  ⟨16013979131, 16013979133, v1894, v1894⟩]
def setOfPairs11 : List Pair := [
  ⟨16014892027, 16014892029, v1912, v1912⟩,
  ⟨16016026128, 16016026130, v1935, v1935⟩,
  ⟨16016628041, 16016628043, v1948, v1948⟩,
  ⟨16017418493, 16017418495, v1964, v1964⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111, 112, 112, 113, 113]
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

def raw : List (Nat × Nat) := [(15921967574,15921967576),
  (15923434640,15923434642),
  (15923769094,15923769096),
  (15924817285,15924817287),
  (15925581840,15925581842),
  (15926027255,15926027257),
  (15926774920,15926774922),
  (15927739424,15927739426),
  (15928913668,15928913670),
  (15929501718,15929501720),
  (15930665004,15930665006),
  (15931472595,15931472597),
  (15932267905,15932267907),
  (15932908545,15932908547),
  (15934393151,15934393153),
  (15934760412,15934760414),
  (15935335263,15935335265),
  (15936547098,15936547100),
  (15937407753,15937407755),
  (15937633765,15937633767),
  (15938804816,15938804818),
  (15939304725,15939304727),
  (15941231246,15941231248),
  (15941949022,15941949024),
  (15942491630,15942491632),
  (15943052403,15943052405),
  (15944021728,15944021730),
  (15944846171,15944846173),
  (15945595414,15945595416),
  (15946465206,15946465208),
  (15947437435,15947437437),
  (15948098565,15948098567),
  (15948969879,15948969881),
  (15950063497,15950063499),
  (15951012342,15951012344),
  (15951518072,15951518074),
  (15952723885,15952723887),
  (15953598894,15953598896),
  (15954330079,15954330081),
  (15955166157,15955166159),
  (15955474622,15955474624),
  (15956277805,15956277807),
  (15957345371,15957345373),
  (15958438647,15958438649),
  (15959552724,15959552726),
  (15960075435,15960075437),
  (15961309881,15961309883),
  (15962053831,15962053833),
  (15962545073,15962545075),
  (15963131572,15963131574),
  (15964428591,15964428593),
  (15965254814,15965254816),
  (15966019101,15966019103),
  (15966636756,15966636758),
  (15967661942,15967661944),
  (15968109015,15968109017),
  (15969629549,15969629551),
  (15970583239,15970583241),
  (15971301076,15971301078),
  (15972243088,15972243090),
  (15972762044,15972762046),
  (15973319626,15973319628),
  (15974658521,15974658523),
  (15974996633,15974996635),
  (15975853596,15975853598),
  (15976735173,15976735175),
  (15978292966,15978292968),
  (15978982540,15978982542),
  (15979437139,15979437141),
  (15980458598,15980458600),
  (15981106300,15981106302),
  (15982325148,15982325150),
  (15983095875,15983095877),
  (15983817894,15983817896),
  (15984307561,15984307563),
  (15985356755,15985356757),
  (15986250612,15986250614),
  (15986604607,15986604609),
  (15988298781,15988298783),
  (15989075388,15989075390),
  (15989964193,15989964195),
  (15990811322,15990811324),
  (15991372556,15991372558),
  (15992280163,15992280165),
  (15992670786,15992670788),
  (15993591481,15993591483),
  (15995064475,15995064477),
  (15995597252,15995597254),
  (15996084594,15996084596),
  (15997328651,15997328653),
  (15998323144,15998323146),
  (15999124593,15999124595),
  (16000018659,16000018661),
  (16000551115,16000551117),
  (16001873804,16001873806),
  (16002335392,16002335394),
  (16003256776,16003256778),
  (16003927329,16003927331),
  (16004212914,16004212916),
  (16005598577,16005598579),
  (16006719615,16006719617),
  (16007897186,16007897188),
  (16008555836,16008555838),
  (16009266948,16009266950),
  (16009679329,16009679331),
  (16010999261,16010999263),
  (16011510869,16011510871),
  (16012477908,16012477910),
  (16013368092,16013368094),
  (16013979131,16013979133),
  (16014892027,16014892029),
  (16016026128,16016026130),
  (16016628041,16016628043),
  (16017418493,16017418495)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G15184.ClosedWindow
