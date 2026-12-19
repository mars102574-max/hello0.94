import Psi094.EM.G13804.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G13804.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G13804.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G13804 Generated.Psi094.EM.G13804.Core Generated.Psi094.EM.G13804.Phase3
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


def anc := _root_.Psi094.Tail.anchor 16 6
open Generated.Psi094.EM.G13804.Stencil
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
  ⟨14475465844, 14475465846, v33, v33⟩,
  ⟨14476322089, 14476322091, v50, v50⟩,
  ⟨14477795490, 14477795492, v80, v80⟩,
  ⟨14478387220, 14478387222, v92, v92⟩,
  ⟨14479135795, 14479135797, v107, v107⟩,
  ⟨14480079617, 14480079619, v126, v126⟩,
  ⟨14480760255, 14480760257, v140, v140⟩,
  ⟨14481274151, 14481274153, v151, v151⟩,
  ⟨14482217887, 14482217889, v170, v170⟩,
  ⟨14483204042, 14483204044, v190, v190⟩]
def setOfPairs1 : List Pair := [
  ⟨14484169528, 14484169530, v210, v210⟩,
  ⟨14484990515, 14484990517, v226, v226⟩,
  ⟨14486039812, 14486039814, v248, v248⟩,
  ⟨14486499900, 14486499902, v257, v257⟩,
  ⟨14487707084, 14487707086, v282, v282⟩,
  ⟨14488829137, 14488829139, v304, v304⟩,
  ⟨14489357579, 14489357581, v315, v315⟩,
  ⟨14490148094, 14490148096, v331, v331⟩,
  ⟨14491023405, 14491023407, v349, v349⟩,
  ⟨14491901853, 14491901855, v367, v367⟩]
def setOfPairs2 : List Pair := [
  ⟨14492580224, 14492580226, v381, v381⟩,
  ⟨14493371027, 14493371029, v397, v397⟩,
  ⟨14493757180, 14493757182, v405, v405⟩,
  ⟨14495652879, 14495652881, v443, v443⟩,
  ⟨14496448753, 14496448755, v460, v460⟩,
  ⟨14497477048, 14497477050, v480, v480⟩,
  ⟨14497733867, 14497733869, v486, v486⟩,
  ⟨14498706089, 14498706091, v505, v505⟩,
  ⟨14499458003, 14499458005, v521, v521⟩,
  ⟨14500365630, 14500365632, v539, v539⟩]
def setOfPairs3 : List Pair := [
  ⟨14501265997, 14501265999, v558, v558⟩,
  ⟨14502193258, 14502193260, v576, v576⟩,
  ⟨14502946222, 14502946224, v592, v592⟩,
  ⟨14503394192, 14503394194, v601, v601⟩,
  ⟨14504777136, 14504777138, v629, v629⟩,
  ⟨14505799415, 14505799417, v650, v650⟩,
  ⟨14506297424, 14506297426, v660, v660⟩,
  ⟨14507425280, 14507425282, v683, v683⟩,
  ⟨14508625547, 14508625549, v707, v707⟩,
  ⟨14509192328, 14509192330, v719, v719⟩]
def setOfPairs4 : List Pair := [
  ⟨14509688396, 14509688398, v729, v729⟩,
  ⟨14510406421, 14510406423, v743, v743⟩,
  ⟨14511336859, 14511336861, v762, v762⟩,
  ⟨14512006399, 14512006401, v776, v776⟩,
  ⟨14513523298, 14513523300, v807, v807⟩,
  ⟨14513965270, 14513965272, v816, v816⟩,
  ⟨14515121667, 14515121669, v839, v839⟩,
  ⟨14516352550, 14516352552, v864, v864⟩,
  ⟨14516744622, 14516744624, v872, v872⟩,
  ⟨14517230884, 14517230886, v882, v882⟩]
def setOfPairs5 : List Pair := [
  ⟨14518663120, 14518663122, v911, v911⟩,
  ⟨14519043410, 14519043412, v919, v919⟩,
  ⟨14520313320, 14520313322, v945, v945⟩,
  ⟨14520850680, 14520850682, v956, v956⟩,
  ⟨14521738038, 14521738040, v974, v974⟩,
  ⟨14522600301, 14522600303, v992, v992⟩,
  ⟨14522919014, 14522919016, v998, v998⟩,
  ⟨14524590356, 14524590358, v1032, v1032⟩,
  ⟨14525784549, 14525784551, v1056, v1056⟩,
  ⟨14526298135, 14526298137, v1067, v1067⟩]
def setOfPairs6 : List Pair := [
  ⟨14527261894, 14527261896, v1086, v1086⟩,
  ⟨14527466643, 14527466645, v1091, v1091⟩,
  ⟨14528778549, 14528778551, v1117, v1117⟩,
  ⟨14529428344, 14529428346, v1130, v1130⟩,
  ⟨14530230346, 14530230348, v1147, v1147⟩,
  ⟨14530790231, 14530790233, v1158, v1158⟩,
  ⟨14532148418, 14532148420, v1186, v1186⟩,
  ⟨14533060476, 14533060478, v1204, v1204⟩,
  ⟨14534076187, 14534076189, v1225, v1225⟩,
  ⟨14534564436, 14534564438, v1235, v1235⟩]
def setOfPairs7 : List Pair := [
  ⟨14535516172, 14535516174, v1254, v1254⟩,
  ⟨14536475073, 14536475075, v1274, v1274⟩,
  ⟨14537447081, 14537447083, v1294, v1294⟩,
  ⟨14538164503, 14538164505, v1308, v1308⟩,
  ⟨14539100318, 14539100320, v1327, v1327⟩,
  ⟨14539529561, 14539529563, v1336, v1336⟩,
  ⟨14540324806, 14540324808, v1352, v1352⟩,
  ⟨14541310258, 14541310260, v1372, v1372⟩,
  ⟨14542086172, 14542086174, v1388, v1388⟩,
  ⟨14543539336, 14543539338, v1418, v1418⟩]
def setOfPairs8 : List Pair := [
  ⟨14544307675, 14544307677, v1433, v1433⟩,
  ⟨14545135979, 14545135981, v1450, v1450⟩,
  ⟨14546136547, 14546136549, v1470, v1470⟩,
  ⟨14546632651, 14546632653, v1480, v1480⟩,
  ⟨14547333159, 14547333161, v1495, v1495⟩,
  ⟨14547818702, 14547818704, v1505, v1505⟩,
  ⟨14549664977, 14549664979, v1542, v1542⟩,
  ⟨14549949599, 14549949601, v1548, v1548⟩,
  ⟨14550642977, 14550642979, v1562, v1562⟩,
  ⟨14551604226, 14551604228, v1582, v1582⟩]
def setOfPairs9 : List Pair := [
  ⟨14552612418, 14552612420, v1602, v1602⟩,
  ⟨14553797207, 14553797209, v1626, v1626⟩,
  ⟨14554295820, 14554295822, v1636, v1636⟩,
  ⟨14555536525, 14555536527, v1662, v1662⟩,
  ⟨14556019953, 14556019955, v1671, v1671⟩,
  ⟨14557171080, 14557171082, v1695, v1695⟩,
  ⟨14557795858, 14557795860, v1708, v1708⟩,
  ⟨14558344757, 14558344759, v1719, v1719⟩,
  ⟨14559140812, 14559140814, v1735, v1735⟩,
  ⟨14560097720, 14560097722, v1754, v1754⟩]
def setOfPairs10 : List Pair := [
  ⟨14560887113, 14560887115, v1771, v1771⟩,
  ⟨14562713709, 14562713711, v1808, v1808⟩,
  ⟨14563111156, 14563111158, v1816, v1816⟩,
  ⟨14563711393, 14563711395, v1828, v1828⟩,
  ⟨14564597964, 14564597966, v1846, v1846⟩,
  ⟨14565440719, 14565440721, v1863, v1863⟩,
  ⟨14566370245, 14566370247, v1882, v1882⟩,
  ⟨14567276581, 14567276583, v1901, v1901⟩,
  ⟨14567911169, 14567911171, v1913, v1913⟩,
  ⟨14568660089, 14568660091, v1929, v1929⟩]
def setOfPairs11 : List Pair := [
  ⟨14569871234, 14569871236, v1953, v1953⟩,
  ⟨14570301185, 14570301187, v1962, v1962⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111]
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

def raw : List (Nat × Nat) := [(14475465844,14475465846),
  (14476322089,14476322091),
  (14477795490,14477795492),
  (14478387220,14478387222),
  (14479135795,14479135797),
  (14480079617,14480079619),
  (14480760255,14480760257),
  (14481274151,14481274153),
  (14482217887,14482217889),
  (14483204042,14483204044),
  (14484169528,14484169530),
  (14484990515,14484990517),
  (14486039812,14486039814),
  (14486499900,14486499902),
  (14487707084,14487707086),
  (14488829137,14488829139),
  (14489357579,14489357581),
  (14490148094,14490148096),
  (14491023405,14491023407),
  (14491901853,14491901855),
  (14492580224,14492580226),
  (14493371027,14493371029),
  (14493757180,14493757182),
  (14495652879,14495652881),
  (14496448753,14496448755),
  (14497477048,14497477050),
  (14497733867,14497733869),
  (14498706089,14498706091),
  (14499458003,14499458005),
  (14500365630,14500365632),
  (14501265997,14501265999),
  (14502193258,14502193260),
  (14502946222,14502946224),
  (14503394192,14503394194),
  (14504777136,14504777138),
  (14505799415,14505799417),
  (14506297424,14506297426),
  (14507425280,14507425282),
  (14508625547,14508625549),
  (14509192328,14509192330),
  (14509688396,14509688398),
  (14510406421,14510406423),
  (14511336859,14511336861),
  (14512006399,14512006401),
  (14513523298,14513523300),
  (14513965270,14513965272),
  (14515121667,14515121669),
  (14516352550,14516352552),
  (14516744622,14516744624),
  (14517230884,14517230886),
  (14518663120,14518663122),
  (14519043410,14519043412),
  (14520313320,14520313322),
  (14520850680,14520850682),
  (14521738038,14521738040),
  (14522600301,14522600303),
  (14522919014,14522919016),
  (14524590356,14524590358),
  (14525784549,14525784551),
  (14526298135,14526298137),
  (14527261894,14527261896),
  (14527466643,14527466645),
  (14528778549,14528778551),
  (14529428344,14529428346),
  (14530230346,14530230348),
  (14530790231,14530790233),
  (14532148418,14532148420),
  (14533060476,14533060478),
  (14534076187,14534076189),
  (14534564436,14534564438),
  (14535516172,14535516174),
  (14536475073,14536475075),
  (14537447081,14537447083),
  (14538164503,14538164505),
  (14539100318,14539100320),
  (14539529561,14539529563),
  (14540324806,14540324808),
  (14541310258,14541310260),
  (14542086172,14542086174),
  (14543539336,14543539338),
  (14544307675,14544307677),
  (14545135979,14545135981),
  (14546136547,14546136549),
  (14546632651,14546632653),
  (14547333159,14547333161),
  (14547818702,14547818704),
  (14549664977,14549664979),
  (14549949599,14549949601),
  (14550642977,14550642979),
  (14551604226,14551604228),
  (14552612418,14552612420),
  (14553797207,14553797209),
  (14554295820,14554295822),
  (14555536525,14555536527),
  (14556019953,14556019955),
  (14557171080,14557171082),
  (14557795858,14557795860),
  (14558344757,14558344759),
  (14559140812,14559140814),
  (14560097720,14560097722),
  (14560887113,14560887115),
  (14562713709,14562713711),
  (14563111156,14563111158),
  (14563711393,14563711395),
  (14564597964,14564597966),
  (14565440719,14565440721),
  (14566370245,14566370247),
  (14567276581,14567276583),
  (14567911169,14567911171),
  (14568660089,14568660091),
  (14569871234,14569871236),
  (14570301185,14570301187)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G13804.ClosedWindow
