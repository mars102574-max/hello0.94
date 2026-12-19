import Psi094.EM.G13896.Stencil
import Psi094.Rotate.Grid
import Psi094.EM.G13896.Phase3Base
import Psi094.Q40.Grid
import Psi094.EM.Quad
import Psi094.Tail.Count

namespace Generated.Psi094.EM.G13896.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open _root_.Psi094.EM _root_.Psi094.Interp.Cache
open Generated.Psi094.EM.G13896 Generated.Psi094.EM.G13896.Core Generated.Psi094.EM.G13896.Phase3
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
open Generated.Psi094.EM.G13896.Stencil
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
  ⟨14571301738, 14571301740, v20, v20⟩,
  ⟨14572257742, 14572257744, v39, v39⟩,
  ⟨14573696284, 14573696286, v68, v68⟩,
  ⟨14574319788, 14574319790, v81, v81⟩,
  ⟨14575047649, 14575047651, v96, v96⟩,
  ⟨14575527745, 14575527747, v106, v106⟩,
  ⟨14576684259, 14576684261, v129, v129⟩,
  ⟨14577071194, 14577071196, v137, v137⟩,
  ⟨14578031939, 14578031941, v157, v157⟩,
  ⟨14579084208, 14579084210, v178, v178⟩]
def setOfPairs1 : List Pair := [
  ⟨14579984744, 14579984746, v196, v196⟩,
  ⟨14580909139, 14580909141, v215, v215⟩,
  ⟨14581863720, 14581863722, v235, v235⟩,
  ⟨14582909983, 14582909985, v256, v256⟩,
  ⟨14583567800, 14583567802, v269, v269⟩,
  ⟨14583909558, 14583909560, v276, v276⟩,
  ⟨14585347463, 14585347465, v305, v305⟩,
  ⟨14586079268, 14586079270, v320, v320⟩,
  ⟨14586945334, 14586945336, v338, v338⟩,
  ⟨14587832555, 14587832557, v356, v356⟩]
def setOfPairs2 : List Pair := [
  ⟨14588068310, 14588068312, v361, v361⟩,
  ⟨14588801254, 14588801256, v376, v376⟩,
  ⟨14590487928, 14590487930, v410, v410⟩,
  ⟨14591461005, 14591461007, v430, v430⟩,
  ⟨14592064083, 14592064085, v442, v442⟩,
  ⟨14593180693, 14593180695, v465, v465⟩,
  ⟨14593815684, 14593815686, v478, v478⟩,
  ⟨14594466650, 14594466652, v491, v491⟩,
  ⟨14595324328, 14595324330, v508, v508⟩,
  ⟨14596011775, 14596011777, v522, v522⟩]
def setOfPairs3 : List Pair := [
  ⟨14596935538, 14596935540, v541, v541⟩,
  ⟨14597955424, 14597955426, v562, v562⟩,
  ⟨14598865171, 14598865173, v581, v581⟩,
  ⟨14599543400, 14599543402, v594, v594⟩,
  ⟨14600859885, 14600859887, v621, v621⟩,
  ⟨14601167438, 14601167440, v627, v627⟩,
  ⟨14602312229, 14602312231, v651, v651⟩,
  ⟨14603472018, 14603472020, v674, v674⟩,
  ⟨14604311019, 14604311021, v691, v691⟩,
  ⟨14604652574, 14604652576, v698, v698⟩]
def setOfPairs4 : List Pair := [
  ⟨14605361333, 14605361335, v713, v713⟩,
  ⟨14606552288, 14606552290, v737, v737⟩,
  ⟨14607248672, 14607248674, v751, v751⟩,
  ⟨14607738524, 14607738526, v761, v761⟩,
  ⟨14608925261, 14608925263, v785, v785⟩,
  ⟨14610505171, 14610505173, v817, v817⟩,
  ⟨14611091373, 14611091375, v829, v829⟩,
  ⟨14611833859, 14611833861, v844, v844⟩,
  ⟨14612453798, 14612453800, v857, v857⟩,
  ⟨14613138221, 14613138223, v871, v871⟩]
def setOfPairs5 : List Pair := [
  ⟨14614208151, 14614208153, v893, v893⟩,
  ⟨14615086056, 14615086058, v911, v911⟩,
  ⟨14615973233, 14615973235, v929, v929⟩,
  ⟨14616775815, 14616775817, v945, v945⟩,
  ⟨14617228260, 14617228262, v954, v954⟩,
  ⟨14618493370, 14618493372, v980, v980⟩,
  ⟨14619224601, 14619224603, v995, v995⟩,
  ⟨14620479404, 14620479406, v1020, v1020⟩,
  ⟨14621431689, 14621431691, v1040, v1040⟩,
  ⟨14621775760, 14621775762, v1047, v1047⟩]
def setOfPairs6 : List Pair := [
  ⟨14623099855, 14623099857, v1074, v1074⟩,
  ⟨14623818033, 14623818035, v1088, v1088⟩,
  ⟨14624295775, 14624295777, v1098, v1098⟩,
  ⟨14625004351, 14625004353, v1112, v1112⟩,
  ⟨14625697861, 14625697863, v1126, v1126⟩,
  ⟨14627017804, 14627017806, v1153, v1153⟩,
  ⟨14628153447, 14628153449, v1176, v1176⟩,
  ⟨14628773333, 14628773335, v1189, v1189⟩,
  ⟨14629925591, 14629925593, v1212, v1212⟩,
  ⟨14630315899, 14630315901, v1220, v1220⟩]
def setOfPairs7 : List Pair := [
  ⟨14631725953, 14631725955, v1249, v1249⟩,
  ⟨14632037992, 14632037994, v1255, v1255⟩,
  ⟨14632795974, 14632795976, v1271, v1271⟩,
  ⟨14634198137, 14634198139, v1299, v1299⟩,
  ⟨14634677759, 14634677761, v1309, v1309⟩,
  ⟨14635452262, 14635452264, v1325, v1325⟩,
  ⟨14636134519, 14636134521, v1339, v1339⟩,
  ⟨14637188801, 14637188803, v1360, v1360⟩,
  ⟨14637855440, 14637855442, v1374, v1374⟩,
  ⟨14639592401, 14639592403, v1409, v1409⟩]
def setOfPairs8 : List Pair := [
  ⟨14640121449, 14640121451, v1420, v1420⟩,
  ⟨14640952617, 14640952619, v1437, v1437⟩,
  ⟨14641721034, 14641721036, v1452, v1452⟩,
  ⟨14642142654, 14642142656, v1461, v1461⟩,
  ⟨14643133863, 14643133865, v1481, v1481⟩,
  ⟨14644063151, 14644063153, v1500, v1500⟩,
  ⟨14644928270, 14644928272, v1518, v1518⟩,
  ⟨14645664297, 14645664299, v1533, v1533⟩,
  ⟨14646494603, 14646494605, v1550, v1550⟩,
  ⟨14648049614, 14648049616, v1581, v1581⟩]
def setOfPairs9 : List Pair := [
  ⟨14648545869, 14648545871, v1591, v1591⟩,
  ⟨14649101198, 14649101200, v1603, v1603⟩,
  ⟨14650059050, 14650059052, v1622, v1622⟩,
  ⟨14651273949, 14651273951, v1647, v1647⟩,
  ⟨14652099521, 14652099523, v1664, v1664⟩,
  ⟨14652678610, 14652678612, v1675, v1675⟩,
  ⟨14653446529, 14653446531, v1691, v1691⟩,
  ⟨14654097959, 14654097961, v1704, v1704⟩,
  ⟨14655082133, 14655082135, v1724, v1724⟩,
  ⟨14655651311, 14655651313, v1736, v1736⟩]
def setOfPairs10 : List Pair := [
  ⟨14657286251, 14657286253, v1769, v1769⟩,
  ⟨14658032634, 14658032636, v1784, v1784⟩,
  ⟨14658986582, 14658986584, v1804, v1804⟩,
  ⟨14659606575, 14659606577, v1816, v1816⟩,
  ⟨14660563328, 14660563330, v1836, v1836⟩,
  ⟨14661097859, 14661097861, v1847, v1847⟩,
  ⟨14661973564, 14661973566, v1864, v1864⟩,
  ⟨14662664095, 14662664097, v1878, v1878⟩,
  ⟨14663842489, 14663842491, v1902, v1902⟩,
  ⟨14664861240, 14664861242, v1923, v1923⟩]
def setOfPairs11 : List Pair := [
  ⟨14665446772, 14665446774, v1935, v1935⟩,
  ⟨14665847329, 14665847331, v1943, v1943⟩,
  ⟨14667472129, 14667472131, v1976, v1976⟩]
def data : List Pair := setOfPairs0 ++ setOfPairs1 ++ setOfPairs2 ++ setOfPairs3 ++ setOfPairs4 ++ setOfPairs5 ++ setOfPairs6 ++ setOfPairs7 ++ setOfPairs8 ++ setOfPairs9 ++ setOfPairs10 ++ setOfPairs11
def keys : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 111, 111, 112, 112]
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

def raw : List (Nat × Nat) := [(14571301738,14571301740),
  (14572257742,14572257744),
  (14573696284,14573696286),
  (14574319788,14574319790),
  (14575047649,14575047651),
  (14575527745,14575527747),
  (14576684259,14576684261),
  (14577071194,14577071196),
  (14578031939,14578031941),
  (14579084208,14579084210),
  (14579984744,14579984746),
  (14580909139,14580909141),
  (14581863720,14581863722),
  (14582909983,14582909985),
  (14583567800,14583567802),
  (14583909558,14583909560),
  (14585347463,14585347465),
  (14586079268,14586079270),
  (14586945334,14586945336),
  (14587832555,14587832557),
  (14588068310,14588068312),
  (14588801254,14588801256),
  (14590487928,14590487930),
  (14591461005,14591461007),
  (14592064083,14592064085),
  (14593180693,14593180695),
  (14593815684,14593815686),
  (14594466650,14594466652),
  (14595324328,14595324330),
  (14596011775,14596011777),
  (14596935538,14596935540),
  (14597955424,14597955426),
  (14598865171,14598865173),
  (14599543400,14599543402),
  (14600859885,14600859887),
  (14601167438,14601167440),
  (14602312229,14602312231),
  (14603472018,14603472020),
  (14604311019,14604311021),
  (14604652574,14604652576),
  (14605361333,14605361335),
  (14606552288,14606552290),
  (14607248672,14607248674),
  (14607738524,14607738526),
  (14608925261,14608925263),
  (14610505171,14610505173),
  (14611091373,14611091375),
  (14611833859,14611833861),
  (14612453798,14612453800),
  (14613138221,14613138223),
  (14614208151,14614208153),
  (14615086056,14615086058),
  (14615973233,14615973235),
  (14616775815,14616775817),
  (14617228260,14617228262),
  (14618493370,14618493372),
  (14619224601,14619224603),
  (14620479404,14620479406),
  (14621431689,14621431691),
  (14621775760,14621775762),
  (14623099855,14623099857),
  (14623818033,14623818035),
  (14624295775,14624295777),
  (14625004351,14625004353),
  (14625697861,14625697863),
  (14627017804,14627017806),
  (14628153447,14628153449),
  (14628773333,14628773335),
  (14629925591,14629925593),
  (14630315899,14630315901),
  (14631725953,14631725955),
  (14632037992,14632037994),
  (14632795974,14632795976),
  (14634198137,14634198139),
  (14634677759,14634677761),
  (14635452262,14635452264),
  (14636134519,14636134521),
  (14637188801,14637188803),
  (14637855440,14637855442),
  (14639592401,14639592403),
  (14640121449,14640121451),
  (14640952617,14640952619),
  (14641721034,14641721036),
  (14642142654,14642142656),
  (14643133863,14643133865),
  (14644063151,14644063153),
  (14644928270,14644928272),
  (14645664297,14645664299),
  (14646494603,14646494605),
  (14648049614,14648049616),
  (14648545869,14648545871),
  (14649101198,14649101200),
  (14650059050,14650059052),
  (14651273949,14651273951),
  (14652099521,14652099523),
  (14652678610,14652678612),
  (14653446529,14653446531),
  (14654097959,14654097961),
  (14655082133,14655082135),
  (14655651311,14655651313),
  (14657286251,14657286253),
  (14658032634,14658032636),
  (14658986582,14658986584),
  (14659606575,14659606577),
  (14660563328,14660563330),
  (14661097859,14661097861),
  (14661973564,14661973566),
  (14662664095,14662664097),
  (14663842489,14663842491),
  (14664861240,14664861242),
  (14665446772,14665446774),
  (14665847329,14665847331),
  (14667472129,14667472131)]
private theorem exact_rows : rows data = raw := by decide +kernel
theorem gains : ∀ q ∈ raw, HasRoot q := by
  rw [← exact_rows]
  exact _root_.Psi094.EM.Quad.batch .top ready rfl hLogNu (_root_.Psi094.Tail.anchor_valid _ _) samples signs
#print axioms gains
end Generated.Psi094.EM.G13896.ClosedWindow
