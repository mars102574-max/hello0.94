import Opt.FewBand1150
import Opt.FewBand1160
import Opt.FastRS
import PackedTable.W000001.P0000

namespace Buthe.StageTwo.Opt.AdjacentQ80Union

open Buthe Buthe.StageTwo Buthe.StageTwo.ZetaWindow Buthe.StageTwo.Opt Enclosure

set_option exponentiation.threshold 2048
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # End-to-End Two Adjacent Complete Q80 Windows: `[1146, 1155] ∪ [1155, 1165] = [1146, 1165]`

Independently certifies two adjacent complete windows meeting at the exact integer seam `1155`:
- **Window 1** `[1146, 1155]`: 8 Q80 zeros (rows `768..775`, exact same 8 zeros as v4 `PackedW000001R00000769`),
  certified via `FewBand1150` (4-block mid-log EM) + `FastRS` reflected Turing prefix bounds (`768 ≤ N(1146)`, `count 0 1155 ≤ 776`).
- **Window 2** `[1155, 1165]`: 8 Q80 zeros (rows `776..783`),
  certified via `FewBand1160` (4-block mid-log EM) + `FastRS` reflected Turing prefix bounds (`776 ≤ N(1155)`, `count 0 1165 ≤ 784`).
- **Union**: joined cleanly via `ZetaWindow.Certified.append` -> `Buthe.ValidZeroList 1146 1165`
  (16 simple critical-line zeros, disjoint Q80 brackets of width `2^{-80} ≤ 2^{-64}`, complete coverage of `(1146, 1165]`).
-/

def boxes1 : List Bracket := (PackedTable.W000001.P0000.boxes.drop 768).take 8
def boxes2 : List Bracket := (PackedTable.W000001.P0000.boxes.drop 776).take 8

/-! ### 1. Zero Existence & Bracket Geometry on Both Adjacent Windows -/

theorem found1 : ∀ b ∈ boxes1, HasZero b :=
  checkPageFast_sound FewBand1150.band_valid (by decide +kernel)

theorem found2 : ∀ b ∈ boxes2, HasZero b :=
  checkPageFast_sound FewBand1160.band_valid (by decide +kernel)

private theorem geom1 : checkBrackets (1146 * 2 ^ 80) (1155 * 2 ^ 80) boxes1 = true := by
  decide +kernel

private theorem geom2 : checkBrackets (1155 * 2 ^ 80) (1165 * 2 ^ 80) boxes2 = true := by
  decide +kernel

private theorem len1 : boxes1.length = 8 := by decide
private theorem len2 : boxes2.length = 8 := by decide

/-! ### 2. Independent Reflected `FastRS` Turing Prefix Bounds at `1146`, `1155`, `1165` -/

-- Shared smooth anchor `u0 = 331776 = 2^12 * 3^4`, valid across `[1116, 1194]` (`|u - u0|/u0 ≤ 0.075 < 1/8`).
def anchor : ThetaAnchor where
  u0 := F128.ofInt 331776
  invU0 := F128.ofRat false 1 331776
  logU0 := FewBand1150.logU0F

theorem anchor_valid : anchor.Valid :=
  ⟨⟨331776, by norm_num, by simpa [anchor] using F128.ofInt_encloses 331776,
    by simpa [anchor, sfrac_false_div] using F128.ofRat_encloses (by decide : 0 < 331776) false (a := 1),
    FewBand1150.logU0F_encloses⟩⟩

def stepsLo1146 : List TuringStep := [
  ⟨1117920, [(1116770, 1116839)]⟩,
  ⟨1118640, [(1117920, 1117989)]⟩,
  ⟨1119420, [(1118640, 1118719)]⟩,
  ⟨1121100, [(1119420, 1119499)]⟩,
  ⟨1122420, [(1121100, 1121169)]⟩,
  ⟨1123080, [(1122420, 1122479)]⟩,
  ⟨1125300, [(1123080, 1123139)]⟩,
  ⟨1125720, [(1125300, 1125359)]⟩,
  ⟨1127640, [(1125720, 1125779)]⟩,
  ⟨1128410, [(1127640, 1127699)]⟩,
  ⟨1129680, [(1128410, 1128479)]⟩,
  ⟨1130340, [(1129680, 1129759)]⟩,
  ⟨1131480, [(1130340, 1130419)]⟩,
  ⟨1133700, [(1131480, 1131539)]⟩,
  ⟨1134840, [(1133700, 1133759)]⟩,
  ⟨1135540, [(1134840, 1134909)]⟩,
  ⟨1136880, [(1135540, 1135619)]⟩,
  ⟨1138130, [(1136880, 1136949)]⟩,
  ⟨1138980, [(1138130, 1138199)]⟩,
  ⟨1140700, [(1138980, 1139039)]⟩,
  ⟨1141240, [(1140700, 1140779)]⟩,
  ⟨1142820, [(1141240, 1141319)]⟩,
  ⟨1144740, [(1142820, 1142879)]⟩,
  ⟨1145460, [(1144740, 1144799)]⟩,
  ⟨1146000, [(1145460, 1145519)]⟩
]

def stepsUp1155 : List TuringStep := [
  ⟨1156639, [(1156570, 1156639)]⟩,
  ⟨1157469, [(1157400, 1157469)]⟩,
  ⟨1158029, [(1157950, 1158029)]⟩,
  ⟨1159509, [(1159450, 1159509)]⟩,
  ⟨1161429, [(1161370, 1161429)]⟩,
  ⟨1162509, [(1162450, 1162509)]⟩,
  ⟨1163719, [(1163650, 1163719)]⟩,
  ⟨1164789, [(1164700, 1164789)]⟩,
  ⟨1165329, [(1165240, 1165329)]⟩,
  ⟨1166959, [(1166890, 1166959)]⟩,
  ⟨1168099, [(1168030, 1168099)]⟩,
  ⟨1169709, [(1169650, 1169709)]⟩,
  ⟨1170489, [(1170430, 1170489)]⟩,
  ⟨1172169, [(1172110, 1172169)]⟩,
  ⟨1173329, [(1173250, 1173329)]⟩,
  ⟨1174269, [(1174210, 1174269)]⟩,
  ⟨1175239, [(1175170, 1175239)]⟩,
  ⟨1176669, [(1176610, 1176669)]⟩,
  ⟨1177149, [(1177090, 1177149)]⟩,
  ⟨1179729, [(1179670, 1179729)]⟩,
  ⟨1180689, [(1180630, 1180689)]⟩,
  ⟨1181289, [(1181230, 1181289)]⟩,
  ⟨1182609, [(1182550, 1182609)]⟩,
  ⟨1183749, [(1183690, 1183749)]⟩,
  ⟨1185189, [(1185130, 1185189)]⟩
]

def stepsLo1155 : List TuringStep := [
  ⟨1128410, [(1127640, 1127699)]⟩,
  ⟨1129680, [(1128410, 1128479)]⟩,
  ⟨1130340, [(1129680, 1129759)]⟩,
  ⟨1131480, [(1130340, 1130419)]⟩,
  ⟨1133700, [(1131480, 1131539)]⟩,
  ⟨1134840, [(1133700, 1133759)]⟩,
  ⟨1135540, [(1134840, 1134909)]⟩,
  ⟨1136880, [(1135540, 1135619)]⟩,
  ⟨1138130, [(1136880, 1136949)]⟩,
  ⟨1138980, [(1138130, 1138199)]⟩,
  ⟨1140700, [(1138980, 1139039)]⟩,
  ⟨1141240, [(1140700, 1140779)]⟩,
  ⟨1142820, [(1141240, 1141319)]⟩,
  ⟨1144740, [(1142820, 1142879)]⟩,
  ⟨1145460, [(1144740, 1144799)]⟩,
  ⟨1146540, [(1145460, 1145519)]⟩,
  ⟨1147480, [(1146540, 1146599)]⟩,
  ⟨1148580, [(1147480, 1147559)]⟩,
  ⟨1149960, [(1148580, 1148639)]⟩,
  ⟨1151520, [(1149960, 1150019)]⟩,
  ⟨1152900, [(1151520, 1151579)]⟩,
  ⟨1153860, [(1152900, 1152959)]⟩,
  ⟨1154640, [(1153860, 1153919)]⟩,
  ⟨1155000, [(1154640, 1154719)]⟩
]

def stepsUp1165 : List TuringStep := [
  ⟨1165329, [(1165240, 1165329)]⟩,
  ⟨1166959, [(1166890, 1166959)]⟩,
  ⟨1168099, [(1168030, 1168099)]⟩,
  ⟨1169709, [(1169650, 1169709)]⟩,
  ⟨1170489, [(1170430, 1170489)]⟩,
  ⟨1172169, [(1172110, 1172169)]⟩,
  ⟨1173329, [(1173250, 1173329)]⟩,
  ⟨1174269, [(1174210, 1174269)]⟩,
  ⟨1175239, [(1175170, 1175239)]⟩,
  ⟨1176669, [(1176610, 1176669)]⟩,
  ⟨1177149, [(1177090, 1177149)]⟩,
  ⟨1179729, [(1179670, 1179729)]⟩,
  ⟨1180689, [(1180630, 1180689)]⟩,
  ⟨1181289, [(1181230, 1181289)]⟩,
  ⟨1182609, [(1182550, 1182609)]⟩,
  ⟨1183749, [(1183690, 1183749)]⟩,
  ⟨1185189, [(1185130, 1185189)]⟩,
  ⟨1185909, [(1185850, 1185909)]⟩,
  ⟨1187359, [(1187290, 1187359)]⟩,
  ⟨1188909, [(1188840, 1188909)]⟩,
  ⟨1189989, [(1189930, 1189989)]⟩,
  ⟨1191509, [(1191430, 1191509)]⟩,
  ⟨1192269, [(1192190, 1192269)]⟩,
  ⟨1193359, [(1193290, 1193359)]⟩,
  ⟨1193889, [(1193830, 1193889)]⟩
]

def runLo1146 : Bool :=
  match buildSieve F128.zero 4 16 with
  | some t => checkTuringLower anchor t 4 1000 1116770 1146000 768 stepsLo1146
  | none => false

def runUp1155 : Bool :=
  match buildSieve F128.zero 4 16 with
  | some t => checkTuringUpper anchor t 4 1000 1155500 776 stepsUp1155
  | none => false

def runLo1155 : Bool :=
  match buildSieve F128.zero 4 16 with
  | some t => checkTuringLower anchor t 4 1000 1127640 1155000 776 stepsLo1155
  | none => false

def runUp1165 : Bool :=
  match buildSieve F128.zero 4 16 with
  | some t => checkTuringUpper anchor t 4 1000 1165100 784 stepsUp1165
  | none => false

private theorem runLo1146_ok : runLo1146 = true := by decide +kernel
private theorem runUp1155_ok : runUp1155 = true := by decide +kernel
private theorem runLo1155_ok : runLo1155 = true := by decide +kernel
private theorem runUp1165_ok : runUp1165 = true := by decide +kernel

theorem prefix_lower_1146 : (768 : ℝ) ≤ riemannZeta.N 1146 := by
  have h := runLo1146_ok
  unfold runLo1146 at h
  cases ht : buildSieve F128.zero 4 16 with
  | none => simp [ht] at h
  | some t =>
    simp only [ht] at h
    have hb := checkTuringLower_sound anchor_valid (buildSieve_valid F128.zero_encloses ht) h
    convert hb using 2; norm_num

theorem prefix_upper_1155 : ZetaWindow.count 0 1155 ≤ 776 := by
  have h := runUp1155_ok
  unfold runUp1155 at h
  cases ht : buildSieve F128.zero 4 16 with
  | none => simp [ht] at h
  | some t =>
    simp only [ht] at h
    have hb := checkTuringUpper_sound anchor_valid (buildSieve_valid F128.zero_encloses ht) h
    exact_mod_cast (ZetaWindow.count_prefix_le_N (show (1155 : ℝ) < (1155500 : ℝ) / 1000 by norm_num)).trans hb

theorem prefix_lower_1155 : (776 : ℝ) ≤ riemannZeta.N 1155 := by
  have h := runLo1155_ok
  unfold runLo1155 at h
  cases ht : buildSieve F128.zero 4 16 with
  | none => simp [ht] at h
  | some t =>
    simp only [ht] at h
    have hb := checkTuringLower_sound anchor_valid (buildSieve_valid F128.zero_encloses ht) h
    convert hb using 2; norm_num

theorem prefix_upper_1165 : ZetaWindow.count 0 1165 ≤ 784 := by
  have h := runUp1165_ok
  unfold runUp1165 at h
  cases ht : buildSieve F128.zero 4 16 with
  | none => simp [ht] at h
  | some t =>
    simp only [ht] at h
    have hb := checkTuringUpper_sound anchor_valid (buildSieve_valid F128.zero_encloses ht) h
    exact_mod_cast (ZetaWindow.count_prefix_le_N (show (1165 : ℝ) < (1165100 : ℝ) / 1000 by norm_num)).trans hb

/-! ### 3. Independent Window Certificates & Clean Adjacent Union `[1146, 1165]` -/

theorem window1_certified : ZetaWindow.Certified 1146 1155 (boxes1.map simpleBox) := by
  apply ZetaWindow.certified (left := 1146 * 2 ^ 80) (right := 1155 * 2 ^ 80) (by norm_num)
  · simp [ZetaWindow.q80]; norm_num
  · simp [ZetaWindow.q80]; norm_num
  · exact geom1
  · exact found1
  · rw [len1]
    exact ZetaWindow.window_bound (by norm_num) (by norm_num) prefix_lower_1146 prefix_upper_1155

theorem window2_certified : ZetaWindow.Certified 1155 1165 (boxes2.map simpleBox) := by
  apply ZetaWindow.certified (left := 1155 * 2 ^ 80) (right := 1165 * 2 ^ 80) (by norm_num)
  · simp [ZetaWindow.q80]; norm_num
  · simp [ZetaWindow.q80]; norm_num
  · exact geom2
  · exact found2
  · rw [len2]
    exact ZetaWindow.window_bound (by norm_num) (by norm_num) prefix_lower_1155 prefix_upper_1165

/-- Seamless union of the two independently certified adjacent windows `[1146, 1155]` and `[1155, 1165]`. -/
theorem union_certified :
    ZetaWindow.Certified 1146 1165 (boxes1.map simpleBox ++ boxes2.map simpleBox) :=
  window1_certified.append window2_certified

/-- Complete `Buthe.Spec.ValidZeroList 1146 1165` (16 simple critical-line zeros, Q80 width `≤ 2^{-64}`)! -/
theorem valid_zero_list_1146_1165 :
    Buthe.ValidZeroList 1146 1165 (boxes1.map simpleBox ++ boxes2.map simpleBox) :=
  union_certified.valid_zero_list

theorem critical_line_1146_1165 : Buthe.CriticalLineOn 1146 1165 :=
  valid_zero_list_1146_1165.1

#print axioms valid_zero_list_1146_1165

end Buthe.StageTwo.Opt.AdjacentQ80Union
