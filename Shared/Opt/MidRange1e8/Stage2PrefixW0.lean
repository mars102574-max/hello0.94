import Opt.FastRS

namespace Buthe.Opt.MidRange1e8.Stage2PrefixW0
open Complex Real Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
set_option maxRecDepth 262144
set_option maxHeartbeats 0

abbrev den : Nat := 1024

def anchorU0 : Nat := 393216
def anchor : ThetaAnchor :=
  { u0 := F128.ofInt anchorU0, invU0 := F128.ofRat false 1 anchorU0,
    logU0 := (log2F.smul 17).add (log3F.smul 1) }

theorem anchor_valid : anchor.Valid := by
  have hu : (anchorU0 : ℝ) = (2 : ℝ) ^ 17 * (3 : ℝ) ^ 1 := by unfold anchorU0; norm_num
  have hsum : ((log2F.smul 17).add (log3F.smul 1)).Encloses (Real.log (anchorU0 : ℝ)) := by
    convert F128.add_encloses (F128.smul_encloses 17 log2F_encloses) (F128.smul_encloses 1 log3F_encloses) using 1
    rw [hu, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  refine ⟨⟨(anchorU0 : ℝ), by unfold anchorU0; norm_num, by simpa [anchor] using F128.ofInt_encloses anchorU0, ?_, hsum⟩⟩
  simpa [anchor, sfrac_false_div] using F128.ofRat_encloses (b := anchorU0) (by unfold anchorU0; norm_num) false (a := 1)

def rsBrackets : List (Nat × Nat) := [
  (1240474, 1240506), (1241188, 1241220), (1242709, 1242741), (1244543, 1244575), (1245356, 1245388), (1246371, 1246403), (1248283, 1248331), (1248861, 1248909),
  (1250100, 1250132), (1250997, 1251029), (1252287, 1252319), (1254403, 1254435), (1255260, 1255292), (1256661, 1256709), (1257363, 1257411), (1258268, 1258300),
  (1260103, 1260135), (1261104, 1261136), (1262094, 1262126), (1263884, 1263916), (1265139, 1265171), (1266057, 1266089), (1267657, 1267721), (1268148, 1268212),
  (1269223, 1269255), (1270577, 1270609), (1272896, 1272928), (1273359, 1273407), (1274712, 1274744), (1275536, 1275568), (1277294, 1277326), (1278001, 1278033),
  (1279124, 1279156), (1280673, 1280705), (1281684, 1281716), (1283746, 1283778), (1284514, 1284562), (1285514, 1285562), (1286306, 1286354), (1287706, 1287738),
  (1288974, 1289006), (1290577, 1290609), (1291874, 1291906), (1292842, 1292874), (1293989, 1294021), (1295300, 1295332), (1296551, 1296583), (1297581, 1297645),
  (1297968, 1298016), (1300586, 1300618), (1301626, 1301658), (1302598, 1302630), (1303803, 1303835), (1304761, 1304793), (1305678, 1305710), (1307470, 1307502),
  (1308413, 1308445), (1310021, 1310053), (1310864, 1310896), (1312577, 1312609), (1313745, 1313841), (1314087, 1314183), (1315675, 1315707), (1316536, 1316568),
  (1318292, 1318324), (1320089, 1320121), (1321019, 1321115), (1321340, 1321436), (1322937, 1322969), (1324522, 1324554), (1325161, 1325193), (1326438, 1326470),
  (1327908, 1327940), (1329399, 1329431), (1330575, 1330607)
]

def runRS : Bool :=
  match buildSieve F128.zero 5 32 with
  | some t => rsBrackets.all (fun p => checkRSSignChangeDirect anchor t 5 den p.1 p.2)
  | none => false

theorem rs_ok : runRS = true := by decide +kernel

theorem rs_hasZero : ∀ p ∈ rsBrackets,
    ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)),
      riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  have h := rs_ok; unfold runRS at h
  cases ht : buildSieve F128.zero 5 32 with
  | none => simp [ht] at h
  | some t =>
    simp only [ht] at h
    have hAll := List.all_eq_true.mp h
    exact fun p hp => checkRSSignChangeDirect_sound anchor_valid (buildSieve_valid F128.zero_encloses ht) (hAll p hp)

end Buthe.Opt.MidRange1e8.Stage2PrefixW0
