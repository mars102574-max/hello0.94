import Opt.FastRS

namespace Buthe.Opt.MidRange1e8.Stage2PrefixW1
open Complex Real Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
set_option maxRecDepth 262144
set_option maxHeartbeats 0

abbrev den : Nat := 1024

def anchorU0 : Nat := 442368
def anchor : ThetaAnchor :=
  { u0 := F128.ofInt anchorU0, invU0 := F128.ofRat false 1 anchorU0,
    logU0 := (log2F.smul 14).add (log3F.smul 3) }

theorem anchor_valid : anchor.Valid := by
  have hu : (anchorU0 : ℝ) = (2 : ℝ) ^ 14 * (3 : ℝ) ^ 3 := by unfold anchorU0; norm_num
  have hsum : ((log2F.smul 14).add (log3F.smul 3)).Encloses (Real.log (anchorU0 : ℝ)) := by
    convert F128.add_encloses (F128.smul_encloses 14 log2F_encloses) (F128.smul_encloses 3 log3F_encloses) using 1
    rw [hu, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  refine ⟨⟨(anchorU0 : ℝ), by unfold anchorU0; norm_num, by simpa [anchor] using F128.ofInt_encloses anchorU0, ?_, hsum⟩⟩
  simpa [anchor, sfrac_false_div] using F128.ofRat_encloses (b := anchorU0) (by unfold anchorU0; norm_num) false (a := 1)

def rsBrackets : List (Nat × Nat) := [
  (1331686, 1331718), (1332707, 1332755), (1333587, 1333619), (1334536, 1334568), (1336715, 1336747), (1337849, 1337881), (1338626, 1338658), (1340380, 1340428),
  (1340824, 1340872), (1342506, 1342538), (1343438, 1343470), (1344528, 1344560), (1345574, 1345606), (1347785, 1347817), (1348667, 1348699), (1349783, 1349831),
  (1350579, 1350627), (1351593, 1351625), (1353331, 1353363), (1353976, 1354008), (1355990, 1356022), (1357027, 1357059), (1357790, 1357822), (1359483, 1359515),
  (1362344, 1362376), (1363775, 1363807), (1365666, 1365698), (1366765, 1366797), (1367736, 1367768), (1368755, 1368787), (1369777, 1369809), (1371041, 1371073),
  (1372581, 1372613), (1373338, 1373370), (1374815, 1374847), (1376400, 1376432), (1377721, 1377817), (1377981, 1378077), (1379836, 1379884), (1380346, 1380394),
  (1381447, 1381479), (1383711, 1383743), (1384648, 1384680), (1385943, 1385991), (1386356, 1386404), (1388201, 1388233), (1389148, 1389180), (1390342, 1390374),
  (1391047, 1391079), (1393027, 1393059), (1394051, 1394083), (1395719, 1395751), (1396588, 1396636), (1397302, 1397350), (1398250, 1398282), (1399899, 1399931),
  (1401154, 1401186), (1402543, 1402575), (1403861, 1403893), (1404591, 1404623), (1406144, 1406176), (1407119, 1407151), (1408294, 1408326), (1409174, 1409206),
  (1410214, 1410246), (1412780, 1412812), (1413248, 1413296), (1414204, 1414236), (1415506, 1415538), (1416481, 1416513), (1417655, 1417687), (1418904, 1418936),
  (1420606, 1420638), (1421216, 1421248), (1422899, 1422931), (1424066, 1424098), (1425234, 1425282), (1426043, 1426091), (1426860, 1426892), (1428345, 1428377),
  (1430045, 1430077), (1431367, 1431399), (1432394, 1432426), (1433412, 1433460)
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

end Buthe.Opt.MidRange1e8.Stage2PrefixW1
