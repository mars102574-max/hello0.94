import Opt.FastRS

namespace Buthe.Opt.MidRange1e8.Stage2PrefixW2
open Complex Real Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
set_option maxRecDepth 262144
set_option maxHeartbeats 0

abbrev den : Nat := 1024

def anchorU0 : Nat := 524288
def anchor : ThetaAnchor :=
  { u0 := F128.ofInt anchorU0, invU0 := F128.ofRat false 1 anchorU0,
    logU0 := (log2F.smul 19).add (log3F.smul 0) }

theorem anchor_valid : anchor.Valid := by
  have hu : (anchorU0 : ℝ) = (2 : ℝ) ^ 19 * (3 : ℝ) ^ 0 := by unfold anchorU0; norm_num
  have hsum : ((log2F.smul 19).add (log3F.smul 0)).Encloses (Real.log (anchorU0 : ℝ)) := by
    convert F128.add_encloses (F128.smul_encloses 19 log2F_encloses) (F128.smul_encloses 0 log3F_encloses) using 1
    rw [hu, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  refine ⟨⟨(anchorU0 : ℝ), by unfold anchorU0; norm_num, by simpa [anchor] using F128.ofInt_encloses anchorU0, ?_, hsum⟩⟩
  simpa [anchor, sfrac_false_div] using F128.ofRat_encloses (b := anchorU0) (by unfold anchorU0; norm_num) false (a := 1)

def rsBrackets : List (Nat × Nat) := [
  (1434021, 1434053), (1436202, 1436250), (1436621, 1436669), (1437686, 1437718), (1439387, 1439419), (1440839, 1440871), (1441916, 1441948), (1443120, 1443168),
  (1443841, 1443889), (1445111, 1445143), (1445837, 1445869), (1447759, 1447791), (1449512, 1449608), (1449712, 1449808), (1451097, 1451129), (1452730, 1452762),
  (1453473, 1453505), (1454491, 1454523), (1455959, 1455991), (1456584, 1456616), (1458634, 1458666), (1460078, 1460110), (1460861, 1460909), (1461598, 1461646),
  (1462863, 1462895), (1463946, 1463978), (1465552, 1465584), (1466403, 1466435), (1468218, 1468250), (1468999, 1469031), (1470134, 1470166), (1471704, 1471736),
  (1472494, 1472542), (1473460, 1473508), (1474158, 1474190), (1476552, 1476584), (1477525, 1477557), (1478683, 1478715), (1479738, 1479770), (1480514, 1480546),
  (1481944, 1481976), (1483068, 1483100), (1484261, 1484293), (1485576, 1485608), (1486663, 1486695), (1488603, 1488651), (1489103, 1489151), (1490224, 1490256),
  (1491100, 1491132), (1492504, 1492536), (1493379, 1493411), (1495729, 1495761), (1496299, 1496331), (1497345, 1497377), (1498390, 1498422), (1499834, 1499866),
  (1501055, 1501087), (1501686, 1501718), (1502913, 1502945), (1504596, 1504628), (1506254, 1506286), (1506678, 1506726), (1508349, 1508397), (1509084, 1509148),
  (1509560, 1509608), (1511502, 1511534), (1512878, 1512910), (1513908, 1513940), (1515258, 1515290), (1516289, 1516321), (1517516, 1517548), (1518610, 1518642),
  (1519747, 1519779), (1520438, 1520470), (1521823, 1521855), (1523815, 1523847), (1524979, 1525011), (1525706, 1525754), (1526431, 1526463), (1527976, 1528008),
  (1529155, 1529187), (1529999, 1530031), (1531651, 1531683), (1532979, 1533011), (1533677, 1533709), (1535616, 1535648)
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

end Buthe.Opt.MidRange1e8.Stage2PrefixW2
