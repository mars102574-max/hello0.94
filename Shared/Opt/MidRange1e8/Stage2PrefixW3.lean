import Opt.FastRS

namespace Buthe.Opt.MidRange1e8.Stage2PrefixW3
open Complex Real Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
set_option maxRecDepth 262144
set_option maxHeartbeats 0

abbrev den : Nat := 1024

def anchorU0 : Nat := 589824
def anchor : ThetaAnchor :=
  { u0 := F128.ofInt anchorU0, invU0 := F128.ofRat false 1 anchorU0,
    logU0 := (log2F.smul 16).add (log3F.smul 2) }

theorem anchor_valid : anchor.Valid := by
  have hu : (anchorU0 : ℝ) = (2 : ℝ) ^ 16 * (3 : ℝ) ^ 2 := by unfold anchorU0; norm_num
  have hsum : ((log2F.smul 16).add (log3F.smul 2)).Encloses (Real.log (anchorU0 : ℝ)) := by
    convert F128.add_encloses (F128.smul_encloses 16 log2F_encloses) (F128.smul_encloses 2 log3F_encloses) using 1
    rw [hu, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  refine ⟨⟨(anchorU0 : ℝ), by unfold anchorU0; norm_num, by simpa [anchor] using F128.ofInt_encloses anchorU0, ?_, hsum⟩⟩
  simpa [anchor, sfrac_false_div] using F128.ofRat_encloses (b := anchorU0) (by unfold anchorU0; norm_num) false (a := 1)

def rsBrackets : List (Nat × Nat) := [
  (1536336, 1536384), (1537130, 1537162), (1538386, 1538418), (1539149, 1539181), (1541372, 1541404), (1542285, 1542317), (1543569, 1543601), (1544435, 1544467),
  (1545487, 1545519), (1546625, 1546657), (1548193, 1548225), (1548876, 1548908), (1549900, 1549932), (1552069, 1552101), (1552814, 1552846), (1554129, 1554161),
  (1554841, 1554873), (1556199, 1556231), (1556744, 1556776), (1558412, 1558444), (1560034, 1560066), (1561302, 1561334), (1561817, 1561849), (1563174, 1563206),
  (1564698, 1564730), (1565699, 1565763), (1566043, 1566107), (1567749, 1567781), (1568980, 1569012), (1570684, 1570716), (1571867, 1571899), (1572604, 1572652),
  (1573484, 1573516), (1574539, 1574571), (1576230, 1576262), (1576975, 1577007), (1578728, 1578760), (1579500, 1579532), (1581162, 1581194), (1581895, 1581927),
  (1583181, 1583213), (1584409, 1584457), (1584930, 1584978), (1586028, 1586060), (1588488, 1588520), (1589239, 1589271), (1589986, 1590018), (1591440, 1591472),
  (1592223, 1592255), (1593495, 1593527), (1594756, 1594788), (1595723, 1595755), (1597200, 1597232), (1598322, 1598354), (1599892, 1599924), (1600891, 1600923),
  (1601694, 1601742), (1602458, 1602490), (1603841, 1603873), (1605230, 1605262), (1606663, 1606695), (1608186, 1608218), (1608726, 1608774), (1609554, 1609586),
  (1611562, 1611594), (1611988, 1612036), (1613437, 1613469), (1613973, 1614005), (1615978, 1616010), (1617406, 1617438), (1618285, 1618317), (1619300, 1619332),
  (1620289, 1620321), (1621380, 1621412), (1622240, 1622272), (1624348, 1624380), (1625076, 1625108), (1626263, 1626295), (1627487, 1627519), (1628992, 1629040),
  (1629461, 1629509), (1630844, 1630876), (1631815, 1631847), (1632693, 1632725), (1634784, 1634816), (1636045, 1636077), (1636767, 1636799), (1637986, 1638034)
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

end Buthe.Opt.MidRange1e8.Stage2PrefixW3
