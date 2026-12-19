import Opt.FastRS

namespace Buthe.Opt.MidRange1e8.Stage2PrefixW4
open Complex Real Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
set_option maxRecDepth 262144
set_option maxHeartbeats 0

abbrev den : Nat := 1024

def anchorU0 : Nat := 663552
def anchor : ThetaAnchor :=
  { u0 := F128.ofInt anchorU0, invU0 := F128.ofRat false 1 anchorU0,
    logU0 := (log2F.smul 13).add (log3F.smul 4) }

theorem anchor_valid : anchor.Valid := by
  have hu : (anchorU0 : ℝ) = (2 : ℝ) ^ 13 * (3 : ℝ) ^ 4 := by unfold anchorU0; norm_num
  have hsum : ((log2F.smul 13).add (log3F.smul 4)).Encloses (Real.log (anchorU0 : ℝ)) := by
    convert F128.add_encloses (F128.smul_encloses 13 log2F_encloses) (F128.smul_encloses 4 log3F_encloses) using 1
    rw [hu, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  refine ⟨⟨(anchorU0 : ℝ), by unfold anchorU0; norm_num, by simpa [anchor] using F128.ofInt_encloses anchorU0, ?_, hsum⟩⟩
  simpa [anchor, sfrac_false_div] using F128.ofRat_encloses (b := anchorU0) (by unfold anchorU0; norm_num) false (a := 1)

def rsBrackets : List (Nat × Nat) := [
  (1638425, 1638473), (1640342, 1640374), (1641267, 1641299), (1642127, 1642159), (1644038, 1644070), (1644828, 1644860), (1646122, 1646154), (1647432, 1647464),
  (1648595, 1648691), (1648852, 1648948), (1650096, 1650128), (1651777, 1651809), (1653448, 1653480), (1654332, 1654364), (1655176, 1655208), (1656544, 1656576),
  (1657366, 1657398), (1658815, 1658847), (1659657, 1659689), (1661013, 1661045), (1661913, 1661945), (1664006, 1664038), (1664987, 1665035), (1665410, 1665458),
  (1666806, 1666838), (1667788, 1667820), (1668754, 1668786), (1670327, 1670359), (1671969, 1672001), (1672701, 1672733), (1673729, 1673761), (1674960, 1674992),
  (1676363, 1676395), (1677283, 1677331), (1677910, 1677942), (1679161, 1679193), (1681289, 1681321), (1681894, 1681926), (1683596, 1683628), (1684163, 1684211),
  (1685052, 1685084), (1686128, 1686160), (1687813, 1687845), (1688681, 1688713), (1690011, 1690043), (1691358, 1691390), (1692319, 1692351), (1693891, 1693923),
  (1694416, 1694464), (1695547, 1695579), (1696869, 1696901), (1697333, 1697365), (1699844, 1699876), (1700705, 1700737), (1701697, 1701745), (1702258, 1702290),
  (1703979, 1704011), (1704911, 1704943), (1705843, 1705875), (1707239, 1707271), (1708393, 1708425), (1709726, 1709758), (1711136, 1711168), (1712096, 1712128),
  (1713090, 1713138), (1713840, 1713872), (1714824, 1714856), (1716579, 1716611), (1717940, 1717972), (1718901, 1718933), (1720384, 1720416), (1720813, 1720861),
  (1722160, 1722192), (1723656, 1723688), (1724568, 1724616), (1724972, 1725004), (1726879, 1726911), (1728578, 1728610), (1729452, 1729484), (1730240, 1730272),
  (1731613, 1731661), (1732096, 1732128), (1733670, 1733702), (1734658, 1734690), (1736517, 1736549), (1737359, 1737391), (1738063, 1738095), (1739995, 1740027),
  (1740750, 1740782)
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

end Buthe.Opt.MidRange1e8.Stage2PrefixW4
