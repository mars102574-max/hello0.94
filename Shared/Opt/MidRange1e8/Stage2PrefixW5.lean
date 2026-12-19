import Opt.FastRS

namespace Buthe.Opt.MidRange1e8.Stage2PrefixW5
open Complex Real Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
set_option maxRecDepth 262144
set_option maxHeartbeats 0

abbrev den : Nat := 1024

def anchorU0 : Nat := 746496
def anchor : ThetaAnchor :=
  { u0 := F128.ofInt anchorU0, invU0 := F128.ofRat false 1 anchorU0,
    logU0 := (log2F.smul 10).add (log3F.smul 6) }

theorem anchor_valid : anchor.Valid := by
  have hu : (anchorU0 : ℝ) = (2 : ℝ) ^ 10 * (3 : ℝ) ^ 6 := by unfold anchorU0; norm_num
  have hsum : ((log2F.smul 10).add (log3F.smul 6)).Encloses (Real.log (anchorU0 : ℝ)) := by
    convert F128.add_encloses (F128.smul_encloses 10 log2F_encloses) (F128.smul_encloses 6 log3F_encloses) using 1
    rw [hu, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  refine ⟨⟨(anchorU0 : ℝ), by unfold anchorU0; norm_num, by simpa [anchor] using F128.ofInt_encloses anchorU0, ?_, hsum⟩⟩
  simpa [anchor, sfrac_false_div] using F128.ofRat_encloses (b := anchorU0) (by unfold anchorU0; norm_num) false (a := 1)

def rsBrackets : List (Nat × Nat) := [
  (1741624, 1741656), (1742653, 1742685), (1743777, 1743809), (1745178, 1745210), (1747190, 1747222), (1747550, 1747598), (1748886, 1748918), (1749500, 1749532),
  (1750800, 1750832), (1752189, 1752221), (1753231, 1753263), (1754153, 1754185), (1755854, 1755886), (1756989, 1757021), (1757956, 1757988), (1759190, 1759222),
  (1760193, 1760225), (1760982, 1761014), (1761774, 1761806), (1764177, 1764209), (1764882, 1764914), (1766112, 1766144), (1767038, 1767070), (1768028, 1768060),
  (1769627, 1769659), (1770116, 1770148), (1771528, 1771560), (1772543, 1772575), (1773992, 1774024), (1775437, 1775469), (1776796, 1776844), (1777248, 1777312),
  (1777961, 1777993), (1779587, 1779619), (1780498, 1780530), (1781917, 1781949), (1783566, 1783598), (1784271, 1784303), (1785253, 1785285), (1786579, 1786611),
  (1787988, 1788020), (1788498, 1788530), (1789712, 1789744), (1790514, 1790546), (1792827, 1792859), (1793641, 1793673), (1794556, 1794588), (1795733, 1795765),
  (1796854, 1796902), (1797278, 1797310), (1799200, 1799232), (1800160, 1800192), (1801446, 1801478), (1802444, 1802476), (1804123, 1804155), (1804782, 1804814),
  (1806032, 1806064), (1806926, 1806958), (1807754, 1807786), (1809060, 1809092), (1810719, 1810751), (1812396, 1812444), (1812698, 1812762), (1813706, 1813738),
  (1814848, 1814880), (1816452, 1816484), (1817236, 1817268), (1817934, 1817966), (1819894, 1819926), (1820699, 1820731), (1822246, 1822278), (1823385, 1823417),
  (1824092, 1824124), (1825202, 1825234), (1825863, 1825895), (1827423, 1827455), (1829198, 1829230), (1829922, 1829954), (1831116, 1831148), (1832168, 1832200),
  (1833404, 1833436), (1834229, 1834261), (1835623, 1835655), (1836554, 1836586), (1837223, 1837255), (1839564, 1839596), (1840497, 1840529), (1841287, 1841319),
  (1842397, 1842429)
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

end Buthe.Opt.MidRange1e8.Stage2PrefixW5
