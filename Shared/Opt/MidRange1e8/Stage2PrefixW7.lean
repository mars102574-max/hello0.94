import Opt.FastRS

namespace Buthe.Opt.MidRange1e8.Stage2PrefixW7
open Complex Real Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
set_option maxRecDepth 262144
set_option maxHeartbeats 0

abbrev den : Nat := 1024

def anchorU0 : Nat := 944784
def anchor : ThetaAnchor :=
  { u0 := F128.ofInt anchorU0, invU0 := F128.ofRat false 1 anchorU0,
    logU0 := (log2F.smul 4).add (log3F.smul 10) }

theorem anchor_valid : anchor.Valid := by
  have hu : (anchorU0 : ℝ) = (2 : ℝ) ^ 4 * (3 : ℝ) ^ 10 := by unfold anchorU0; norm_num
  have hsum : ((log2F.smul 4).add (log3F.smul 10)).Encloses (Real.log (anchorU0 : ℝ)) := by
    convert F128.add_encloses (F128.smul_encloses 4 log2F_encloses) (F128.smul_encloses 10 log3F_encloses) using 1
    rw [hu, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  refine ⟨⟨(anchorU0 : ℝ), by unfold anchorU0; norm_num, by simpa [anchor] using F128.ofInt_encloses anchorU0, ?_, hsum⟩⟩
  simpa [anchor, sfrac_false_div] using F128.ofRat_encloses (b := anchorU0) (by unfold anchorU0; norm_num) false (a := 1)

def rsBrackets : List (Nat × Nat) := [
  (1946170, 1946202), (1947521, 1947553), (1948456, 1948488), (1949771, 1949803), (1951833, 1951865), (1952332, 1952380), (1953093, 1953125), (1954219, 1954251),
  (1955277, 1955309), (1956575, 1956607), (1957570, 1957602), (1959083, 1959115), (1960281, 1960313), (1961000, 1961032), (1962589, 1962621), (1963345, 1963377),
  (1964813, 1964861), (1965245, 1965293), (1966000, 1966032), (1968216, 1968248), (1969424, 1969456), (1970217, 1970249), (1971422, 1971454), (1972425, 1972457),
  (1973048, 1973080), (1974684, 1974716), (1975779, 1975811), (1976569, 1976601), (1978106, 1978138), (1979249, 1979281), (1980826, 1980858), (1981322, 1981370),
  (1982371, 1982403), (1983342, 1983374), (1984464, 1984496), (1985571, 1985603), (1987545, 1987577), (1988411, 1988443), (1989241, 1989273), (1989993, 1990025),
  (1991821, 1991853), (1992609, 1992641), (1993313, 1993345), (1994651, 1994683), (1995791, 1995823), (1997545, 1997577), (1998358, 1998390), (1999703, 1999735),
  (2000315, 2000347), (2001309, 2001341), (2002227, 2002259), (2003797, 2003829), (2005298, 2005330), (2005848, 2005880), (2007453, 2007485), (2008416, 2008448),
  (2009311, 2009343), (2010732, 2010764), (2011486, 2011518), (2012531, 2012563), (2013288, 2013320), (2015699, 2015731), (2016289, 2016321), (2017576, 2017608),
  (2018140, 2018172), (2019282, 2019314), (2020523, 2020555), (2021716, 2021748), (2022467, 2022499), (2026277, 2026309), (2027885, 2027917), (2028428, 2028476),
  (2029295, 2029327), (2030231, 2030263), (2031522, 2031554), (2033051, 2033083), (2034423, 2034455), (2035558, 2035606), (2035946, 2035994), (2037439, 2037471),
  (2038234, 2038266), (2039794, 2039826), (2040596, 2040628), (2041407, 2041439), (2043037, 2043069), (2044703, 2044735), (2045312, 2045344), (2046222, 2046254),
  (2047519, 2047551)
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

end Buthe.Opt.MidRange1e8.Stage2PrefixW7
