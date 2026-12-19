import Opt.FastRS

namespace Buthe.Opt.MidRange1e8.Stage2PrefixW6
open Complex Real Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
set_option maxRecDepth 262144
set_option maxHeartbeats 0

abbrev den : Nat := 1024

def anchorU0 : Nat := 839808
def anchor : ThetaAnchor :=
  { u0 := F128.ofInt anchorU0, invU0 := F128.ofRat false 1 anchorU0,
    logU0 := (log2F.smul 7).add (log3F.smul 8) }

theorem anchor_valid : anchor.Valid := by
  have hu : (anchorU0 : ℝ) = (2 : ℝ) ^ 7 * (3 : ℝ) ^ 8 := by unfold anchorU0; norm_num
  have hsum : ((log2F.smul 7).add (log3F.smul 8)).Encloses (Real.log (anchorU0 : ℝ)) := by
    convert F128.add_encloses (F128.smul_encloses 7 log2F_encloses) (F128.smul_encloses 8 log3F_encloses) using 1
    rw [hu, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  refine ⟨⟨(anchorU0 : ℝ), by unfold anchorU0; norm_num, by simpa [anchor] using F128.ofInt_encloses anchorU0, ?_, hsum⟩⟩
  simpa [anchor, sfrac_false_div] using F128.ofRat_encloses (b := anchorU0) (by unfold anchorU0; norm_num) false (a := 1)

def rsBrackets : List (Nat × Nat) := [
  (1843209, 1843241), (1844525, 1844557), (1845541, 1845573), (1847072, 1847104), (1848206, 1848238), (1849617, 1849665), (1849912, 1849960), (1852100, 1852148),
  (1852514, 1852562), (1853536, 1853568), (1854319, 1854351), (1855902, 1855934), (1857545, 1857577), (1858516, 1858548), (1859907, 1859955), (1860336, 1860384),
  (1861320, 1861352), (1862907, 1862939), (1863856, 1863888), (1865001, 1865033), (1866150, 1866182), (1867521, 1867553), (1869003, 1869035), (1869722, 1869754),
  (1870623, 1870655), (1872072, 1872104), (1872492, 1872524), (1873733, 1873765), (1875887, 1875919), (1876953, 1877001), (1877248, 1877296), (1878739, 1878771),
  (1879929, 1879961), (1880896, 1880928), (1882185, 1882217), (1882752, 1882784), (1884344, 1884376), (1885658, 1885690), (1887089, 1887121), (1888006, 1888038),
  (1889017, 1889049), (1889692, 1889724), (1890650, 1890682), (1892675, 1892707), (1893076, 1893108), (1895000, 1895032), (1895818, 1895850), (1896782, 1896814),
  (1897988, 1898020), (1899356, 1899388), (1900111, 1900143), (1900927, 1900959), (1902062, 1902094), (1904107, 1904139), (1905178, 1905210), (1906037, 1906069),
  (1906796, 1906828), (1908132, 1908164), (1909082, 1909114), (1910120, 1910152), (1911625, 1911657), (1912903, 1912935), (1913540, 1913572), (1915296, 1915328),
  (1916314, 1916346), (1917356, 1917404), (1917790, 1917838), (1919481, 1919513), (1919896, 1919928), (1922129, 1922161), (1923079, 1923111), (1924237, 1924269),
  (1925188, 1925220), (1925730, 1925762), (1927482, 1927514), (1928595, 1928627), (1929206, 1929238), (1930427, 1930459), (1932327, 1932359), (1933100, 1933132),
  (1934257, 1934289), (1935668, 1935764), (1935939, 1936035), (1937063, 1937095), (1938281, 1938313), (1940012, 1940044), (1941178, 1941210), (1942088, 1942120),
  (1943038, 1943070), (1944385, 1944417)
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

end Buthe.Opt.MidRange1e8.Stage2PrefixW6
