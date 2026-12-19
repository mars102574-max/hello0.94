import Opt.FastRS

namespace Buthe.Opt.MidRange1e8.Stage2PrefixTail
open Complex Real Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
set_option maxRecDepth 262144
set_option maxHeartbeats 0

abbrev den : Nat := 1024

def anchorU0 : Nat := 995328
def anchor : ThetaAnchor :=
  { u0 := F128.ofInt anchorU0, invU0 := F128.ofRat false 1 anchorU0,
    logU0 := (log2F.smul 12).add (log3F.smul 5) }

theorem anchor_valid : anchor.Valid := by
  have hu : (anchorU0 : ℝ) = (2 : ℝ) ^ 12 * (3 : ℝ) ^ 5 := by unfold anchorU0; norm_num
  have hsum : ((log2F.smul 12).add (log3F.smul 5)).Encloses (Real.log (anchorU0 : ℝ)) := by
    convert F128.add_encloses (F128.smul_encloses 12 log2F_encloses) (F128.smul_encloses 5 log3F_encloses) using 1
    rw [hu, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  refine ⟨⟨(anchorU0 : ℝ), by unfold anchorU0; norm_num, by simpa [anchor] using F128.ofInt_encloses anchorU0, ?_, hsum⟩⟩
  simpa [anchor, sfrac_false_div] using F128.ofRat_encloses (b := anchorU0) (by unfold anchorU0; norm_num) false (a := 1)

def tailBrackets : List (Nat × Nat) := [
  (2048429, 2048461), (2048936, 2048968), (2050950, 2050982), (2052223, 2052255), (2053184, 2053216), (2054027, 2054059), (2055280, 2055312), (2056604, 2056636),
  (2057381, 2057413), (2058381, 2058413), (2059269, 2059301), (2060824, 2060856), (2062189, 2062221), (2063535, 2063567), (2064398, 2064430), (2065179, 2065227),
  (2065788, 2065820), (2067711, 2067743), (2068346, 2068378), (2069689, 2069721), (2071071, 2071103), (2072123, 2072155), (2073060, 2073092), (2074484, 2074516),
  (2075364, 2075396), (2076219, 2076251), (2077252, 2077284), (2078075, 2078107), (2080497, 2080529), (2081183, 2081215), (2081794, 2081826), (2083368, 2083400)
]

def runTailRS : Bool :=
  match buildSieve F128.zero 5 32 with
  | some t => tailBrackets.all (fun p => checkRSSignChangeDirect anchor t 5 den p.1 p.2)
  | none => false

theorem tail_ok : runTailRS = true := by decide +kernel

theorem tail_hasZero : ∀ p ∈ tailBrackets,
    ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)),
      riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  have h := tail_ok; unfold runTailRS at h
  cases ht : buildSieve F128.zero 5 32 with
  | none => simp [ht] at h
  | some t =>
    simp only [ht] at h
    have hAll := List.all_eq_true.mp h
    exact fun p hp => checkRSSignChangeDirect_sound anchor_valid (buildSieve_valid F128.zero_encloses ht) (hAll p hp)

end Buthe.Opt.MidRange1e8.Stage2PrefixTail
