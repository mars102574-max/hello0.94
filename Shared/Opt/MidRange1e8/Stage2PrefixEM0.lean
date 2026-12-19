import Opt.MidRange1e8.DirectEMFallback

namespace Buthe.Opt.MidRange1e8.Stage2PrefixEM0
open Complex Real Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open Buthe.Opt.MidRange1e8.DirectEMFallback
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

def emBrackets : List (Nat × Nat) := [
  (1360893, 1360989), (1361058, 1361154)
]

theorem em_0_ok : checkDirectEMBracket 9 500 24 1300 1400 1429707784409250923133116940 1237940039285380274899124224 anchor (1360893 * (2 ^ 80 / den)) (1360989 * (2 ^ 80 / den)) = true := by decide +kernel
theorem em_1_ok : checkDirectEMBracket 9 500 24 1300 1400 1429707784409250923133116940 1237940039285380274899124224 anchor (1361058 * (2 ^ 80 / den)) (1361154 * (2 ^ 80 / den)) = true := by decide +kernel

theorem em_hasZero : ∀ p ∈ emBrackets,
    ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)),
      riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  have hPhase : 12 / (1300 : ℝ) ^ 4 ≤ (1429707784409250923133116940 : ℝ) / (Q : Nat) := by unfold Q BITS; norm_num
  have hRem : let B : Nat := 1400 + 2 * 24 + 3
      (B : ℝ) / (1 / 2 + (2 * 24 + 1 : Nat)) * (4 / (6 : ℝ) ^ (2 * 24 + 2) * (B : ℝ) ^ (2 * 24 + 1) * ((500 : ℝ) ^ (2 * 24 + 1))⁻¹) ≤ (1237940039285380274899124224 : ℝ) / (Q : Nat) := by
    dsimp only; unfold Q BITS; norm_num
  have hSc : ∃ s : Nat, 0 < s ∧ den * s = 2 ^ 80 := ⟨1180591620717411303424, by decide, by decide⟩
  intro p hp; simp only [emBrackets, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact checkDirectEMBracket_zero (by decide) hSc (by decide) (by decide) (by decide) (by decide) (by decide) anchor_valid hPhase hRem em_0_ok
  · exact checkDirectEMBracket_zero (by decide) hSc (by decide) (by decide) (by decide) (by decide) (by decide) anchor_valid hPhase hRem em_1_ok

end Buthe.Opt.MidRange1e8.Stage2PrefixEM0
