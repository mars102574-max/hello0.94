import Opt.FewBlockBuilder
import Opt.FastRS

/-!
# Direct `F128` Euler–Maclaurin Close-Pair Fallback (`Opt/MidRange1e8/DirectEMFallback.lean`)

Compact, self-contained 1-shot reflected checker `checkDirectEMBracket` for isolated
low-height close pairs where `FastRS`'s `RS₀` remainder exceeds `|Z(mid)|`
(e.g. `#922/#923` at `t ≈ 1329.12` and `#1496/#1497` at `t ≈ 1977.22`).
-/

namespace Buthe.Opt.MidRange1e8.DirectEMFallback

open Complex Real Finset Buthe Buthe.StageTwo Buthe.StageTwo.ZetaWindow Buthe.StageTwo.Opt Native Enclosure HighEndpoint

set_option maxRecDepth 262144
set_option maxHeartbeats 400000

private lemma midCoeff_zero_eq_headSumC (tR : ℝ) {N : Nat} (hN : 1 ≤ N) :
    midCoeff tR 0 1 N 0 = BSN.headSumC (1 / 2 + I * (tR : ℂ)) N := by
  have h0 : BSN.headSumC (1 / 2 + I * (tR : ℂ)) 1 = 0 := by simp [BSN.headSumC]
  have hblk := BSN.head_add_block (1 / 2 + I * (tR : ℂ)) 1 (N - 1) N
    (Nat.ble_eq.mpr (by decide : 1 ≤ 1)) (Nat.beq_eq.mpr (Nat.add_sub_of_le hN))
  rw [h0, zero_add] at hblk
  rw [hblk]; unfold midCoeff BSN.dirichletBlockValue
  rw [Nat.add_sub_of_le hN]
  refine Finset.sum_congr rfl fun n _ => by simp

/-- Direct `F128` head sum `∑_{n=1}^{N-1} n^{-(1/2 + i t)}` from a valid `FreqTree`. -/
def evalHeadFromTree (t : FreqTree) (d N : Nat) : Option C128 := do
  let cs ← accumBlockCoeffs t d F128.zero 1 1 (N - 1)
  match cs with
  | [h] => some h
  | _ => none

theorem evalHeadFromTree_encloses {tR : ℝ} {d N : Nat} {t : FreqTree} {out : C128}
    (ht : t.Valid tR d) (hN1 : 1 ≤ N) (hNlim : N ≤ 2 ^ d)
    (h : evalHeadFromTree t d N = some out) :
    out.Encloses (BSN.headSumC (1 / 2 + I * (tR : ℂ)) N) := by
  unfold evalHeadFromTree at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨cs, hcs, hmatch⟩ := h
  cases cs with
  | nil => cases hmatch
  | cons a rest =>
    cases rest with
    | cons _ _ => cases hmatch
    | nil =>
      simp only [Option.some.injEq] at hmatch; subst out
      obtain ⟨_, hE⟩ := accumBlockCoeffs_encloses ht F128.zero_encloses 1 1 (N - 1) [a] (by omega) hcs
      have h0 := hE 0 (by decide)
      rw [Nat.add_sub_of_le hN1, midCoeff_zero_eq_headSumC tR hN1] at h0
      simpa using h0

/-- 1-shot reflected Euler–Maclaurin sign-change check on Q80 bracket `[loQ80, hiQ80]`. -/
def checkDirectEMBracket (d N M tMin tMax phaseCoeff emRem : Nat) (a : ThetaAnchor)
    (loQ80 hiQ80 : Nat) : Bool :=
  match buildSieve (F128.ofQ80 loQ80) d (N + 1), buildSieve (F128.ofQ80 hiQ80) d (N + 1) with
  | some tL, some tR =>
    match tL.get d N, evalHeadFromTree tL d N, evalHeadFromTree tR d N with
    | some eN, some headL, some headR =>
      let ctx : TailCtx := {
        N := N, M := M, tMin := tMin, tMax := tMax,
        invN := F128.ofRat false 1 N,
        logN := eN.lg, invSqrtN := eN.invSq,
        u0 := a.u0, invU0 := a.invU0, logU0 := a.logU0,
        phaseCoeff := phaseCoeff, emRem := emRem
      }
      checkPairWithHeads ctx (bernTable128.take M) loQ80 hiQ80 headL headR
    | _, _, _ => false
  | _, _ => false

theorem checkDirectEMBracket_zero
    {d N M tMin tMax phaseCoeff emRem den lo hi : Nat} {a : ThetaAnchor}
    (hdenPos : 0 < den)
    (hScale : ∃ s : Nat, 0 < s ∧ den * s = 2 ^ 80)
    (hN1 : 1 ≤ N) (hNlim : N + 1 ≤ 2 ^ d) (hM48 : M ≤ 48)
    (hMin : 1 ≤ tMin) (hRange : tMin ≤ tMax)
    (ha : a.Valid)
    (hPhase : 12 / (tMin : ℝ) ^ 4 ≤ (phaseCoeff : ℝ) / (Q : Nat))
    (hRem :
      let B : Nat := tMax + 2 * M + 3
      (B : ℝ) / (1 / 2 + (2 * M + 1 : Nat)) *
        (4 / (6 : ℝ) ^ (2 * M + 2) * (B : ℝ) ^ (2 * M + 1) *
          ((N : ℝ) ^ (2 * M + 1))⁻¹) ≤ (emRem : ℝ) / (Q : Nat))
    (hok : checkDirectEMBracket d N M tMin tMax phaseCoeff emRem a
             (lo * (2 ^ 80 / den)) (hi * (2 ^ 80 / den)) = true) :
    ∃ t ∈ Set.Ioo ((lo : ℝ) / (den : ℝ)) ((hi : ℝ) / (den : ℝ)),
      riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  obtain ⟨s, hsPos, hds⟩ := hScale
  have hdiv : 2 ^ 80 / den = s := by rw [← hds, Nat.mul_div_cancel_left s hdenPos]
  rw [hdiv] at hok
  unfold checkDirectEMBracket at hok
  cases htL : buildSieve (F128.ofQ80 (lo * s)) d (N + 1) with
  | none => simp [htL] at hok
  | some tL =>
    cases htR : buildSieve (F128.ofQ80 (hi * s)) d (N + 1) with
    | none => simp [htL, htR] at hok
    | some tR =>
      simp only [htL, htR] at hok
      cases heN : tL.get d N with
      | none => simp [heN] at hok
      | some eN =>
        cases hhL : evalHeadFromTree tL d N with
        | none => simp [heN, hhL] at hok
        | some headL =>
          cases hhR : evalHeadFromTree tR d N with
          | none => simp [heN, hhL, hhR] at hok
          | some headR =>
            simp only [heN, hhL, hhR] at hok
            have htLV := buildSieve_valid (F128.ofQ80_encloses (lo * s)) htL
            have htRV := buildSieve_valid (F128.ofQ80_encloses (hi * s)) htR
            have heNV := htLV.2 N (by omega) eN heN
            let ctx : TailCtx := {
              N := N, M := M, tMin := tMin, tMax := tMax,
              invN := F128.ofRat false 1 N, logN := eN.lg, invSqrtN := eN.invSq,
              u0 := a.u0, invU0 := a.invU0, logU0 := a.logU0,
              phaseCoeff := phaseCoeff, emRem := emRem
            }
            have hctxV : ctx.Valid := {
              hN := hN1, hM := hM48, hMin := hMin, hRange := hRange,
              hInvN := by simpa [ctx, sfrac_false_div] using F128.ofRat_encloses (by omega : 0 < N) false (a := 1),
              hLogN := heNV.2.1, hInvSqrtN := heNV.2.2.1,
              hAnchor := ha.1, hPhase := hPhase, hRem := hRem
            }
            have hbsLen : (bernTable128.take M).length = ctx.M := by
              rw [List.length_take, bernTable128_length]; exact Nat.min_eq_left hM48
            have hNle2d : N ≤ 2 ^ d := by omega
            have hhz := checkPairWithHeads_sound hctxV hbsLen (bernGood128_take bernTable128_good M)
              (evalHeadFromTree_encloses htLV hN1 hNle2d hhL)
              (evalHeadFromTree_encloses htRV hN1 hNle2d hhR) hok
            obtain ⟨z, hre, hlo, hhi, hζ⟩ := hhz
            have hqEq : ∀ n : Nat, (q80 (n * s) : ℝ) = (n : ℝ) / (den : ℝ) := fun n => by
              unfold q80; push_cast
              have h280 : (2 : ℝ) ^ 80 = (den : ℝ) * (s : ℝ) := by exact_mod_cast hds.symm
              rw [h280, mul_div_mul_right _ _ (by positivity : (s : ℝ) ≠ 0)]
            dsimp only at hlo hhi; rw [hqEq lo] at hlo; rw [hqEq hi] at hhi
            have hzEq : (1 / 2 : ℂ) + Complex.I * (z.im : ℂ) = z := by apply Complex.ext <;> simp [hre]
            exact ⟨z.im, ⟨hlo, hhi⟩, by rwa [hzEq]⟩

end Buthe.Opt.MidRange1e8.DirectEMFallback
