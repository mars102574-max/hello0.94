import Opt.FewBlockBuilder

namespace Buthe.StageTwo.Opt.FewBand1150

open Buthe.StageTwo Buthe.StageTwo.Opt Buthe.StageTwo.DirichletInterpolation Enclosure
open Lean Meta Elab Term

set_option exponentiation.threshold 2048
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Band center `c = 1150.5 = 2301 / 2`, covering `[1145.5, 1155.5]` (`maxDelta = 5`). -/
def cn : Nat := 2301 * 2 ^ 79
def maxDeltaQ80 : Nat := 5 * 2 ^ 80
def cF : F128 := F128.ofQ80 cn

private def f128ToExpr (v : F128) : Expr :=
  mkApp2 (mkConst ``F128.mk) (toExpr v.c) (mkNatLit v.r)

private def packedVecToExpr (v : PackedVec128) : Expr :=
  mkApp4 (mkConst ``PackedVec128.mk) (mkNatLit v.shifted) (mkNatLit v.absolute) (mkNatLit v.radius) (toExpr v.sum)

private def midBlockToExpr (b : MidBlock) : Expr :=
  mkAppN (mkConst ``MidBlock.mk)
    #[mkNatLit b.first, mkNatLit b.stop, mkNatLit b.deg,
      f128ToExpr b.mu, mkNatLit b.truncRad,
      packedVecToExpr b.re, packedVecToExpr b.im]

/-- Build the sieve ONCE and produce all 4 packed `MidBlock`s + `(log 467, 1/√467)`! -/
def buildAll4 : Option (List MidBlock × F128 × F128) := do
  let t ← buildSieve cF 9 468
  let e467 ← t.get 9 467
  let b0 ← buildMidBlock t 9 1 2 48 F128.zero 1
  let b1 ← buildMidBlock t 9 2 13 48 (F128.ofRat false 1627 1024) 12800000000
  let b2 ← buildMidBlock t 9 13 80 48 (F128.ofRat false 3550 1024) 77800000000
  let b3 ← buildMidBlock t 9 80 467 48 (F128.ofRat false 5389 1024) 450000000000
  return ([b0, b1, b2, b3], e467.lg, e467.invSq)

elab "fewband_1150_blocks%" : term => do
  let some (bs, _, _) := buildAll4 | throwError "buildAll4 failed"
  let mut acc := mkApp (mkConst ``List.nil [levelZero]) (mkConst ``MidBlock)
  for b in bs.reverse do
    acc := mkApp3 (mkConst ``List.cons [levelZero]) (mkConst ``MidBlock) (midBlockToExpr b) acc
  return acc

elab "fewband_1150_log467%" : term => do
  let some (_, lg, _) := buildAll4 | throwError "buildAll4 failed"
  return f128ToExpr lg

elab "fewband_1150_invsq467%" : term => do
  let some (_, _, invSq) := buildAll4 | throwError "buildAll4 failed"
  return f128ToExpr invSq

def blocks : List MidBlock := fewband_1150_blocks%
def log467F : F128 := fewband_1150_log467%
def invSqrt467F : F128 := fewband_1150_invsq467%

/-- Helper: certify `|Real.log n - mu| ≤ hs` for all `n ∈ [first, stop)` directly from `FreqTree`! -/
private theorem spread_from_tree {cR muR hs : ℝ} {d first stop : Nat} {t : FreqTree}
    (ht : t.Valid cR d) (hpos : 0 < first) (hle : first < stop) (hlim : stop ≤ 2 ^ d)
    {eLo eHi : FreqEntry} (hLo : t.get d first = some eLo) (hHi : t.get d (stop - 1) = some eHi)
    (hBoundLo : muR - hs ≤ ((eLo.lg.c - (eLo.lg.r : Int) : Int) : ℝ) / (Q : Nat))
    (hBoundHi : ((eHi.lg.c + (eHi.lg.r : Int) : Int) : ℝ) / (Q : Nat) ≤ muR + hs) :
    ∀ n ∈ Finset.Ico first stop, |Real.log n - muR| ≤ hs := by
  have hvLo := ht.2 first (by omega) eLo hLo
  have hvHi := ht.2 (stop - 1) (by omega) eHi hHi
  have h1 := (abs_le.mp hvLo.2.1).1
  have h2 := (abs_le.mp hvHi.2.1).2
  apply log_spread_of_endpoints hpos
  · have : ((eLo.lg.c - (eLo.lg.r : Int) : Int) : ℝ) / (Q : Nat) =
        (eLo.lg.c : ℝ) / (Q : Nat) - (eLo.lg.r : ℝ) / (Q : Nat) := by push_cast; ring
    linarith
  · have : ((eHi.lg.c + (eHi.lg.r : Int) : Int) : ℝ) / (Q : Nat) =
        (eHi.lg.c : ℝ) / (Q : Nat) + (eHi.lg.r : ℝ) / (Q : Nat) := by push_cast; ring
    rw [Nat.cast_sub (by omega : 1 ≤ stop), Nat.cast_one] at h2
    linarith

/-- Check endpoint log spread purely in `F128` (`decide` / `rfl`)! -/
def checkSpreadTree (t : FreqTree) (d first stop : Nat) (mu hs : F128) : Bool :=
  match t.get d first, t.get d (stop - 1) with
  | some eLo, some eHi =>
    let loLim := mu.c + (mu.r : Int) - hs.c + (hs.r : Int)
    let hiLim := mu.c - (mu.r : Int) + hs.c - (hs.r : Int)
    decide (loLim ≤ eLo.lg.c - (eLo.lg.r : Int) && eHi.lg.c + (eHi.lg.r : Int) ≤ hiLim)
  | _, _ => false

theorem checkSpreadTree_sound {cR muR hsR : ℝ} {d first stop : Nat} {t : FreqTree} {mu hs : F128}
    (ht : t.Valid cR d) (hpos : 0 < first) (hle : first < stop) (hlim : stop ≤ 2 ^ d)
    (hmu : mu.Encloses muR) (hhs : hs.Encloses hsR)
    (hok : checkSpreadTree t d first stop mu hs = true) :
    ∀ n ∈ Finset.Ico first stop, |Real.log n - muR| ≤ hsR := by
  unfold checkSpreadTree at hok
  cases hLo : t.get d first with
  | none => simp [hLo] at hok
  | some eLo =>
    cases hHi : t.get d (stop - 1) with
    | none => simp [hLo, hHi] at hok
    | some eHi =>
      simp only [hLo, hHi, decide_eq_true_eq, Bool.and_eq_true] at hok
      have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
      have hmuLo := (abs_le.mp hmu).1
      have hmuHi := (abs_le.mp hmu).2
      have hhsLo := (abs_le.mp hhs).1
      have hhsHi := (abs_le.mp hhs).2
      apply spread_from_tree ht hpos hle hlim hLo hHi
      · have hI : mu.c + (mu.r : Int) - hs.c + (hs.r : Int) ≤ eLo.lg.c - (eLo.lg.r : Int) := by
          simpa using hok.1
        have hR : ((mu.c + (mu.r : Int) - hs.c + (hs.r : Int) : Int) : ℝ) / (Q : Nat) ≤
            ((eLo.lg.c - (eLo.lg.r : Int) : Int) : ℝ) / (Q : Nat) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hI) hQR.le
        have hsplit : ((mu.c + (mu.r : Int) - hs.c + (hs.r : Int) : Int) : ℝ) / (Q : Nat) =
            ((mu.c : ℝ) / (Q : Nat) + (mu.r : ℝ) / (Q : Nat)) -
            ((hs.c : ℝ) / (Q : Nat) - (hs.r : ℝ) / (Q : Nat)) := by push_cast; ring
        linarith
      · have hI : eHi.lg.c + (eHi.lg.r : Int) ≤ mu.c - (mu.r : Int) + hs.c - (hs.r : Int) := by
          simpa using hok.2
        have hR : ((eHi.lg.c + (eHi.lg.r : Int) : Int) : ℝ) / (Q : Nat) ≤
            ((mu.c - (mu.r : Int) + hs.c - (hs.r : Int) : Int) : ℝ) / (Q : Nat) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hI) hQR.le
        have hsplit : ((mu.c - (mu.r : Int) + hs.c - (hs.r : Int) : Int) : ℝ) / (Q : Nat) =
            ((mu.c : ℝ) / (Q : Nat) - (mu.r : ℝ) / (Q : Nat)) +
            ((hs.c : ℝ) / (Q : Nat) - (hs.r : ℝ) / (Q : Nat)) := by push_cast; ring
        linarith

private def beqPackedVec (a b : PackedVec128) : Bool :=
  a.shifted == b.shifted && a.absolute == b.absolute && a.radius == b.radius && a.sum == b.sum

private theorem beqPackedVec_eq {a b : PackedVec128} (h : beqPackedVec a b = true) : a = b := by
  cases a; cases b
  simp only [beqPackedVec, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl

private def beqMidBlock (a b : MidBlock) : Bool :=
  a.first == b.first && a.stop == b.stop && a.deg == b.deg && a.mu == b.mu &&
  a.truncRad == b.truncRad && beqPackedVec a.re b.re && beqPackedVec a.im b.im

private theorem beqMidBlock_eq {a b : MidBlock} (h : beqMidBlock a b = true) : a = b := by
  cases a; cases b
  simp only [beqMidBlock, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hre⟩, him⟩
  rw [beqPackedVec_eq hre, beqPackedVec_eq him]

private def beqMidBlocks : List MidBlock → List MidBlock → Bool
  | [], [] => true
  | x :: xs, y :: ys => beqMidBlock x y && beqMidBlocks xs ys
  | _, _ => false

private theorem beqMidBlocks_eq : ∀ {xs ys : List MidBlock}, beqMidBlocks xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [beqMidBlocks] at h
  | [], _ :: _, h => by simp [beqMidBlocks] at h
  | x :: xs, y :: ys, h => by
    simp only [beqMidBlocks, Bool.and_eq_true] at h
    rw [beqMidBlock_eq h.1, beqMidBlocks_eq h.2]

/-- One combined check: builds sieve + 4 blocks + verifies all 3 non-trivial spreads in ONE `rfl`! -/
def verifyBuildAll4 : Bool :=
  match buildSieve cF 9 468 with
  | none => false
  | some t =>
    match t.get 9 467 with
    | none => false
    | some e467 =>
      match buildMidBlock t 9 1 2 48 F128.zero 1 with
      | none => false
      | some b0 =>
        match buildMidBlock t 9 2 13 48 (F128.ofRat false 1627 1024) 12800000000 with
        | none => false
        | some b1 =>
          match buildMidBlock t 9 13 80 48 (F128.ofRat false 3550 1024) 77800000000 with
          | none => false
          | some b2 =>
            match buildMidBlock t 9 80 467 48 (F128.ofRat false 5389 1024) 450000000000 with
            | none => false
            | some b3 =>
              let hs := F128.ofRat false 91 100
              checkSpreadTree t 9 2 13 (F128.ofRat false 1627 1024) hs &&
              checkSpreadTree t 9 13 80 (F128.ofRat false 3550 1024) hs &&
              checkSpreadTree t 9 80 467 (F128.ofRat false 5389 1024) hs &&
              (e467.lg == log467F) && (e467.invSq == invSqrt467F) &&
              beqMidBlocks blocks [b0, b1, b2, b3]

private theorem rad_bound_b1 : (11 : Nat) * DirichletInterpolation.radius (91 / 20 : ℝ) 48 ≤
    (12800000000 : Nat) / (Q : Nat) := by
  have hfac : (48 : Nat).factorial = 12413915592536072670862289047373375038521486354677760000000000 := by decide
  simp only [DirichletInterpolation.radius, hfac, Q, BITS]
  norm_num

private theorem rad_bound_b2 : (67 : Nat) * DirichletInterpolation.radius (91 / 20 : ℝ) 48 ≤
    (77800000000 : Nat) / (Q : Nat) := by
  have hfac : (48 : Nat).factorial = 12413915592536072670862289047373375038521486354677760000000000 := by decide
  simp only [DirichletInterpolation.radius, hfac, Q, BITS]
  norm_num

private theorem rad_bound_b3 : (387 : Nat) * DirichletInterpolation.radius (91 / 20 : ℝ) 48 ≤
    (450000000000 : Nat) / (Q : Nat) := by
  have hfac : (48 : Nat).factorial = 12413915592536072670862289047373375038521486354677760000000000 := by decide
  simp only [DirichletInterpolation.radius, hfac, Q, BITS]
  norm_num

-- Smooth anchor `u0 = 331776 = 2^12 * 3^4`
def logU0F : F128 := (log2F.smul 12).add (log3F.smul 4)

theorem logU0F_encloses : logU0F.Encloses (Real.log (331776 : ℝ)) := by
  have h : (331776 : ℝ) = (2 : ℝ) ^ (12 : Nat) * (3 : ℝ) ^ (4 : Nat) := by norm_num
  rw [h, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  exact F128.add_encloses (by simpa using F128.smul_encloses 12 log2F_encloses)
    (by simpa using F128.smul_encloses 4 log3F_encloses)

def ctx : TailCtx where
  N := 467
  M := 44
  invN := F128.ofRat false 1 467
  logN := log467F
  invSqrtN := invSqrt467F
  u0 := F128.ofInt 331776
  invU0 := F128.ofRat false 1 331776
  logU0 := logU0F
  tMin := 1140
  tMax := 1160
  phaseCoeff := 2417693738288806979058934872
  emRem := 214990549

def band : FastBand where
  cn := cn
  maxDeltaQ80 := maxDeltaQ80
  deg := 48
  blocks := blocks
  ctx := ctx

private theorem verifyBuildAll4_ok : verifyBuildAll4 = true := by
  decide +kernel

theorem band_valid : band.Valid := by
  have hok := verifyBuildAll4_ok
  unfold verifyBuildAll4 at hok
  cases ht : buildSieve cF 9 468 with
  | none => simp [ht] at hok
  | some t =>
    simp only [ht] at hok
    cases he467 : t.get 9 467 with
    | none => simp [he467] at hok
    | some e467 =>
      simp only [he467] at hok
      cases hb0 : buildMidBlock t 9 1 2 48 F128.zero 1 with
      | none => simp [hb0] at hok
      | some b0 =>
        simp only [hb0] at hok
        cases hb1 : buildMidBlock t 9 2 13 48 (F128.ofRat false 1627 1024) 12800000000 with
        | none => simp [hb1] at hok
        | some b1 =>
          simp only [hb1] at hok
          cases hb2 : buildMidBlock t 9 13 80 48 (F128.ofRat false 3550 1024) 77800000000 with
          | none => simp [hb2] at hok
          | some b2 =>
            simp only [hb2] at hok
            cases hb3 : buildMidBlock t 9 80 467 48 (F128.ofRat false 5389 1024) 450000000000 with
            | none => simp [hb3] at hok
            | some b3 =>
              simp only [hb3, Bool.and_eq_true, beq_iff_eq] at hok
              obtain ⟨⟨⟨⟨⟨hsp1, hsp2⟩, hsp3⟩, hlgEq⟩, hinvEq⟩, hblksEq⟩ := hok
              have htV : t.Valid (sfrac false cn (2 ^ 80)) 9 :=
                buildSieve_valid (F128.ofQ80_encloses cn) ht
              have he467V := htV.2 467 (by decide) e467 he467
              have hctxV : ctx.Valid := {
                hN := by decide
                hM := by decide
                hMin := by decide
                hRange := by decide
                hInvN := by simpa [ctx, sfrac_false_div] using F128.ofRat_encloses (by decide : 0 < 467) false (a := 1)
                hLogN := by dsimp only [ctx]; rw [← hlgEq]; exact he467V.2.1
                hInvSqrtN := by dsimp only [ctx]; rw [← hinvEq]; exact he467V.2.2.1
                hAnchor := ⟨331776, by norm_num, by simpa [ctx] using F128.ofInt_encloses 331776,
                  by simpa [ctx, sfrac_false_div] using F128.ofRat_encloses (by decide : 0 < 331776) false (a := 1),
                  logU0F_encloses⟩
                hPhase := by simp only [ctx, Q, BITS]; norm_num
                hRem := by simp only [ctx, Q, BITS]; norm_num
              }
              have hmaxD : sfrac false maxDeltaQ80 (2 ^ 80) = (5 : ℝ) := by
                simp only [maxDeltaQ80, sfrac_false_div]; norm_num
              have hhsE : (F128.ofRat false 91 100).Encloses (91 / 100 : ℝ) := by
                simpa [sfrac_false_div] using F128.ofRat_encloses (by decide : 0 < 100) false (a := 91)
              have hmu1E : (F128.ofRat false 1627 1024).Encloses (1627 / 1024 : ℝ) := by
                simpa [sfrac_false_div] using F128.ofRat_encloses (by decide : 0 < 1024) false (a := 1627)
              have hmu2E : (F128.ofRat false 3550 1024).Encloses (3550 / 1024 : ℝ) := by
                simpa [sfrac_false_div] using F128.ofRat_encloses (by decide : 0 < 1024) false (a := 3550)
              have hmu3E : (F128.ofRat false 5389 1024).Encloses (5389 / 1024 : ℝ) := by
                simpa [sfrac_false_div] using F128.ofRat_encloses (by decide : 0 < 1024) false (a := 5389)
              have hsp1R := checkSpreadTree_sound htV (by decide) (by decide) (by decide) hmu1E hhsE hsp1
              have hsp2R := checkSpreadTree_sound htV (by decide) (by decide) (by decide) hmu2E hhsE hsp2
              have hsp3R := checkSpreadTree_sound htV (by decide) (by decide) (by decide) hmu3E hhsE hsp3
              have hradPos : 0 ≤ DirichletInterpolation.radius (91 / 20 : ℝ) 48 := by
                unfold DirichletInterpolation.radius; positivity
              have hb0V : b0.Valid (sfrac false cn (2 ^ 80)) (sfrac false maxDeltaQ80 (2 ^ 80)) :=
                buildMidBlock_valid htV F128.zero_encloses (by decide) (by decide) (by decide)
                  (by decide) (by decide) (u := 0) (by norm_num)
                  (fun n hn => by
                    have hn1 : n = 1 := by simp only [Finset.mem_Ico] at hn; omega
                    subst hn1; simp)
                  (by simp [DirichletInterpolation.radius]) hb0
              have hb1V : b1.Valid (sfrac false cn (2 ^ 80)) (sfrac false maxDeltaQ80 (2 ^ 80)) :=
                buildMidBlock_valid htV hmu1E (by decide) (by decide) (by decide)
                  (by decide) (by decide) (u := 91 / 20) (by norm_num)
                  (fun n hn => by rw [hmaxD]; linarith [hsp1R n hn])
                  rad_bound_b1 hb1
              have hb2V : b2.Valid (sfrac false cn (2 ^ 80)) (sfrac false maxDeltaQ80 (2 ^ 80)) :=
                buildMidBlock_valid htV hmu2E (by decide) (by decide) (by decide)
                  (by decide) (by decide) (u := 91 / 20) (by norm_num)
                  (fun n hn => by rw [hmaxD]; linarith [hsp2R n hn])
                  rad_bound_b2 hb2
              have hb3V : b3.Valid (sfrac false cn (2 ^ 80)) (sfrac false maxDeltaQ80 (2 ^ 80)) :=
                buildMidBlock_valid htV hmu3E (by decide) (by decide) (by decide)
                  (by decide) (by decide) (u := 91 / 20) (by norm_num)
                  (fun n hn => by rw [hmaxD]; linarith [hsp3R n hn])
                  rad_bound_b3 hb3
              have hfs0 : b0.first = 1 ∧ b0.stop = 2 ∧ b0.deg = 48 := by
                unfold buildMidBlock at hb0; simp only [bind, Option.bind_eq_some_iff] at hb0
                obtain ⟨_, _, h2⟩ := hb0
                split at h2
                · cases h2; exact ⟨rfl, rfl, rfl⟩
                · cases h2
              have hfs1 : b1.first = 2 ∧ b1.stop = 13 ∧ b1.deg = 48 := by
                unfold buildMidBlock at hb1; simp only [bind, Option.bind_eq_some_iff] at hb1
                obtain ⟨_, _, h2⟩ := hb1
                split at h2
                · cases h2; exact ⟨rfl, rfl, rfl⟩
                · cases h2
              have hfs2 : b2.first = 13 ∧ b2.stop = 80 ∧ b2.deg = 48 := by
                unfold buildMidBlock at hb2; simp only [bind, Option.bind_eq_some_iff] at hb2
                obtain ⟨_, _, h2⟩ := hb2
                split at h2
                · cases h2; exact ⟨rfl, rfl, rfl⟩
                · cases h2
              have hfs3 : b3.first = 80 ∧ b3.stop = 467 ∧ b3.deg = 48 := by
                unfold buildMidBlock at hb3; simp only [bind, Option.bind_eq_some_iff] at hb3
                obtain ⟨_, _, h2⟩ := hb3
                split at h2
                · cases h2; exact ⟨rfl, rfl, rfl⟩
                · cases h2
              refine ⟨hctxV, ?_⟩
              show MidBlocksGood _ _ 48 1 467 blocks
              rw [beqMidBlocks_eq hblksEq]
              exact ⟨hfs0.1, hfs0.2.2, hb0V,
                hfs0.2.1 ▸ hfs1.1, hfs1.2.2, hb1V,
                hfs1.2.1 ▸ hfs2.1, hfs2.2.2, hb2V,
                hfs2.2.1 ▸ hfs3.1, hfs3.2.2, hb3V,
                hfs3.2.1⟩

#print axioms band_valid

end Buthe.StageTwo.Opt.FewBand1150
