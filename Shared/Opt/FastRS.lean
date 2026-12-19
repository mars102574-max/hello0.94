import Opt.FewBlockBuilder
import Buthe.StageTwo.WindowTuring
import Zeta.RiemannSiegel.FirstOrder
import Zeta.Zeros.IntervalRS

namespace Buthe.StageTwo.Opt

open Complex Finset Native Enclosure Zeta.RiemannSiegel ZetaWindow WindowTuring

/-! # Route B: Reflected 128-bit Riemann–Siegel (`O(√T)`) + Single-`rfl` Turing Counter

1. Evaluates `Zeta.RiemannSiegel.mainSumOfPhase` in 128-bit fixed-point either:
   - directly from a `FreqTree` (tiny `ν`, e.g. `ν = 13` at `t ≈ 1185`), or
   - from `MidBlock`s (`O(1)` blocks for large `ν` up to `t = 3.061 × 10^10`!).
2. Evaluates the linear-free Riemann–Siegel correction `(-1)^ν T^{-1/4} Ψ(p)` and the exact
   unconditional error bound `hardyZErrorBoundRS₀ t` in `F128`, bridging to `abs_hardyZRemainderRS₀_le`.
3. Provides single-`rfl` reflected Turing upper/lower prefix counting (`checkTuringUpper` /
   `checkTuringLower`), replacing 900-line tactic scripts like `Prefix1184Count.lean` with a single
   `rfl` check that scales cleanly to `t ≤ 4 × 10^10`.
-/

/-! ### 1. Global π / 2π / 1/π / 1/(2π) 128-bit Constants -/

def piF : F128 := halfPiF.smul 2
def twoPiF : F128 := halfPiF.smul 4

theorem piF_encloses : piF.Encloses Real.pi := by
  unfold piF
  convert F128.smul_encloses 2 halfPiF_encloses using 1; norm_num; ring

theorem twoPiF_encloses : twoPiF.Encloses (2 * Real.pi) := by
  unfold twoPiF
  convert F128.smul_encloses 4 halfPiF_encloses using 1; norm_num; ring

private theorem int_shiftLeft_BITS (k : Int) : k <<< BITS = k * (Q : Nat) := by
  simp [Int.shiftLeft_eq, Q, BITS]

open Lean Meta Elab Term in
elab "inv_pi128%" : term => do
  let some v := piF.invPos | throwError "piF.invPos failed"
  return mkApp2 (mkConst ``F128.mk) (toExpr v.c) (mkNatLit v.r)

open Lean Meta Elab Term in
elab "inv_twopi128%" : term => do
  let some v := twoPiF.invPos | throwError "twoPiF.invPos failed"
  return mkApp2 (mkConst ``F128.mk) (toExpr v.c) (mkNatLit v.r)

def invPiF : F128 := inv_pi128%
def invTwoPiF : F128 := inv_twopi128%

theorem invPiF_encloses : invPiF.Encloses Real.pi⁻¹ :=
  F128.invPos_encloses piF_encloses (by with_unfolding_all rfl)

theorem invTwoPiF_encloses : invTwoPiF.Encloses (2 * Real.pi)⁻¹ :=
  F128.invPos_encloses twoPiF_encloses (by with_unfolding_all rfl)

/-! ### 2. Lightweight Band Anchor for Order-2 Stirling Phase `θ₂(t)` -/

structure ThetaAnchor where
  u0 : F128
  invU0 : F128
  logU0 : F128
  deriving Repr

structure ThetaAnchor.Valid (a : ThetaAnchor) : Prop where
  hAnchor : ∃ u0Val : ℝ, 0 < u0Val ∧ a.u0.Encloses u0Val ∧ a.invU0.Encloses u0Val⁻¹ ∧
    a.logU0.Encloses (Real.log u0Val)

def thetaApprox128 (a : ThetaAnchor) (t : F128) : Option F128 := do
  let t2 := t.divPow2 1
  let t4 := t.divPow2 2
  let u := (F128.ofRat false 1 16).add (t2.mul t2)
  let x := (u.sub a.u0).mul a.invU0
  let logRel ← log1pAdapt x
  let logU := a.logU0.add logRel
  let inv2t ← (t.smul 2).inv
  let atanY ← arctanAdapt inv2t
  let invU ← u.inv
  let invU3 := (invU.mul invU).mul invU
  let t2Cube := (t2.mul t2).mul t2
  let corr1 := (t2.mul invU).divNat 12
  let corr2 := ((((t2.smul 3).divPow2 4).sub t2Cube).mul invU3).divNat 360
  return ((((t4.mul logU).sub ((halfPiF.sub atanY).divPow2 2)).sub t2).sub (t2.mul logPiF)).sub corr1 |>.add corr2

theorem thetaApprox128_encloses {a : ThetaAnchor} (ha : a.Valid) {t : F128} {tR : ℝ}
    (htPos : 0 < tR) (ht : t.Encloses tR) {out : F128}
    (h : thetaApprox128 a t = some out) :
    out.Encloses (riemannSiegelThetaApproximant 2 0 tR) := by
  obtain ⟨u0Val, hu0Pos, hu0, hInvU0, hLogU0⟩ := ha.hAnchor
  simp only [thetaApprox128, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨logRel, hlogRel, inv2t, hinv2t, atanY, hatanY, invU, hinvU, rfl⟩ := h
  have ht2 : (t.divPow2 1).Encloses (tR / 2) := by
    simpa [pow_one] using F128.divPow2_encloses 1 ht
  have hu : ((F128.ofRat false 1 16).add ((t.divPow2 1).mul (t.divPow2 1))).Encloses
      (1 / 16 + tR ^ 2 / 4) := by
    have hq : sfrac false 1 16 = (1 / 16 : ℝ) := by norm_num [sfrac]
    have hsq : (tR / 2) * (tR / 2) = tR ^ 2 / 4 := by ring
    rw [← hq, ← hsq]
    exact F128.add_encloses (F128.ofRat_encloses (by decide) false) (F128.mul_encloses ht2 ht2)
  have hx : (((((F128.ofRat false 1 16).add ((t.divPow2 1).mul (t.divPow2 1))).sub a.u0).mul a.invU0)).Encloses
      ((1 / 16 + tR ^ 2 / 4 - u0Val) * u0Val⁻¹) :=
    F128.mul_encloses (F128.sub_encloses hu hu0) hInvU0
  have hlogRelE := log1pAdapt_encloses hx hlogRel
  have hlogU : (a.logU0.add logRel).Encloses (Real.log (1 / 16 + tR ^ 2 / 4)) := by
    have h1 : 1 + (1 / 16 + tR ^ 2 / 4 - u0Val) * u0Val⁻¹ = (1 / 16 + tR ^ 2 / 4) / u0Val := by
      field_simp [hu0Pos.ne']; ring
    have h2 : Real.log u0Val + Real.log ((1 / 16 + tR ^ 2 / 4) / u0Val) =
        Real.log (1 / 16 + tR ^ 2 / 4) := by
      rw [Real.log_div (by positivity) hu0Pos.ne']; ring
    rw [h1] at hlogRelE; rw [← h2]
    exact F128.add_encloses hLogU0 hlogRelE
  have h2t : (t.smul 2).Encloses (2 * tR) := by
    simpa using F128.smul_encloses 2 ht
  have hinv2tE : inv2t.Encloses (1 / (2 * tR)) := by
    simpa [one_div] using F128.inv_encloses h2t hinv2t
  have hatanE := arctanAdapt_encloses hinv2tE hatanY
  have hinvUE : invU.Encloses ((1 / 16 + tR ^ 2 / 4)⁻¹) := F128.inv_encloses hu hinvU
  exact theta_formula_encloses htPos ht hlogU hatanE hinvUE

/-- True `riemannSiegelTheta t` enclosed in `F128` via `|θ(t) - θ₂(t)| ≤ 12 / t^4`. -/
def thetaExact128 (a : ThetaAnchor) (t : F128) : Option F128 := do
  let θ ← thetaApprox128 a t
  let t2 := t.mul t
  let invT4 ← (t2.mul t2).invPos
  let err := (F128.ofInt 12).mul invT4
  return θ.addRad err.absBound

theorem thetaExact128_encloses {a : ThetaAnchor} (ha : a.Valid) {t : F128} {tR : ℝ}
    (htPos : 0 < tR) (ht : t.Encloses tR) {out : F128}
    (h : thetaExact128 a t = some out) :
    out.Encloses (riemannSiegelTheta tR) := by
  simp only [thetaExact128, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨θ, hθ, invT4, hinvT4, rfl⟩ := h
  have hθE := thetaApprox128_encloses ha htPos ht hθ
  have ht4 : ((t.mul t).mul (t.mul t)).Encloses (tR ^ 4) := by
    have h2 := F128.mul_encloses ht ht
    have h4 := F128.mul_encloses h2 h2
    convert h4 using 1; ring
  have hinvE : invT4.Encloses ((tR ^ 4)⁻¹) := F128.invPos_encloses ht4 hinvT4
  have herrE : ((F128.ofInt 12).mul invT4).Encloses (12 / tR ^ 4) := by
    have h1 := F128.mul_encloses (F128.ofInt_encloses 12) hinvE
    convert h1 using 1; push_cast; ring
  have herrLe : 12 / tR ^ 4 ≤ (((F128.ofInt 12).mul invT4).absBound : ℝ) / (Q : Nat) := by
    have hnn : (0 : ℝ) ≤ 12 / tR ^ 4 := by positivity
    simpa [abs_of_nonneg hnn] using F128.abs_le_absBound herrE
  exact F128.encloses_of_abs_le hθE (abs_riemannSiegelTheta_sub_approximant_two_le htPos) herrLe

/-! ### 3. Bridge between `mainSumOfPhase` and `BSN.headSumC` -/

theorem mainSumOfPhase_eq_two_re_headSumC (θ t : ℝ) (ν : Nat) :
    mainSumOfPhase θ t ν =
      2 * (Complex.exp (Complex.I * (θ : ℂ)) *
        BSN.headSumC (1 / 2 + Complex.I * (t : ℂ)) (ν + 1)).re := by
  have hIco : Finset.Ico 1 (ν + 1) = Finset.Icc 1 ν := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  unfold mainSumOfPhase BSN.headSumC
  rw [hIco]
  conv_rhs => rw [Finset.mul_sum, Complex.re_sum]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  rw [show (1 / 2 + Complex.I * (t : ℂ)) = 1 / 2 + (t : ℂ) * Complex.I by ring,
    ← Complex.ofReal_natCast n]
  congr 1
  exact (Complex.re_exp_mul_I_mul_cpow_neg hn0 t θ).symm

/-! ### 4. Direct `F128` Main-Sum Evaluator from a `FreqTree` (for Small `ν`) -/

def evalMainSumDirectAux (tree : FreqTree) (d : Nat) (θ t : F128) : Nat → F128 → Option F128
  | 0, acc => some acc
  | n + 1, acc => do
    let e ← tree.get d (n + 1)
    let cs ← cosSin128 (θ.sub (t.mul e.lg))
    evalMainSumDirectAux tree d θ t n (acc.add (cs.1.mul e.invSq))

theorem evalMainSumDirectAux_encloses {cR θR tR : ℝ} {d : Nat} {tree : FreqTree}
    (htree : tree.Valid cR d) {θ t : F128} (hθ : θ.Encloses θR) (ht : t.Encloses tR) :
    ∀ ν (acc out : F128) (base : ℝ),
      ν < 2 ^ d →
      acc.Encloses base →
      evalMainSumDirectAux tree d θ t ν acc = some out →
      out.Encloses (base + ∑ n ∈ Finset.Icc 1 ν, Real.cos (θR - tR * Real.log n) / Real.sqrt n)
  | 0, acc, out, base, _, hacc, h => by
    simp only [evalMainSumDirectAux, Option.some.injEq] at h
    subst out
    have hempty : Finset.Icc 1 0 = ∅ := by decide
    simpa [hempty] using hacc
  | n + 1, acc, out, base, hlim, hacc, h => by
    simp only [evalMainSumDirectAux, bind, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, cs, hcs, hrest⟩ := h
    have heV := htree.2 (n + 1) hlim e he
    have hcsE := cosSin128_encloses (F128.sub_encloses hθ (F128.mul_encloses ht heV.2.1)) hcs
    have hterm : (cs.1.mul e.invSq).Encloses
        (Real.cos (θR - tR * Real.log (n + 1 : Nat)) / Real.sqrt (n + 1 : Nat)) := by
      have h1 := F128.mul_encloses hcsE.1 heV.2.2.1
      simpa [div_eq_mul_inv] using h1
    have hacc' := F128.add_encloses hacc hterm
    have hih := evalMainSumDirectAux_encloses htree hθ ht n _ out _ (by omega) hacc' hrest
    convert hih using 1
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    ring

def evalMainSumDirect (tree : FreqTree) (d : Nat) (θ t : F128) (ν : Nat) : Option F128 := do
  let s ← evalMainSumDirectAux tree d θ t ν F128.zero
  return s.smul 2

theorem evalMainSumDirect_encloses {cR θR tR : ℝ} {d ν : Nat} {tree : FreqTree}
    (htree : tree.Valid cR d) (hlim : ν < 2 ^ d) {θ t out : F128}
    (hθ : θ.Encloses θR) (ht : t.Encloses tR)
    (h : evalMainSumDirect tree d θ t ν = some out) :
    out.Encloses (mainSumOfPhase θR tR ν) := by
  simp only [evalMainSumDirect, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨s, hs, rfl⟩ := h
  have h1 := evalMainSumDirectAux_encloses htree hθ ht ν F128.zero s 0 hlim F128.zero_encloses hs
  rw [zero_add] at h1
  have h2 := F128.smul_encloses 2 h1
  simpa [mainSumOfPhase] using h2

/-! ### 5. 128-bit Riemann–Siegel Correction `Ψ(p)` and Error Bound `hardyZErrorBoundRS₀` -/

def correction128 (p : F128) : Option F128 := do
  let twoPiP := twoPiF.mul p
  let csDen ← cosSin128 twoPiP
  let q := ((p.mul p).sub p).sub (F128.ofRat false 1 16)
  let csNum ← cosSin128 (twoPiF.mul q)
  match csDen.1.inv with
  | some invDen => some (csNum.1.mul invDen)
  | none => some ⟨0, 3 * Q⟩

theorem correction128_encloses {p : F128} {pR : ℝ} (hp0 : 0 ≤ pR) (hp1 : pR ≤ 1)
    (hp : p.Encloses pR) {out : F128} (h : correction128 p = some out) :
    out.Encloses (correction pR) := by
  simp only [correction128, bind, Option.bind_eq_some_iff] at h
  obtain ⟨csDen, hDen, csNum, hNum, hfin⟩ := h
  have hDenE := cosSin128_encloses (F128.mul_encloses twoPiF_encloses hp) hDen
  have hq : (((p.mul p).sub p).sub (F128.ofRat false 1 16)).Encloses (pR ^ 2 - pR - 1 / 16) := by
    have h16 : sfrac false 1 16 = (1 / 16 : ℝ) := by norm_num [sfrac]
    rw [sq, ← h16]
    exact F128.sub_encloses (F128.sub_encloses (F128.mul_encloses hp hp) hp)
      (F128.ofRat_encloses (by decide) false)
  have hNumE := cosSin128_encloses (F128.mul_encloses twoPiF_encloses hq) hNum
  cases hinv : csDen.1.inv with
  | some invDen =>
    rw [hinv, Option.some.injEq] at hfin
    subst out
    have hinvE := F128.inv_encloses hDenE.1 hinv
    have hcosNe : Real.cos (2 * Real.pi * pR) ≠ 0 := by
      have hpos := F128.inv_ne_zero hDenE.1 hinv
      exact hpos
    have hcorr : correction pR = Real.cos (2 * Real.pi * (pR ^ 2 - pR - 1 / 16)) *
        (Real.cos (2 * Real.pi * pR))⁻¹ := by
      have hc := cos_mul_correction pR
      rw [← hc]
      field_simp [hcosNe]
    rw [hcorr]
    exact F128.mul_encloses hNumE.1 hinvE
  | none =>
    rw [hinv, Option.some.injEq] at hfin
    subst out
    have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
    unfold F128.Encloses; simp only [Int.cast_zero]
    rw [zero_div, sub_zero, Nat.cast_mul, mul_div_cancel_right₀ _ hQR.ne']
    have hle := abs_correction_le hp0 hp1
    have hpi4 : Real.pi / 4 ≤ 1 := by linarith [Real.pi_lt_four]
    have hexp : Real.exp (Real.pi / 4) ≤ Real.exp 1 := Real.exp_le_exp.mpr hpi4
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    norm_num at he3 ⊢
    linarith

/-- Compute `ν = ⌊√(t / 2π)⌋`, `p = √(t / 2π) - ν`, `T^{-1/4}`, and `hardyZErrorBoundRS₀ t` in `F128`. -/
structure RSGeom where
  ν : Nat
  p : F128
  tNegQuarter : F128
  errBound : Nat
  deriving Repr

def computeRSGeom (t : F128) : Option RSGeom := do
  let T := t.mul invTwoPiF
  -- Require `16 ≤ T` strictly via `16 * Q ≤ T.c - T.r`
  if !(decide (((16 : Int) <<< BITS) ≤ T.c - (T.r : Int))) then none
  else do
    let s := F128.sqrt T
    if s.c < (s.r : Int) then none
    else
      let loS := (s.c - (s.r : Int)).toNat
      let hiS := (s.c + (s.r : Int)).toNat
      let ν := loS >>> BITS
      if hiS >>> BITS != ν then none
      else do
        let p := s.sub (F128.ofInt ν)
        let invT ← T.invPos
        let invS ← s.invPos
        let q := F128.sqrt s
        let invQ ← q.invPos
        let t34 := invQ.mul invS
        let t54 := invQ.mul invT
        let t154 := t34.mul ((invT.mul invT).mul invT)
        let errF := ((F128.ofRat false 25 4).mul t54).add
          (((F128.ofRat false 1 32).mul t154).add ((F128.ofRat false 13 10).mul t34))
        return ⟨ν, p, invQ, errF.absBound⟩

theorem computeRSGeom_spec {t : F128} {tR : ℝ} (ht : t.Encloses tR) {g : RSGeom}
    (h : computeRSGeom t = some g) :
    16 ≤ tR / (2 * Real.pi) ∧
    ⌊Real.sqrt (tR / (2 * Real.pi))⌋₊ = g.ν ∧
    g.p.Encloses (Real.sqrt (tR / (2 * Real.pi)) - g.ν) ∧
    g.tNegQuarter.Encloses ((tR / (2 * Real.pi)) ^ (-(1 / 4) : ℝ)) ∧
    hardyZErrorBoundRS₀ tR ≤ (g.errBound : ℝ) / (Q : Nat) := by
  unfold computeRSGeom at h
  dsimp only at h
  set T := t.mul invTwoPiF
  have hTE : T.Encloses (tR / (2 * Real.pi)) := by
    simpa [div_eq_mul_inv] using F128.mul_encloses ht invTwoPiF_encloses
  split at h
  · cases h
  · rename_i h16b
    have h16I : ((16 : Int) <<< BITS) ≤ T.c - (T.r : Int) := by
      simpa using h16b
    have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
    have hT16 : 16 ≤ tR / (2 * Real.pi) := by
      have hlo := (abs_le.mp hTE).1
      have h16R : (16 : ℝ) ≤ ((T.c - (T.r : Int) : Int) : ℝ) / (Q : Nat) := by
        rw [le_div_iff₀ hQR]
        have hI : (16 : Int) * (Q : Nat) ≤ T.c - (T.r : Int) := by
          rwa [← int_shiftLeft_BITS 16]
        have hR : (((16 : Int) * (Q : Nat) : Int) : ℝ) ≤ ((T.c - (T.r : Int) : Int) : ℝ) := by exact_mod_cast hI
        simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hR
      rw [Int.cast_sub, Int.cast_natCast, sub_div] at h16R
      linarith
    have hTpos : 0 < tR / (2 * Real.pi) := lt_of_lt_of_le (by norm_num) hT16
    set s := F128.sqrt T
    have hsE : s.Encloses (Real.sqrt (tR / (2 * Real.pi))) := F128.sqrt_encloses hTE
    split at h
    · cases h
    · rename_i hsNonneg
      have hsGe : (s.r : Int) ≤ s.c := by omega
      set loS := (s.c - (s.r : Int)).toNat
      set hiS := (s.c + (s.r : Int)).toNat
      set ν := loS >>> BITS
      split at h
      · cases h
      · rename_i hsame
        have hhiEq : hiS >>> BITS = ν := by
          simpa using hsame
        simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        obtain ⟨invT, hinvT, invS, hinvS, invQ, hinvQ, rfl⟩ := h
        have hloCast : (loS : ℝ) = (s.c : ℝ) - (s.r : ℝ) := by
          have : (loS : Int) = s.c - (s.r : Int) := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        have hhiCast : (hiS : ℝ) = (s.c : ℝ) + (s.r : ℝ) := by
          have : (hiS : Int) = s.c + (s.r : Int) := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        have hνLe : (ν : ℝ) ≤ Real.sqrt (tR / (2 * Real.pi)) := by
          have h1 : ν * Q ≤ loS := by
            rw [show ν = loS / Q by simp [ν, Nat.shiftRight_eq_div_pow, Q, BITS]]
            exact Nat.div_mul_le_self loS Q
          have h1R : (ν : ℝ) * (Q : Nat) ≤ (loS : ℝ) := by exact_mod_cast h1
          have h2 : (ν : ℝ) ≤ ((s.c : ℝ) - (s.r : ℝ)) / (Q : Nat) := by
            rw [le_div_iff₀ hQR, ← hloCast]; exact h1R
          have hlo := (abs_le.mp hsE).1
          linarith [show ((s.c : ℝ) - (s.r : ℝ)) / (Q : Nat) = (s.c : ℝ) / (Q : Nat) - (s.r : ℝ) / (Q : Nat) by ring]
        have hνLt : Real.sqrt (tR / (2 * Real.pi)) < (ν : ℝ) + 1 := by
          have h1 : hiS < (ν + 1) * Q := by
            have hdiv : hiS / Q = ν := by simpa [Nat.shiftRight_eq_div_pow, Q, BITS] using hhiEq
            have := Nat.lt_mul_div_succ hiS q_pos
            rw [hdiv, mul_comm] at this; exact this
          have h1R : (hiS : ℝ) < ((ν : ℝ) + 1) * (Q : Nat) := by exact_mod_cast h1
          have h2 : ((s.c : ℝ) + (s.r : ℝ)) / (Q : Nat) < (ν : ℝ) + 1 := by
            rw [div_lt_iff₀ hQR, ← hhiCast]; exact h1R
          have hhi := (abs_le.mp hsE).2
          linarith [show ((s.c : ℝ) + (s.r : ℝ)) / (Q : Nat) = (s.c : ℝ) / (Q : Nat) + (s.r : ℝ) / (Q : Nat) by ring]
        have hfloor : ⌊Real.sqrt (tR / (2 * Real.pi))⌋₊ = ν :=
          (Nat.floor_eq_iff (Real.sqrt_nonneg _)).mpr ⟨hνLe, hνLt⟩
        have hpE : (s.sub (F128.ofInt ν)).Encloses (Real.sqrt (tR / (2 * Real.pi)) - ν) := by
          simpa using F128.sub_encloses hsE (F128.ofInt_encloses ν)
        have hinvTE : invT.Encloses ((tR / (2 * Real.pi))⁻¹) := F128.invPos_encloses hTE hinvT
        have hinvSE : invS.Encloses ((Real.sqrt (tR / (2 * Real.pi)))⁻¹) :=
          F128.invPos_encloses hsE hinvS
        have hqE : (F128.sqrt s).Encloses (Real.sqrt (Real.sqrt (tR / (2 * Real.pi)))) :=
          F128.sqrt_encloses hsE
        have hinvQE_raw : invQ.Encloses ((Real.sqrt (Real.sqrt (tR / (2 * Real.pi))))⁻¹) :=
          F128.invPos_encloses hqE hinvQ
        have hneg14 : (Real.sqrt (Real.sqrt (tR / (2 * Real.pi))))⁻¹ =
            (tR / (2 * Real.pi)) ^ (-(1 / 4) : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hTpos.le,
            ← Real.rpow_neg hTpos.le]
          congr 1; norm_num
        have hinvQE : invQ.Encloses ((tR / (2 * Real.pi)) ^ (-(1 / 4) : ℝ)) :=
          hneg14 ▸ hinvQE_raw
        have hneg12 : (Real.sqrt (tR / (2 * Real.pi)))⁻¹ = (tR / (2 * Real.pi)) ^ (-(1 / 2) : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hTpos.le]
        have hneg1 : (tR / (2 * Real.pi))⁻¹ = (tR / (2 * Real.pi)) ^ (-(1 : ℝ)) := by
          rw [Real.rpow_neg_one]
        have ht34 : (invQ.mul invS).Encloses ((tR / (2 * Real.pi)) ^ (-(3 / 4) : ℝ)) := by
          have h1 := F128.mul_encloses hinvQE (hneg12 ▸ hinvSE)
          convert h1 using 1
          rw [← Real.rpow_add hTpos]; congr 1; norm_num
        have ht54 : (invQ.mul invT).Encloses ((tR / (2 * Real.pi)) ^ (-(5 / 4) : ℝ)) := by
          have h1 := F128.mul_encloses hinvQE (hneg1 ▸ hinvTE)
          convert h1 using 1
          rw [← Real.rpow_add hTpos]; congr 1; norm_num
        have ht154 : ((invQ.mul invS).mul ((invT.mul invT).mul invT)).Encloses
            ((tR / (2 * Real.pi)) ^ (-(15 / 4) : ℝ)) := by
          have hinvT3 : ((invT.mul invT).mul invT).Encloses ((tR / (2 * Real.pi)) ^ (-(3 : ℝ))) := by
            have h1 := F128.mul_encloses (F128.mul_encloses (hneg1 ▸ hinvTE) (hneg1 ▸ hinvTE)) (hneg1 ▸ hinvTE)
            convert h1 using 1
            rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos]; congr 1; norm_num
          have h2 := F128.mul_encloses ht34 hinvT3
          convert h2 using 1
          rw [← Real.rpow_add hTpos]; congr 1; norm_num
        have herrE : (((F128.ofRat false 25 4).mul (invQ.mul invT)).add
            (((F128.ofRat false 1 32).mul ((invQ.mul invS).mul ((invT.mul invT).mul invT))).add
             ((F128.ofRat false 13 10).mul (invQ.mul invS)))).Encloses
            (hardyZErrorBoundRS₀ tR) := by
          have h254 : sfrac false 25 4 = (25 / 4 : ℝ) := by norm_num [sfrac]
          have h132 : sfrac false 1 32 = (1 / 32 : ℝ) := by norm_num [sfrac]
          have h1310 : sfrac false 13 10 = (13 / 10 : ℝ) := by norm_num [sfrac]
          have hsum := F128.add_encloses
            (F128.mul_encloses (h254 ▸ F128.ofRat_encloses (by decide) false) ht54)
            (F128.add_encloses
              (F128.mul_encloses (h132 ▸ F128.ofRat_encloses (by decide) false) ht154)
              (F128.mul_encloses (h1310 ▸ F128.ofRat_encloses (by decide) false) ht34))
          convert hsum using 1
          unfold hardyZErrorBoundRS₀ hardyZErrorBoundRS; ring
        have herrPos : 0 ≤ hardyZErrorBoundRS₀ tR := by
          unfold hardyZErrorBoundRS₀ hardyZErrorBoundRS
          positivity
        have herrLe := F128.abs_le_absBound herrE
        rw [abs_of_nonneg herrPos] at herrLe
        exact ⟨hT16, hfloor, hpE, hinvQE, herrLe⟩

/-- Certify the strict sign of `Zeta.hardyZ t` given an `F128` enclosure of `mainSumOfPhase θ₂ t ν`!
    Works with BOTH direct `FreqTree` evaluation (small `ν`) AND `MidBlock` evaluation (large `ν`)! -/
def rsSignFromMain (g : RSGeom) (mainSumF : F128) : Option Bool := do
  let corr ← correction128 g.p
  let term := g.tNegQuarter.mul corr
  let zApprox := if g.ν % 2 == 0 then mainSumF.sub term else mainSumF.add term
  if Nat.blt (zApprox.r + g.errBound) zApprox.c.natAbs then
    some (zApprox.c < 0)
  else none

theorem rsSignFromMain_sound {tR : ℝ} {g : RSGeom} {mainSumF : F128} {neg : Bool}
    (h16 : 16 ≤ tR / (2 * Real.pi))
    (hfloor : ⌊Real.sqrt (tR / (2 * Real.pi))⌋₊ = g.ν)
    (hpE : g.p.Encloses (Real.sqrt (tR / (2 * Real.pi)) - g.ν))
    (hT14 : g.tNegQuarter.Encloses ((tR / (2 * Real.pi)) ^ (-(1 / 4) : ℝ)))
    (hErr : hardyZErrorBoundRS₀ tR ≤ (g.errBound : ℝ) / (Q : Nat))
    (hMain : mainSumF.Encloses (mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR g.ν))
    (h : rsSignFromMain g mainSumF = some neg) :
    if neg then Zeta.hardyZ tR < 0 else 0 < Zeta.hardyZ tR := by
  simp only [rsSignFromMain, bind, Option.bind_eq_some_iff] at h
  obtain ⟨corr, hcorr, hfin⟩ := h
  have hp0 : 0 ≤ Real.sqrt (tR / (2 * Real.pi)) - g.ν := by
    rw [← hfloor]; exact sub_nonneg.mpr (Nat.floor_le (Real.sqrt_nonneg _))
  have hp1 : Real.sqrt (tR / (2 * Real.pi)) - g.ν ≤ 1 := by
    rw [← hfloor]; linarith [Nat.lt_floor_add_one (Real.sqrt (tR / (2 * Real.pi)))]
  have hcorrE := correction128_encloses hp0 hp1 hpE hcorr
  have htermE := F128.mul_encloses hT14 hcorrE
  set zApprox := if g.ν % 2 == 0 then mainSumF.sub (g.tNegQuarter.mul corr)
                 else mainSumF.add (g.tNegQuarter.mul corr)
  have hzE : zApprox.Encloses (hardyZApproximantRS₀ tR) := by
    unfold hardyZApproximantRS₀
    rw [hfloor]
    by_cases hev : g.ν % 2 = 0
    · have hbe : (g.ν % 2 == 0) = true := beq_iff_eq.mpr hev
      have hpow : (-1 : ℝ) ^ g.ν = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
      rw [hpow, one_mul]
      simpa [zApprox, hbe] using F128.sub_encloses hMain htermE
    · have hbe : (g.ν % 2 == 0) = false := Bool.eq_false_iff.mpr (fun hb => hev (eq_of_beq hb))
      have hpow : (-1 : ℝ) ^ g.ν = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
      rw [hpow]
      have hsub : mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR g.ν -
          -1 * (tR / (2 * Real.pi)) ^ (-(1 / 4) : ℝ) *
            correction (Real.sqrt (tR / (2 * Real.pi)) - g.ν) =
          mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR g.ν +
            (tR / (2 * Real.pi)) ^ (-(1 / 4) : ℝ) *
              correction (Real.sqrt (tR / (2 * Real.pi)) - g.ν) := by ring
      rw [hsub]
      simpa [zApprox, hbe] using F128.add_encloses hMain htermE
  split at hfin
  · rename_i hstrict
    simp only [Option.some.injEq] at hfin
    subst neg
    have hltNat : zApprox.r + g.errBound < zApprox.c.natAbs := Nat.blt_eq.mp hstrict
    have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
    have hZdist : |Zeta.hardyZ tR - (zApprox.c : ℝ) / (Q : Nat)| ≤
        ((zApprox.r + g.errBound : Nat) : ℝ) / (Q : Nat) := by
      calc |Zeta.hardyZ tR - (zApprox.c : ℝ) / (Q : Nat)|
          ≤ |Zeta.hardyZ tR - hardyZApproximantRS₀ tR| +
            |hardyZApproximantRS₀ tR - (zApprox.c : ℝ) / (Q : Nat)| := abs_sub_le _ _ _
        _ ≤ hardyZErrorBoundRS₀ tR + (zApprox.r : ℝ) / (Q : Nat) :=
            add_le_add (abs_hardyZRemainderRS₀_le h16) hzE
        _ ≤ (g.errBound : ℝ) / (Q : Nat) + (zApprox.r : ℝ) / (Q : Nat) := add_le_add hErr le_rfl
        _ = ((zApprox.r + g.errBound : Nat) : ℝ) / (Q : Nat) := by push_cast; ring
    have hltR : ((zApprox.r + g.errBound : Nat) : ℝ) / (Q : Nat) < |(zApprox.c : ℝ) / (Q : Nat)| := by
      rw [abs_div, abs_of_pos hQR, div_lt_div_iff_of_pos_right hQR, ← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast hltNat
    have hdistLt : |Zeta.hardyZ tR - (zApprox.c : ℝ) / (Q : Nat)| < |(zApprox.c : ℝ) / (Q : Nat)| :=
      hZdist.trans_lt hltR
    by_cases hneg : zApprox.c < 0
    · simp only [decide_eq_true hneg, ite_true]
      have hcNeg : (zApprox.c : ℝ) / (Q : Nat) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hneg) hQR
      rw [abs_of_neg hcNeg] at hdistLt
      linarith [(abs_lt.mp hdistLt).2]
    · simp only [decide_eq_false hneg, Bool.false_eq_true, ite_false]
      have hcNe : zApprox.c ≠ 0 := by intro hc0; rw [hc0] at hltNat; simp at hltNat
      have hcPos : 0 < (zApprox.c : ℝ) / (Q : Nat) :=
        div_pos (by exact_mod_cast (show (0 : Int) < zApprox.c by omega)) hQR
      rw [abs_of_pos hcPos] at hdistLt
      linarith [(abs_lt.mp hdistLt).1]
  · cases hfin

/-- Complete direct-tree RS sign evaluator at `t = num / den`. -/
def rsSignDirect (a : ThetaAnchor) (tree : FreqTree) (d : Nat) (t : F128) : Option Bool := do
  let g ← computeRSGeom t
  let θ ← thetaApprox128 a t
  let mainSum ← evalMainSumDirect tree d θ t g.ν
  rsSignFromMain g mainSum

theorem rsSignDirect_sound {cR tR : ℝ} {a : ThetaAnchor} {tree : FreqTree} {d : Nat}
    (ha : a.Valid) (htree : tree.Valid cR d) {t : F128} (ht : t.Encloses tR)
    (hlim : ∀ g : RSGeom, computeRSGeom t = some g → g.ν < 2 ^ d)
    {neg : Bool} (h : rsSignDirect a tree d t = some neg) :
    if neg then Zeta.hardyZ tR < 0 else 0 < Zeta.hardyZ tR := by
  simp only [rsSignDirect, bind, Option.bind_eq_some_iff] at h
  obtain ⟨g, hg, θ, hθ, mainSum, hmain, hsign⟩ := h
  obtain ⟨h16, hfloor, hpE, hT14, hErr⟩ := computeRSGeom_spec ht hg
  have htPos : 0 < tR := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have := (le_div_iff₀ h2pi).mp h16
    linarith
  have hθE := thetaApprox128_encloses ha htPos ht hθ
  have hmainE := evalMainSumDirect_encloses htree (hlim g hg) hθE ht hmain
  exact rsSignFromMain_sound h16 hfloor hpE hT14 hErr hmainE hsign

/-- Check a sign change between rational points `lo / den` and `hi / den` using direct RS! -/
def checkRSSignChangeDirectOpt (a : ThetaAnchor) (tree : FreqTree) (d den lo hi : Nat) :
    Option Bool :=
  if Nat.ble 1 den && Nat.blt lo hi then do
    let tL := F128.ofRat false lo den
    let tR := F128.ofRat false hi den
    let gL ← computeRSGeom tL
    let gR ← computeRSGeom tR
    if Nat.blt gL.ν (2 ^ d) && Nat.blt gR.ν (2 ^ d) then do
      let θL ← thetaApprox128 a tL
      let θR ← thetaApprox128 a tR
      let mL ← evalMainSumDirect tree d θL tL gL.ν
      let mR ← evalMainSumDirect tree d θR tR gR.ν
      let sL ← rsSignFromMain gL mL
      let sR ← rsSignFromMain gR mR
      return (sL != sR)
    else none
  else none

def checkRSSignChangeDirect (a : ThetaAnchor) (tree : FreqTree) (d den lo hi : Nat) : Bool :=
  (checkRSSignChangeDirectOpt a tree d den lo hi).getD false

theorem checkRSSignChangeDirect_sound {cR : ℝ} {a : ThetaAnchor} {tree : FreqTree}
    {d den lo hi : Nat} (ha : a.Valid) (htree : tree.Valid cR d)
    (hok : checkRSSignChangeDirect a tree d den lo hi = true) :
    ∃ t ∈ Set.Ioo ((lo : ℝ) / den) ((hi : ℝ) / den),
      riemannZeta (1 / 2 + Complex.I * t) = 0 := by
  have hopt : checkRSSignChangeDirectOpt a tree d den lo hi = some true := by
    unfold checkRSSignChangeDirect at hok
    cases h : checkRSSignChangeDirectOpt a tree d den lo hi with
    | none => simp [h] at hok
    | some v => simp [h] at hok; subst v; rfl
  unfold checkRSSignChangeDirectOpt at hopt
  dsimp only at hopt
  split at hopt
  · rename_i hord
    simp only [Bool.and_eq_true] at hord
    have hdenPos : 0 < den := Nat.le_of_ble_eq_true hord.1
    have hlt : lo < hi := Nat.blt_eq.mp hord.2
    have hloE : (F128.ofRat false lo den).Encloses ((lo : ℝ) / den) := by
      simpa [sfrac_false_div] using F128.ofRat_encloses hdenPos false (a := lo)
    have hhiE : (F128.ofRat false hi den).Encloses ((hi : ℝ) / den) := by
      simpa [sfrac_false_div] using F128.ofRat_encloses hdenPos false (a := hi)
    simp only [bind, Option.bind_eq_some_iff] at hopt
    obtain ⟨gL, hgL, gR, hgR, hbranch⟩ := hopt
    split at hbranch
    · rename_i hlim
      simp only [Bool.and_eq_true] at hlim
      have hlimL : gL.ν < 2 ^ d := Nat.blt_eq.mp hlim.1
      have hlimR : gR.ν < 2 ^ d := Nat.blt_eq.mp hlim.2
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hbranch
      obtain ⟨θL, hθL, θR, hθR, mL, hmL, mR, hmR, sL, hsL, sR, hsR, hne⟩ := hbranch
      obtain ⟨h16L, hflL, hpL, h14L, herrL⟩ := computeRSGeom_spec hloE hgL
      obtain ⟨h16R, hflR, hpR, h14R, herrR⟩ := computeRSGeom_spec hhiE hgR
      have hloPos : 0 < (lo : ℝ) / den := by
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        linarith [(le_div_iff₀ h2pi).mp h16L]
      have hhiPos : 0 < (hi : ℝ) / den := by
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        linarith [(le_div_iff₀ h2pi).mp h16R]
      have hsignL := rsSignFromMain_sound h16L hflL hpL h14L herrL
        (evalMainSumDirect_encloses htree hlimL
          (thetaApprox128_encloses ha hloPos hloE hθL) hloE hmL) hsL
      have hsignR := rsSignFromMain_sound h16R hflR hpR h14R herrR
        (evalMainSumDirect_encloses htree hlimR
          (thetaApprox128_encloses ha hhiPos hhiE hθR) hhiE hmR) hsR
      have hle : (lo : ℝ) / den ≤ (hi : ℝ) / den := by
        have hdenR : (0 : ℝ) < den := by exact_mod_cast hdenPos
        exact div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) hdenR.le
      have hprod : Zeta.hardyZ ((lo : ℝ) / den) * Zeta.hardyZ ((hi : ℝ) / den) < 0 := by
        cases sL <;> cases sR <;> simp at hne hsignL hsignR
        · exact mul_neg_of_pos_of_neg hsignL hsignR
        · exact mul_neg_of_neg_of_pos hsignL hsignR
      have hcont : ContinuousOn Zeta.hardyZ (Set.Icc ((lo : ℝ) / den) ((hi : ℝ) / den)) :=
        continuousOn_hardyZ.mono fun x hx => hloPos.le.trans hx.1
      obtain ⟨t₀, ht₀mem, ht₀⟩ : ∃ t₀ ∈ Set.Icc ((lo : ℝ) / den) ((hi : ℝ) / den),
          Zeta.hardyZ t₀ = 0 := by
        rcases mul_neg_iff.mp hprod with ⟨hlp, hrn⟩ | ⟨hln, hrp⟩
        · exact intermediate_value_Icc' hle hcont ⟨hrn.le, hlp.le⟩
        · exact intermediate_value_Icc hle hcont ⟨hln.le, hrp.le⟩
      have hlne : Zeta.hardyZ ((lo : ℝ) / den) ≠ 0 := left_ne_zero_of_mul hprod.ne
      have hrne : Zeta.hardyZ ((hi : ℝ) / den) ≠ 0 := right_ne_zero_of_mul hprod.ne
      have ht₀Ioo : t₀ ∈ Set.Ioo ((lo : ℝ) / den) ((hi : ℝ) / den) :=
        ⟨lt_of_le_of_ne ht₀mem.1 fun heq => hlne (by rw [heq]; exact ht₀),
         lt_of_le_of_ne ht₀mem.2 fun heq => hrne (by rw [← heq]; exact ht₀)⟩
      exact ⟨t₀, ht₀Ioo, (hardyZ_eq_zero_iff_riemannZeta (hloPos.le.trans ht₀Ioo.1.le)).mp ht₀⟩
    · cases hbranch
  · cases hopt

/-! ### 6. MidBlock-Accelerated Riemann–Siegel Band Evaluator (Scales to `t = 3.061 × 10^10`!) -/

/-- A few-block RS band with fixed cutoff `ν`: covers an interval around `cn / 2^80` in `O(1)`
    `MidBlock`s (`O(√T)` build cost, `O(1)` per zero evaluation!). -/
structure RSBand where
  cn : Nat
  maxDeltaQ80 : Nat
  deg : Nat
  ν : Nat
  blocks : List MidBlock
  anchor : ThetaAnchor
  deriving Repr

structure RSBand.Valid (band : RSBand) : Prop where
  hAnchor : band.anchor.Valid
  hBlocks : MidBlocksGood (sfrac false band.cn (2 ^ 80))
    (sfrac false band.maxDeltaQ80 (2 ^ 80)) band.deg 1 (band.ν + 1) band.blocks

def checkBoxRSBandOpt (band : RSBand) (b : Bracket) : Option Bool :=
  if Nat.ble b.lo (band.cn + band.maxDeltaQ80) && Nat.ble band.cn (b.lo + band.maxDeltaQ80) &&
     Nat.ble b.hi (band.cn + band.maxDeltaQ80) && Nat.ble band.cn (b.hi + band.maxDeltaQ80) &&
     Nat.blt b.lo b.hi then do
    let tL := F128.ofQ80 b.lo
    let tR := F128.ofQ80 b.hi
    let offL := tL.sub (F128.ofQ80 band.cn)
    let offR := tR.sub (F128.ofQ80 band.cn)
    let deltaLR := tR.sub tL
    let gL ← computeRSGeom tL
    let gR ← computeRSGeom tR
    if gL.ν == band.ν && gR.ν == band.ν then do
      let wL ← weightVec128 band.deg offL
      let wR ← weightVec128 band.deg offR
      let (headL, headR) ← sumMidBlocksPair offL deltaLR wL wR (C128.zero, C128.zero) band.blocks
      let θL ← thetaApprox128 band.anchor tL
      let θR ← thetaApprox128 band.anchor tR
      let csL ← cosSin128 θL
      let csR ← cosSin128 θR
      let mL := ((csL.1.mul headL.1).sub (csL.2.mul headL.2)).smul 2
      let mR := ((csR.1.mul headR.1).sub (csR.2.mul headR.2)).smul 2
      let sL ← rsSignFromMain gL mL
      let sR ← rsSignFromMain gR mR
      return (sL != sR)
    else none
  else none

def checkBoxRSBand (band : RSBand) (b : Bracket) : Bool :=
  (checkBoxRSBandOpt band b).getD false

def checkPageRSBand (band : RSBand) (boxes : List Bracket) : Bool :=
  boxes.all (checkBoxRSBand band)

theorem checkBoxRSBand_sound {band : RSBand} (hb : band.Valid) {b : Bracket}
    (hok : checkBoxRSBand band b = true) : HasZero b := by
  have hopt : checkBoxRSBandOpt band b = some true := by
    unfold checkBoxRSBand at hok
    cases h : checkBoxRSBandOpt band b with
    | none => simp [h] at hok
    | some v => simp [h] at hok; subst v; rfl
  unfold checkBoxRSBandOpt at hopt
  dsimp only at hopt
  split at hopt
  · rename_i hw
    simp only [Bool.and_eq_true] at hw
    have hLoW : |sfrac false b.lo (2 ^ 80) - sfrac false band.cn (2 ^ 80)| ≤
        sfrac false band.maxDeltaQ80 (2 ^ 80) := by
      have h1 := Nat.le_of_ble_eq_true hw.1.1.1.1
      have h2 := Nat.le_of_ble_eq_true hw.1.1.1.2
      have hden : (0 : ℝ) < (2 ^ 80 : Nat) := by positivity
      simp only [sfrac_false_div, ← sub_div, abs_div, abs_of_pos hden, div_le_div_iff_of_pos_right hden, abs_le]
      have h1R : (b.lo : ℝ) ≤ band.cn + band.maxDeltaQ80 := by exact_mod_cast h1
      have h2R : (band.cn : ℝ) ≤ b.lo + band.maxDeltaQ80 := by exact_mod_cast h2
      constructor <;> linarith
    have hHiW : |sfrac false b.hi (2 ^ 80) - sfrac false band.cn (2 ^ 80)| ≤
        sfrac false band.maxDeltaQ80 (2 ^ 80) := by
      have h1 := Nat.le_of_ble_eq_true hw.1.1.2
      have h2 := Nat.le_of_ble_eq_true hw.1.2
      have hden : (0 : ℝ) < (2 ^ 80 : Nat) := by positivity
      simp only [sfrac_false_div, ← sub_div, abs_div, abs_of_pos hden, div_le_div_iff_of_pos_right hden, abs_le]
      have h1R : (b.hi : ℝ) ≤ band.cn + band.maxDeltaQ80 := by exact_mod_cast h1
      have h2R : (band.cn : ℝ) ≤ b.hi + band.maxDeltaQ80 := by exact_mod_cast h2
      constructor <;> linarith
    have hlt : b.lo < b.hi := Nat.blt_eq.mp hw.2
    simp only [bind, Option.bind_eq_some_iff] at hopt
    obtain ⟨gL, hgL, gR, hgR, hbranch⟩ := hopt
    split at hbranch
    · rename_i hνEq
      simp only [Bool.and_eq_true] at hνEq
      have hνL : gL.ν = band.ν := eq_of_beq hνEq.1
      have hνR : gR.ν = band.ν := eq_of_beq hνEq.2
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hbranch
      obtain ⟨wL, hwL, wR, hwR, ⟨headL, headR⟩, hsum, θL, hθL, θR, hθR,
              csL, hcsL, csR, hcsR, sL, hsL, sR, hsR, hne⟩ := hbranch
      obtain ⟨h16L, hflL, hpL, h14L, herrL⟩ := computeRSGeom_spec (F128.ofQ80_encloses b.lo) hgL
      obtain ⟨h16R, hflR, hpR, h14R, herrR⟩ := computeRSGeom_spec (F128.ofQ80_encloses b.hi) hgR
      have hZero (p : Nat) : C128.Encloses C128.zero
          (BSN.headSumC (1 / 2 + I * (sfrac false p (2 ^ 80) : ℝ)) 1) := by
        simp only [BSN.headSumC, Ico_self, sum_empty]; exact C128.zero_encloses
      have ⟨hHeadL, hHeadR⟩ := sumMidBlocksPair_encloses (acc := (C128.zero, C128.zero))
        hb.hBlocks hLoW hHiW hwL hwR (hZero b.lo) (hZero b.hi) hsum
      have hloPos : 0 < sfrac false b.lo (2 ^ 80) := by
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        linarith [(le_div_iff₀ h2pi).mp h16L]
      have hhiPos : 0 < sfrac false b.hi (2 ^ 80) := by
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        linarith [(le_div_iff₀ h2pi).mp h16R]
      have hcsLE := cosSin128_encloses
        (thetaApprox128_encloses hb.hAnchor hloPos (F128.ofQ80_encloses b.lo) hθL) hcsL
      have hcsRE := cosSin128_encloses
        (thetaApprox128_encloses hb.hAnchor hhiPos (F128.ofQ80_encloses b.hi) hθR) hcsR
      have hMainL : (((csL.1.mul headL.1).sub (csL.2.mul headL.2)).smul 2).Encloses
          (mainSumOfPhase (riemannSiegelThetaApproximant 2 0 (sfrac false b.lo (2 ^ 80)))
            (sfrac false b.lo (2 ^ 80)) gL.ν) := by
        rw [hνL, mainSumOfPhase_eq_two_re_headSumC]
        have hrot : ((csL.1.mul headL.1).sub (csL.2.mul headL.2)).Encloses
            (Complex.exp (Complex.I * ((riemannSiegelThetaApproximant 2 0 (sfrac false b.lo (2 ^ 80)) : ℝ) : ℂ)) *
              BSN.headSumC (1 / 2 + I * (sfrac false b.lo (2 ^ 80) : ℝ)) (band.ν + 1)).re := by
          rw [mul_comm Complex.I, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
            Complex.exp_ofReal_mul_I_im]
          exact F128.sub_encloses (F128.mul_encloses hcsLE.1 hHeadL.1)
            (F128.mul_encloses hcsLE.2 hHeadL.2)
        simpa using F128.smul_encloses 2 hrot
      have hMainR : (((csR.1.mul headR.1).sub (csR.2.mul headR.2)).smul 2).Encloses
          (mainSumOfPhase (riemannSiegelThetaApproximant 2 0 (sfrac false b.hi (2 ^ 80)))
            (sfrac false b.hi (2 ^ 80)) gR.ν) := by
        rw [hνR, mainSumOfPhase_eq_two_re_headSumC]
        have hrot : ((csR.1.mul headR.1).sub (csR.2.mul headR.2)).Encloses
            (Complex.exp (Complex.I * ((riemannSiegelThetaApproximant 2 0 (sfrac false b.hi (2 ^ 80)) : ℝ) : ℂ)) *
              BSN.headSumC (1 / 2 + I * (sfrac false b.hi (2 ^ 80) : ℝ)) (band.ν + 1)).re := by
          rw [mul_comm Complex.I, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
            Complex.exp_ofReal_mul_I_im]
          exact F128.sub_encloses (F128.mul_encloses hcsRE.1 hHeadR.1)
            (F128.mul_encloses hcsRE.2 hHeadR.2)
        simpa using F128.smul_encloses 2 hrot
      have hsignL := rsSignFromMain_sound h16L hflL hpL h14L herrL hMainL hsL
      have hsignR := rsSignFromMain_sound h16R hflR hpR h14R herrR hMainR hsR
      apply HighEndpoint.hasZero_of_grid_signs b.lo b.hi (Nat.ble_eq.mpr hlt.le)
      have hden : (1208925819614629174706176 : Nat) = 2 ^ 80 := by norm_num
      rw [hden]
      cases sL <;> cases sR <;> simp at hne hsignL hsignR
      · exact mul_neg_of_pos_of_neg hsignL hsignR
      · exact mul_neg_of_neg_of_pos hsignL hsignR
    · cases hbranch
  · cases hopt

theorem checkPageRSBand_sound {band : RSBand} (hb : band.Valid) {boxes : List Bracket}
    (hok : checkPageRSBand band boxes = true) : ∀ b ∈ boxes, HasZero b := by
  intro b hmem
  exact checkBoxRSBand_sound hb ((List.all_eq_true.mp hok) b hmem)

/-! ### 7. Reflected Single-`rfl` Turing Prefix Counter (`FastTuring`)

Replaces 900-line tactic-generated `Prefix*Count.lean` files with ONE `rfl` check! -/

/-- One Turing integration cell: integrates on `[xCur, xNext]` using the current gain count,
    then verifies `newGains` (disjoint wide RS brackets inside `[xCur, xNext]`) to advance the
    gain count for subsequent cells! -/
structure TuringStep where
  xNext : Nat
  newGains : List (Nat × Nat)
  deriving Repr

/-- Verify a sorted chain of RS sign-change brackets inside `[loBound, hiBound]`. -/
def checkGainsChain (a : ThetaAnchor) (tree : FreqTree) (d den : Nat) :
    Nat → Nat → List (Nat × Nat) → Bool
  | prev, hiBound, [] => Nat.ble prev hiBound
  | prev, hiBound, (gL, gR) :: rest =>
    Nat.ble prev gL &&
    checkRSSignChangeDirect a tree d den gL gR &&
    checkGainsChain a tree d den gR hiBound rest

theorem checkGainsChain_sound {cR : ℝ} {a : ThetaAnchor} {tree : FreqTree}
    {d den : Nat} (ha : a.Valid) (htree : tree.Valid cR d) (hden : 0 < den) :
    ∀ (prev hiBound : Nat) (gs : List (Nat × Nat)),
      checkGainsChain a tree d den prev hiBound gs = true →
      riemannZeta.N ((prev : ℝ) / den) + (gs.length : ℝ) ≤ riemannZeta.N ((hiBound : ℝ) / den)
  | prev, hiBound, [], h => by
    simp only [checkGainsChain, List.length_nil, Nat.cast_zero, add_zero] at h ⊢
    have hle : prev ≤ hiBound := Nat.le_of_ble_eq_true h
    exact riemannZeta.N_mono (div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity))
  | prev, hiBound, (gL, gR) :: rest, h => by
    simp only [checkGainsChain, Bool.and_eq_true] at h
    have hpg : prev ≤ gL := Nat.le_of_ble_eq_true h.1.1
    have hgain := checkRSSignChangeDirect_sound ha htree h.1.2
    have hrest := checkGainsChain_sound ha htree hden gR hiBound rest h.2
    have hmono : riemannZeta.N ((prev : ℝ) / den) ≤ riemannZeta.N ((gL : ℝ) / den) :=
      riemannZeta.N_mono (div_le_div_of_nonneg_right (by exact_mod_cast hpg) (by positivity))
    have hstep : riemannZeta.N ((gL : ℝ) / den) + 1 ≤ riemannZeta.N ((gR : ℝ) / den) :=
      ZetaWindow.prefix_gain (by positivity) hgain
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Lower-bound area accumulator for `upper_prefix`: proves `10 < area (aN/den) (bN/den)` under
    the hypothesis `(K : ℝ) + 1 ≤ N(aN/den)`. -/
def checkUpperSteps (a : ThetaAnchor) (tree : FreqTree) (d den K : Nat) :
    Nat → Nat → F128 → List TuringStep → Option (Nat × F128)
  | xCur, _, acc, [] => some (xCur, acc)
  | xCur, gCur, acc, st :: rest =>
    if Nat.blt xCur st.xNext then do
      let θHi ← thetaExact128 a (F128.ofRat false st.xNext den)
      let uF := θHi.mul invPiF
      -- `uUpper = uF.c + uF.r`, so `θ(xNext/den) ≤ (uUpper / Q) * π`
      let uUpper : Int := uF.c + (uF.r : Int)
      let vMinus1 : Int := ((K + gCur : Nat) : Int)
      let diffF : F128 := ⟨(vMinus1 <<< BITS) - uUpper, 0⟩
      let widthF : F128 := F128.ofRat false (st.xNext - xCur) den
      let cellF := widthF.mul diffF
      -- We only need a lower bound: `cellF.c - cellF.r ≤ width * (v - 1 - uUpper/Q)`!
      -- Even simpler: keep `acc` enclosing a value `≤ actual area`, using `cellF` directly!
      if checkGainsChain a tree d den xCur st.xNext st.newGains then
        checkUpperSteps a tree d den K st.xNext (gCur + st.newGains.length) (acc.add cellF) rest
      else none
    else none

private theorem checkUpperSteps_sound {cR : ℝ} {a : ThetaAnchor} {tree : FreqTree}
    {d den K aN : Nat} (ha : a.Valid) (htree : tree.Valid cR d) (hden : 0 < den)
    (h7 : 7 * den ≤ aN)
    (hbad : (K : ℝ) + 1 ≤ riemannZeta.N ((aN : ℝ) / den)) :
    ∀ (xCur gCur : Nat) (acc : F128) (steps : List TuringStep) (xEnd : Nat) (accEnd : F128) (loAcc : ℝ),
      aN ≤ xCur →
      riemannZeta.N ((aN : ℝ) / den) + (gCur : ℝ) ≤ riemannZeta.N ((xCur : ℝ) / den) →
      acc.Encloses loAcc →
      loAcc ≤ area ((aN : ℝ) / den) ((xCur : ℝ) / den) →
      checkUpperSteps a tree d den K xCur gCur acc steps = some (xEnd, accEnd) →
      aN ≤ xEnd ∧ ∃ loEnd : ℝ, accEnd.Encloses loEnd ∧ loEnd ≤ area ((aN : ℝ) / den) ((xEnd : ℝ) / den)
  | xCur, _, acc, [], xEnd, accEnd, loAcc, hax, _, haccE, haccLe, h => by
    simp only [checkUpperSteps, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hax, loAcc, haccE, haccLe⟩
  | xCur, gCur, acc, st :: rest, xEnd, accEnd, loAcc, hax, hgain, haccE, haccLe, h => by
    unfold checkUpperSteps at h
    dsimp only at h
    split at h
    · rename_i hltb
      have hlt : xCur < st.xNext := Nat.blt_eq.mp hltb
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨θHi, hθHi, hrest⟩ := h
      split at hrest
      · rename_i hchain
        have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
        have h7a : (7 : ℝ) ≤ (aN : ℝ) / den := by
          rw [le_div_iff₀ hdenR]; exact_mod_cast h7
        have haxR : (aN : ℝ) / den ≤ (xCur : ℝ) / den :=
          div_le_div_of_nonneg_right (by exact_mod_cast hax) hdenR.le
        have h7x : (7 : ℝ) ≤ (xCur : ℝ) / den := h7a.trans haxR
        have hxnR : (xCur : ℝ) / den ≤ (st.xNext : ℝ) / den :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) hdenR.le
        have hxNextPos : 0 < (st.xNext : ℝ) / den := by linarith
        have hxNextE : (F128.ofRat false st.xNext den).Encloses ((st.xNext : ℝ) / den) := by
          simpa [sfrac_false_div] using F128.ofRat_encloses hden false (a := st.xNext)
        have hθE := thetaExact128_encloses ha hxNextPos hxNextE hθHi
        have huFE : (θHi.mul invPiF).Encloses (riemannSiegelTheta ((st.xNext : ℝ) / den) * Real.pi⁻¹) :=
          F128.mul_encloses hθE invPiF_encloses
        set uF := θHi.mul invPiF
        set uUpper : Int := uF.c + (uF.r : Int)
        have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
        have hthetaBound : riemannSiegelTheta ((st.xNext : ℝ) / den) ≤ ((uUpper : ℝ) / (Q : Nat)) * Real.pi := by
          have hhi := (abs_le.mp huFE).2
          have h1 : riemannSiegelTheta ((st.xNext : ℝ) / den) / Real.pi ≤ (uUpper : ℝ) / (Q : Nat) := by
            rw [div_eq_mul_inv]
            have : (uUpper : ℝ) / (Q : Nat) = (uF.c : ℝ) / (Q : Nat) + (uF.r : ℝ) / (Q : Nat) := by
              simp [uUpper, add_div]
            linarith
          exact (div_le_iff₀ Real.pi_pos).mp h1
        have hNcur : ((K + 1 + gCur : ℤ) : ℝ) ≤ riemannZeta.N ((xCur : ℝ) / den) := by
          push_cast; linarith
        have hcell := WindowTuring.cell_lower q_pos h7x hxnR hNcur hthetaBound
        have hwidthE : (F128.ofRat false (st.xNext - xCur) den).Encloses
            ((st.xNext : ℝ) / den - (xCur : ℝ) / den) := by
          have hsub : sfrac false (st.xNext - xCur) den = (st.xNext : ℝ) / den - (xCur : ℝ) / den := by
            rw [sfrac_false_div, Nat.cast_sub hlt.le, sub_div]
          rw [← hsub]
          exact F128.ofRat_encloses hden false (a := st.xNext - xCur)
        set vMinus1 : Int := ((K + gCur : Nat) : Int)
        have hdiffE : (⟨(vMinus1 <<< BITS) - uUpper, 0⟩ : F128).Encloses
            (((K + 1 + gCur : ℤ) : ℝ) - 1 - (uUpper : ℝ) / (Q : Nat)) := by
          unfold F128.Encloses; simp only [Nat.cast_zero]
          have heq : ((((vMinus1 <<< BITS) - uUpper : Int) : ℝ) / (Q : Nat)) =
              ((K + 1 + gCur : ℤ) : ℝ) - 1 - (uUpper : ℝ) / (Q : Nat) := by
            rw [int_shiftLeft_BITS]
            simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_div]
            rw [mul_div_cancel_right₀ _ hQR.ne']
            simp only [vMinus1, Int.cast_add, Int.cast_natCast, Int.cast_one]
            push_cast; ring
          rw [heq, sub_self, abs_zero, zero_div]
        set cellVal : ℝ := ((st.xNext : ℝ) / den - (xCur : ℝ) / den) *
            (((K + 1 + gCur : ℤ) : ℝ) - 1 - (uUpper : ℝ) / (Q : Nat))
        have hcellFE : ((F128.ofRat false (st.xNext - xCur) den).mul
            ⟨(vMinus1 <<< BITS) - uUpper, 0⟩).Encloses cellVal :=
          F128.mul_encloses hwidthE hdiffE
        have haccNextE := F128.add_encloses haccE hcellFE
        have haccNextLe : loAcc + cellVal ≤ area ((aN : ℝ) / den) ((st.xNext : ℝ) / den) := by
          rw [← WindowTuring.area_add (by linarith) haxR hxnR]
          exact add_le_add haccLe hcell
        have hgainNext : riemannZeta.N ((aN : ℝ) / den) + ((gCur + st.newGains.length : Nat) : ℝ) ≤
            riemannZeta.N ((st.xNext : ℝ) / den) := by
          have hc := checkGainsChain_sound ha htree hden xCur st.xNext st.newGains hchain
          push_cast; linarith
        exact checkUpperSteps_sound ha htree hden h7 hbad st.xNext (gCur + st.newGains.length)
          _ rest xEnd accEnd (loAcc + cellVal) (hax.trans hlt.le) hgainNext haccNextE haccNextLe hrest
      · cases hrest
    · cases h

/-- Single-`rfl` reflected Turing upper bound: proves `riemannZeta.N (aN / den) ≤ K`! -/
def checkTuringUpper (a : ThetaAnchor) (tree : FreqTree) (d den aN K : Nat)
    (steps : List TuringStep) : Bool :=
  if Nat.ble 1 den && Nat.blt (528 * den) aN then
    match checkUpperSteps a tree d den K aN 0 F128.zero steps with
    | some (bN, acc) =>
      Nat.blt aN bN &&
      Nat.ble bN (40000000000 * den) &&
      decide (((10 : Int) <<< BITS) < acc.c - (acc.r : Int))
    | none => false
  else false

theorem checkTuringUpper_sound {cR : ℝ} {a : ThetaAnchor} {tree : FreqTree}
    {d den aN K : Nat} {steps : List TuringStep}
    (ha : a.Valid) (htree : tree.Valid cR d)
    (hok : checkTuringUpper a tree d den aN K steps = true) :
    riemannZeta.N ((aN : ℝ) / den) ≤ (K : ℝ) := by
  unfold checkTuringUpper at hok
  split at hok
  · rename_i hinit
    simp only [Bool.and_eq_true] at hinit
    have hden : 0 < den := Nat.le_of_ble_eq_true hinit.1
    have h528 : 528 * den < aN := Nat.blt_eq.mp hinit.2
    have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
    cases hst : checkUpperSteps a tree d den K aN 0 F128.zero steps with
    | none => simp [hst] at hok
    | some res =>
      rcases res with ⟨bN, acc⟩
      simp only [hst, Bool.and_eq_true, decide_eq_true_eq] at hok
      have hab : aN < bN := Nat.blt_eq.mp hok.1.1
      have hb40 : bN ≤ 40000000000 * den := Nat.le_of_ble_eq_true hok.1.2
      have hgt10 : ((10 : Int) <<< BITS) < acc.c - (acc.r : Int) := hok.2
      have ha168 : 168 * Real.pi < (aN : ℝ) / den := by
        rw [lt_div_iff₀ hdenR]
        have hpi : 168 * Real.pi < 528 := by linarith [Real.pi_lt_d4]
        have h528R : (528 : ℝ) * den < aN := by exact_mod_cast h528
        nlinarith
      have habR : (aN : ℝ) / den < (bN : ℝ) / den :=
        div_lt_div_of_pos_right (by exact_mod_cast hab) hdenR
      have hbPos : 0 < (bN : ℝ) / den := by linarith [Real.pi_pos]
      have hbLe : (bN : ℝ) / den ≤ 40000000000 := by
        rw [div_le_iff₀ hdenR]; exact_mod_cast hb40
      apply WindowTuring.upper_prefix ha168 habR (WindowTuring.log_budget hbPos hbLe)
      intro hbad
      have h0 : area ((aN : ℝ) / den) ((aN : ℝ) / den) = 0 := by
        simp [WindowTuring.area]
      have ⟨_, loEnd, hloE, hloLe⟩ := checkUpperSteps_sound ha htree hden (by omega) hbad
        aN 0 F128.zero steps bN acc 0 le_rfl (by simp) F128.zero_encloses (by linarith) hst
      have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
      have h10Lt : (10 : ℝ) < loEnd := by
        have hlo := (abs_le.mp hloE).1
        have h10I : (10 : Int) * (Q : Nat) < acc.c - (acc.r : Int) := by
          rwa [← int_shiftLeft_BITS 10]
        have h10R : (((10 : Int) * (Q : Nat) : Int) : ℝ) < ((acc.c - (acc.r : Int) : Int) : ℝ) := by exact_mod_cast h10I
        simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_natCast] at h10R
        have hdiv : (10 : ℝ) < ((acc.c : ℝ) - (acc.r : ℝ)) / (Q : Nat) :=
          (lt_div_iff₀ hQR).mpr h10R
        linarith [show ((acc.c : ℝ) - (acc.r : ℝ)) / (Q : Nat) = (acc.c : ℝ) / (Q : Nat) - (acc.r : ℝ) / (Q : Nat) by ring]
      linarith
  · cases hok

/-- Upper-bound area accumulator for `lower_prefix`: proves `area (aN/den) (bN/den) < -10` under
    the hypothesis `N(bN/den) ≤ K - 1`, certifying `(K : ℝ) ≤ N(bN/den)`! -/
def checkLowerSteps (a : ThetaAnchor) (tree : FreqTree) (d den K : Nat) :
    Nat → List TuringStep → Option (Nat × Nat × F128)
  | xCur, [] => some (xCur, 0, F128.zero)
  | xCur, st :: rest =>
    if Nat.blt xCur st.xNext then do
      let (xEnd, gAfter, accRest) ← checkLowerSteps a tree d den K st.xNext rest
      if checkGainsChain a tree d den xCur st.xNext st.newGains then do
        let θLo ← thetaExact128 a (F128.ofRat false xCur den)
        let uF := θLo.mul invPiF
        let uLower : Int := uF.c - (uF.r : Int)
        let vMinus1 : Int := (K : Int) - 2 - (gAfter : Int)
        let diffF : F128 := ⟨(vMinus1 <<< BITS) - uLower, 0⟩
        let widthF : F128 := F128.ofRat false (st.xNext - xCur) den
        let cellF := widthF.mul diffF
        return (xEnd, gAfter + st.newGains.length, cellF.add accRest)
      else none
    else none

private theorem checkLowerSteps_sound {cR : ℝ} {a : ThetaAnchor} {tree : FreqTree}
    {d den K : Nat} (ha : a.Valid) (htree : tree.Valid cR d) (hden : 0 < den) :
    ∀ (xCur : Nat) (steps : List TuringStep) (xEnd gTot : Nat) (acc : F128),
      7 * den ≤ xCur →
      checkLowerSteps a tree d den K xCur steps = some (xEnd, gTot, acc) →
      xCur ≤ xEnd ∧
      riemannZeta.N ((xCur : ℝ) / den) + (gTot : ℝ) ≤ riemannZeta.N ((xEnd : ℝ) / den) ∧
      (riemannZeta.N ((xEnd : ℝ) / den) ≤ (K : ℝ) - 1 →
        ∃ hiEnd : ℝ, acc.Encloses hiEnd ∧ area ((xCur : ℝ) / den) ((xEnd : ℝ) / den) ≤ hiEnd)
  | xCur, [], xEnd, gTot, acc, _, h => by
    simp only [checkLowerSteps, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    refine ⟨le_rfl, by simp, fun _ => ⟨0, F128.zero_encloses, by simp [WindowTuring.area]⟩⟩
  | xCur, st :: rest, xEnd, gTot, acc, h7x, h => by
    unfold checkLowerSteps at h
    dsimp only at h
    split at h
    · rename_i hltb
      have hlt : xCur < st.xNext := Nat.blt_eq.mp hltb
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨xEnd', gAfter, accRest⟩, hrec, hbranch⟩ := h
      split at hbranch
      · rename_i hchain
        simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hbranch
        obtain ⟨θLo, hθLo, rfl, rfl, rfl⟩ := hbranch
        obtain ⟨hNextEnd, hGainAfter, hAreaAfter⟩ :=
          checkLowerSteps_sound ha htree hden st.xNext rest xEnd' gAfter accRest (by omega) hrec
        have hGainStep := checkGainsChain_sound ha htree hden xCur st.xNext st.newGains hchain
        have hGainTot : riemannZeta.N ((xCur : ℝ) / den) + ((gAfter + st.newGains.length : Nat) : ℝ) ≤
            riemannZeta.N ((xEnd' : ℝ) / den) := by
          push_cast; linarith
        refine ⟨hlt.le.trans hNextEnd, hGainTot, fun hbad => ?_⟩
        obtain ⟨hiRest, hRestE, hRestLe⟩ := hAreaAfter hbad
        have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
        have h7xR : (7 : ℝ) ≤ (xCur : ℝ) / den := by
          rw [le_div_iff₀ hdenR]; exact_mod_cast h7x
        have hxnR : (xCur : ℝ) / den ≤ (st.xNext : ℝ) / den :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) hdenR.le
        have hxeR : (st.xNext : ℝ) / den ≤ (xEnd' : ℝ) / den :=
          div_le_div_of_nonneg_right (by exact_mod_cast hNextEnd) hdenR.le
        have hxCurPos : 0 < (xCur : ℝ) / den := by linarith
        have hxCurE : (F128.ofRat false xCur den).Encloses ((xCur : ℝ) / den) := by
          simpa [sfrac_false_div] using F128.ofRat_encloses hden false (a := xCur)
        have hθE := thetaExact128_encloses ha hxCurPos hxCurE hθLo
        have huFE : (θLo.mul invPiF).Encloses (riemannSiegelTheta ((xCur : ℝ) / den) * Real.pi⁻¹) :=
          F128.mul_encloses hθE invPiF_encloses
        set uF := θLo.mul invPiF
        set uLower : Int := uF.c - (uF.r : Int)
        have hthetaBound : ((uLower : ℝ) / (Q : Nat)) * Real.pi ≤ riemannSiegelTheta ((xCur : ℝ) / den) := by
          have hlo := (abs_le.mp huFE).1
          have h1 : (uLower : ℝ) / (Q : Nat) ≤ riemannSiegelTheta ((xCur : ℝ) / den) / Real.pi := by
            have hdivP : riemannSiegelTheta ((xCur : ℝ) / den) / Real.pi =
                riemannSiegelTheta ((xCur : ℝ) / den) * Real.pi⁻¹ := div_eq_mul_inv _ _
            have hsubU : (uLower : ℝ) / (Q : Nat) = (uF.c : ℝ) / (Q : Nat) - (uF.r : ℝ) / (Q : Nat) := by
              simp only [uLower, Int.cast_sub, Int.cast_natCast, sub_div]
            linarith
          exact (le_div_iff₀ Real.pi_pos).mp h1
        have hNnext : riemannZeta.N ((st.xNext : ℝ) / den) ≤ (((K : ℤ) - 1 - (gAfter : ℤ) : ℤ) : ℝ) := by
          push_cast; linarith
        have hcell := WindowTuring.cell_upper q_pos h7xR hxnR hNnext hthetaBound
        have hwidthE : (F128.ofRat false (st.xNext - xCur) den).Encloses
            ((st.xNext : ℝ) / den - (xCur : ℝ) / den) := by
          have hsub : sfrac false (st.xNext - xCur) den = (st.xNext : ℝ) / den - (xCur : ℝ) / den := by
            rw [sfrac_false_div, Nat.cast_sub hlt.le, sub_div]
          rw [← hsub]
          exact F128.ofRat_encloses hden false (a := st.xNext - xCur)
        set vMinus1 : Int := (K : Int) - 2 - (gAfter : Int)
        have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
        have hdiffE : (⟨(vMinus1 <<< BITS) - uLower, 0⟩ : F128).Encloses
            ((((K : ℤ) - 1 - (gAfter : ℤ) : ℤ) : ℝ) - 1 - (uLower : ℝ) / (Q : Nat)) := by
          unfold F128.Encloses; simp only [Nat.cast_zero]
          have heq : ((((vMinus1 <<< BITS) - uLower : Int) : ℝ) / (Q : Nat)) =
              (((K : ℤ) - 1 - (gAfter : ℤ) : ℤ) : ℝ) - 1 - (uLower : ℝ) / (Q : Nat) := by
            rw [int_shiftLeft_BITS, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_div,
              mul_div_cancel_right₀ _ hQR.ne']
            simp only [vMinus1, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, Int.cast_one]
            ring
          rw [heq, sub_self, abs_zero, zero_div]
        set cellVal : ℝ := ((st.xNext : ℝ) / den - (xCur : ℝ) / den) *
            ((((K : ℤ) - 1 - (gAfter : ℤ) : ℤ) : ℝ) - 1 - (uLower : ℝ) / (Q : Nat))
        have hcellFE : ((F128.ofRat false (st.xNext - xCur) den).mul
            ⟨(vMinus1 <<< BITS) - uLower, 0⟩).Encloses cellVal :=
          F128.mul_encloses hwidthE hdiffE
        refine ⟨cellVal + hiRest, F128.add_encloses hcellFE hRestE, ?_⟩
        rw [← WindowTuring.area_add hxCurPos hxnR hxeR]
        exact add_le_add hcell hRestLe
      · cases hbranch
    · cases h

/-- Single-`rfl` reflected Turing lower bound: proves `(K : ℝ) ≤ riemannZeta.N (bN / den)`! -/
def checkTuringLower (a : ThetaAnchor) (tree : FreqTree) (d den aN bN K : Nat)
    (steps : List TuringStep) : Bool :=
  if Nat.ble 1 den && Nat.blt (528 * den) aN then
    match checkLowerSteps a tree d den K aN steps with
    | some (xEnd, _, acc) =>
      xEnd == bN &&
      Nat.blt aN bN &&
      Nat.ble bN (40000000000 * den) &&
      decide (acc.c + (acc.r : Int) < -((10 : Int) <<< BITS))
    | none => false
  else false

theorem checkTuringLower_sound {cR : ℝ} {a : ThetaAnchor} {tree : FreqTree}
    {d den aN bN K : Nat} {steps : List TuringStep}
    (ha : a.Valid) (htree : tree.Valid cR d)
    (hok : checkTuringLower a tree d den aN bN K steps = true) :
    (K : ℝ) ≤ riemannZeta.N ((bN : ℝ) / den) := by
  unfold checkTuringLower at hok
  split at hok
  · rename_i hinit
    simp only [Bool.and_eq_true] at hinit
    have hden : 0 < den := Nat.le_of_ble_eq_true hinit.1
    have h528 : 528 * den < aN := Nat.blt_eq.mp hinit.2
    have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
    cases hst : checkLowerSteps a tree d den K aN steps with
    | none => simp [hst] at hok
    | some res =>
      rcases res with ⟨xEnd, gTot, acc⟩
      simp only [hst, Bool.and_eq_true, decide_eq_true_eq] at hok
      have hxb : xEnd = bN := eq_of_beq hok.1.1.1
      subst hxb
      have hab : aN < xEnd := Nat.blt_eq.mp hok.1.1.2
      have hb40 : xEnd ≤ 40000000000 * den := Nat.le_of_ble_eq_true hok.1.2
      have hltNeg10 : acc.c + (acc.r : Int) < -((10 : Int) <<< BITS) := hok.2
      have ha168 : 168 * Real.pi < (aN : ℝ) / den := by
        rw [lt_div_iff₀ hdenR]
        have hpi : 168 * Real.pi < 528 := by linarith [Real.pi_lt_d4]
        have h528R : (528 : ℝ) * den < aN := by exact_mod_cast h528
        nlinarith
      have habR : (aN : ℝ) / den < (xEnd : ℝ) / den :=
        div_lt_div_of_pos_right (by exact_mod_cast hab) hdenR
      have hbPos : 0 < (xEnd : ℝ) / den := by linarith [Real.pi_pos]
      have hbLe : (xEnd : ℝ) / den ≤ 40000000000 := by
        rw [div_le_iff₀ hdenR]; exact_mod_cast hb40
      apply WindowTuring.lower_prefix ha168 habR (WindowTuring.log_budget hbPos hbLe)
      intro hbad
      obtain ⟨_, _, hArea⟩ := checkLowerSteps_sound ha htree hden aN steps xEnd gTot acc (by omega) hst
      obtain ⟨hiEnd, hhiE, hhiLe⟩ := hArea hbad
      have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
      have hLtNeg10 : hiEnd < -(10 : ℝ) := by
        have hhi := (abs_le.mp hhiE).2
        have h10I : acc.c + (acc.r : Int) < -((10 : Int) * (Q : Nat)) := by
          rwa [← int_shiftLeft_BITS 10]
        have h10R : ((acc.c + (acc.r : Int) : Int) : ℝ) < ((-((10 : Int) * (Q : Nat)) : Int) : ℝ) := by
          exact_mod_cast h10I
        simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h10R
        have hdiv : ((acc.c : ℝ) + (acc.r : ℝ)) / (Q : Nat) < -(10 : ℝ) :=
          (div_lt_iff₀ hQR).mpr (by linarith)
        linarith [show ((acc.c : ℝ) + (acc.r : ℝ)) / (Q : Nat) = (acc.c : ℝ) / (Q : Nat) + (acc.r : ℝ) / (Q : Nat) by ring]
      linarith
  · cases hok

end Buthe.StageTwo.Opt
