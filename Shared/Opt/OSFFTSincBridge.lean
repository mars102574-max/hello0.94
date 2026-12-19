import Opt.OSFFTSincNarrow
import Opt.OAIRHBridge
import Opt.OSFFTBridge

/-!
# Soundness Bridge for Fixed-Point Gaussian-Windowed Sinc Narrowing (`Opt/OSFFTSincBridge.lean`)

Closes the interface soundness gap identified in external review (`SincInterface.lean`, where
`checkSincBracket48 [] [] [] ... = true` holds vacuously when inputs are uncertified) by tying
every input of `OSFFTSincNarrow.checkSincEndpoint48` and `OSFFTSincNarrow.checkSincBracket48`
explicitly to the grid point `t = t₀ + u · h`, cutoff `ν = ⌊√(t / (2π))⌋₊`, stencil half-width
`R_s ≥ 2`, Gaussian width `σ > 0`, and `Zeta.hardyZ t`.

Explicitly accounts for ALL 5 error sources in a unified rigorous budget `SincErrorBudget`:
1. **Grid sample error (`ε_grid`)**: `2 · ε_grid · ∑_{k ∈ S} |φ_σ(u - k)|`,
2. **Fixed-point weight & arithmetic rounding (`ε_fp`)**:
   `2 · ε_w · ∑_{j < 2 R_s} ‖sGrid[j]‖ + (8 R_s + 4) / 2⁴⁸`,
3. **Gaussian-windowed sinc aliasing + truncation tail (`ε_trunc`)**:
   `2 · (2 √ν · (sincAliasErr σ g + sincTruncErr R_s σ))` — directly plugging into
   `sinc_budget_3e10_26pt_lt`, `sinc_budget_3e10_32pt_lt`, and `sinc_budget_3e10_36pt_lt`,
4. **Window phase / rotation error (`ε_phase`)**:
   `2 · ε_rot · ‖evalSincSum48 sGrid wGrid‖`,
5. **Riemann–Siegel correction & remainder error (`ε_RS`)**:
   `ε_corr + hardyZErrorBoundRS₀ t`.

Concludes that certified opposite-sign integer sinc evaluations beyond `errBound48` imply a
genuine sign change of `Zeta.hardyZ`, a strict critical-line zero `riemannZeta (1/2 + I * t) = 0`,
a certified `Buthe.ZeroBox`, `ValidWideZeroList`, and `Buthe.CriticalLineOn` / `Buthe.SliceZeroEvidence`
via `OAIRHBridge`.

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.Opt.OSFFTSincBridge

open Complex Real Finset Buthe Zeta.RiemannSiegel
open Buthe.StageTwo.Opt
open Buthe.StageTwo.Opt.OSKernel
open Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.OSFFTSincNarrow
open Buthe.Opt.OneShotZeroBracket
open Buthe.Opt.OAIRHBridge

/-! ### 1. Exact Link Between `centeredMainPoly`, `mainSumOfPhase`, and `hardyZApproximantRS₀` -/

/-- The Riemann–Siegel `C₀` correction term with the sign convention matching
    `zVal = n48Add ms corrTerm` in `checkSincEndpoint48`:
    `hardyZApproximantRS₀ t = mainSumOfPhase (θ(t)) t ν + rsCorrTerm ν t`. -/
noncomputable def rsCorrTerm (ν : ℕ) (t : ℝ) : ℝ :=
  -((-1 : ℝ) ^ ν * (t / (2 * Real.pi)) ^ (-(1 / 4) : ℝ) *
    correction (Real.sqrt (t / (2 * Real.pi)) - (ν : ℝ)))

/-- Exact target phase angle `φ(t) = θ(t) - ((log ν) / 2) · t` rotating `centeredMainPoly ν t`
    back to the uncentered Riemann–Siegel main sum. -/
noncomputable def sincTargetPhase (ν : ℕ) (t : ℝ) : ℝ :=
  riemannSiegelThetaApproximant 2 0 t - (Real.log (ν : ℝ) / 2) * t

/-- Exact identity relating `OSFFTSincNarrow.centeredMainPoly` to `BSN.headSumC`. -/
theorem centeredMainPoly_eq_expI_mul_headSumC (ν : ℕ) (t : ℝ) :
    centeredMainPoly ν t =
      expI ((Real.log (ν : ℝ) / 2) * t) * BSN.headSumC (1 / 2 + Complex.I * (t : ℂ)) (ν + 1) := by
  rw [headSumC_eq_sum_dirTerm, Finset.mul_sum]
  unfold centeredMainPoly dirTerm expI
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Rotating `centeredMainPoly ν t` by `expI (sincTargetPhase ν t)` and taking `2 · Re` recovers
    `mainSumOfPhase (riemannSiegelThetaApproximant 2 0 t) t ν` identically. -/
theorem two_re_rot_mul_centeredMainPoly (ν : ℕ) (t : ℝ) :
    2 * (expI (sincTargetPhase ν t) * centeredMainPoly ν t).re =
      mainSumOfPhase (riemannSiegelThetaApproximant 2 0 t) t ν := by
  rw [centeredMainPoly_eq_expI_mul_headSumC, ← mul_assoc, ← expI_add]
  unfold sincTargetPhase
  rw [sub_add_cancel, mainSumOfPhase_eq_two_re_headSumC]
  rfl

/-- Exact decomposition of `hardyZApproximantRS₀ t` into rotated `centeredMainPoly` plus `rsCorrTerm`. -/
theorem hardyZApproximantRS₀_eq_centered {ν : ℕ} {t : ℝ}
    (hfloor : ⌊Real.sqrt (t / (2 * Real.pi))⌋₊ = ν) :
    hardyZApproximantRS₀ t =
      2 * (expI (sincTargetPhase ν t) * centeredMainPoly ν t).re + rsCorrTerm ν t := by
  unfold hardyZApproximantRS₀ rsCorrTerm
  rw [hfloor, two_re_rot_mul_centeredMainPoly]
  ring

/-! ### 2. Soundness of the Pure-`Nat` Q48 Dot Product `evalSincSum48` -/

private theorem B48_eq_4096_Q48' : (B48 : ℝ) = 4096 * Q48R := by
  unfold B48 Q48R Q48; norm_num

private theorem n48Add_val_of_abs_le {x y : Nat} {A B : ℝ}
    (hA : |n48Val x| ≤ A) (hB : |n48Val y| ≤ B) (hAB : A + B ≤ 4096) :
    n48Val (n48Add x y) = n48Val x + n48Val y := by
  apply n48Add_val
  unfold n48Val B48R at hA hB
  have h1 : -(A * Q48R) ≤ (x : ℝ) - (B48 : ℝ) := by
    have := (le_div_iff₀ Q48R_pos).mp (abs_le.mp hA).1; linarith
  have h2 : -(B * Q48R) ≤ (y : ℝ) - (B48 : ℝ) := by
    have := (le_div_iff₀ Q48R_pos).mp (abs_le.mp hB).1; linarith
  have hleR : (B48 : ℝ) ≤ ((x + y : Nat) : ℝ) := by
    rw [Nat.cast_add]; nlinarith only [h1, h2, hAB, B48_eq_4096_Q48', Q48R_pos]
  exact Nat.cast_le.mp hleR

private theorem n48Sub_val_of_abs_le {x y : Nat} {A B : ℝ}
    (hA : |n48Val x| ≤ A) (hB : |n48Val y| ≤ B) (hAB : A + B ≤ 4096) :
    n48Val (n48Sub x y) = n48Val x - n48Val y := by
  apply n48Sub_val
  unfold n48Val B48R at hA hB
  have h1 : -(A * Q48R) ≤ (x : ℝ) - (B48 : ℝ) := by
    have := (le_div_iff₀ Q48R_pos).mp (abs_le.mp hA).1; linarith
  have h2 : (y : ℝ) - (B48 : ℝ) ≤ B * Q48R := by
    have := (div_le_iff₀ Q48R_pos).mp (abs_le.mp hB).2; linarith
  have hleR : (y : ℝ) ≤ ((x + B48 : Nat) : ℝ) := by
    rw [Nat.cast_add]; nlinarith only [h1, h2, hAB, B48_eq_4096_Q48', Q48R_pos]
  exact Nat.cast_le.mp hleR

/-- Exact list-valued complex dot product of `B48`-biased `CN48` values and `N48` weights. -/
noncomputable def listDotC : List CN48 → List Nat → ℂ
  | [], _ => 0
  | _, [] => 0
  | s :: ss, w :: ws => cn48Val s * (n48Val w : ℂ) + listDotC ss ws

/-- Exact list L1 product norm `∑ |re_j| |w_j|` / `∑ ‖s_j‖ |w_j|` helper. -/
noncomputable def listProdNorm : List CN48 → List Nat → ℝ
  | [], _ => 0
  | _, [] => 0
  | s :: ss, w :: ws => ‖cn48Val s‖ * |n48Val w| + listProdNorm ss ws

private theorem listProdNorm_nonneg (ss : List CN48) (ws : List Nat) : 0 ≤ listProdNorm ss ws := by
  induction ss generalizing ws with
  | nil => simp [listProdNorm]
  | cons s ss ih =>
    cases ws with
    | nil => simp [listProdNorm]
    | cons w ws =>
      simp only [listProdNorm]
      exact add_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (ih ws)

private theorem list_brecOn_cons_eval {α β γ : Type}
    (F : (t : List α) → List.below (motive := fun _ => β) t → β)
    (E : β → γ) (G : β → γ) (a : α) (l : List α)
    (hstep : ∀ b : List.below (motive := fun _ => β) (a :: l), E (F (a :: l) b) = G b.1) :
    E (List.brecOn (motive := fun _ => β) (a :: l) F) = G (List.brecOn (motive := fun _ => β) l F) := by
  let recVal : List.below (motive := fun _ => β) (a :: l) :=
    List.rec (motive := fun t => PProd β (List.below (motive := fun _ => β) t))
      (PProd.mk (F [] PUnit.unit) PUnit.unit)
      (fun hd tl ih => PProd.mk (F (hd :: tl) ih) ih) l
  have h1 : List.brecOn (motive := fun _ => β) (a :: l) F = F (a :: l) recVal := rfl
  have h2 : recVal.1 = List.brecOn (motive := fun _ => β) l F := rfl
  rw [h1, hstep recVal, h2]

private theorem evalSincSum48Aux_def (xs : List CN48) (ys : List Nat) (a : CN48) :
    evalSincSum48Aux xs ys a =
      List.brecOn (motive := fun _ => List Nat → CN48 → CN48) xs evalSincSum48Aux._f ys a := by
  delta evalSincSum48Aux; rfl

private theorem evalSincSum48Aux_nil (ys : List Nat) (acc : CN48) :
    evalSincSum48Aux [] ys acc = acc := rfl

private theorem evalSincSum48Aux_cons (s : CN48) (ss : List CN48) (w : Nat) (ws : List Nat) (acc : CN48) :
    evalSincSum48Aux (s :: ss) (w :: ws) acc =
      evalSincSum48Aux ss ws ⟨n48Add acc.re (n48Mul s.re w), n48Add acc.im (n48Mul s.im w)⟩ :=
  (evalSincSum48Aux_def (s :: ss) (w :: ws) acc).trans <|
    (list_brecOn_cons_eval evalSincSum48Aux._f (fun f => f (w :: ws) acc)
      (fun f => f ws ⟨n48Add acc.re (n48Mul s.re w), n48Add acc.im (n48Mul s.im w)⟩)
      s ss (fun _ => rfl)).trans
      (evalSincSum48Aux_def ss ws ⟨n48Add acc.re (n48Mul s.re w), n48Add acc.im (n48Mul s.im w)⟩).symm

theorem evalSincSum48Aux_approx (ss : List CN48) (ws : List Nat) (acc : CN48)
    (hlen : ss.length = ws.length)
    (hreBd : |n48Val acc.re| + listProdNorm ss ws + (ss.length : ℝ) / Q48R ≤ 2000)
    (himBd : |n48Val acc.im| + listProdNorm ss ws + (ss.length : ℝ) / Q48R ≤ 2000) :
    |n48Val (evalSincSum48Aux ss ws acc).re - (n48Val acc.re + (listDotC ss ws).re)| ≤
      (ss.length : ℝ) / Q48R ∧
    |n48Val (evalSincSum48Aux ss ws acc).im - (n48Val acc.im + (listDotC ss ws).im)| ≤
      (ss.length : ℝ) / Q48R := by
  induction ss generalizing ws acc with
  | nil =>
    cases ws with
    | nil =>
      rw [evalSincSum48Aux_nil]
      simp only [listDotC, List.length_nil, Nat.cast_zero, zero_div,
        Complex.zero_re, Complex.zero_im, add_zero, sub_self, abs_zero, le_refl, and_self]
    | cons _ _ => simp at hlen
  | cons s ss ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      have hlen' : ss.length = ws.length := by simpa using hlen
      have hnn := listProdNorm_nonneg ss ws
      have hlenCast : (((s :: ss).length : Nat) : ℝ) / Q48R = 1 / Q48R + (ss.length : ℝ) / Q48R := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
      simp only [listProdNorm] at hreBd himBd
      rw [hlenCast] at hreBd himBd
      have htermLe : ‖cn48Val s‖ * |n48Val w| ≤ 2000 := by
        have h1 : 0 ≤ |n48Val acc.re| := abs_nonneg _
        have h2 : 0 ≤ (1 : ℝ) / Q48R := div_nonneg zero_le_one Q48R_pos.le
        have h3 : 0 ≤ (ss.length : ℝ) / Q48R := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
        linarith
      have hreMulLe : |n48Val s.re| * |n48Val w| ≤ 2048 := by
        have h1 : |n48Val s.re| ≤ ‖cn48Val s‖ := Complex.abs_re_le_norm (cn48Val s)
        exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (htermLe.trans (by norm_num))
      have himMulLe : |n48Val s.im| * |n48Val w| ≤ 2048 := by
        have h1 : |n48Val s.im| ≤ ‖cn48Val s‖ := Complex.abs_im_le_norm (cn48Val s)
        exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (htermLe.trans (by norm_num))
      have hmRe := n48Mul_approx (n48Mul_noUnder_of_abs hreMulLe)
      have hmIm := n48Mul_approx (n48Mul_noUnder_of_abs himMulLe)
      have hmReAbs : |n48Val (n48Mul s.re w)| ≤ ‖cn48Val s‖ * |n48Val w| + 1 / Q48R := by
        have h1 : |n48Val s.re * n48Val w| ≤ ‖cn48Val s‖ * |n48Val w| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm (cn48Val s)) (abs_nonneg _)
        have h2 := abs_sub_abs_le_abs_sub (n48Val (n48Mul s.re w)) (n48Val s.re * n48Val w)
        linarith
      have hmImAbs : |n48Val (n48Mul s.im w)| ≤ ‖cn48Val s‖ * |n48Val w| + 1 / Q48R := by
        have h1 : |n48Val s.im * n48Val w| ≤ ‖cn48Val s‖ * |n48Val w| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm (cn48Val s)) (abs_nonneg _)
        have h2 := abs_sub_abs_le_abs_sub (n48Val (n48Mul s.im w)) (n48Val s.im * n48Val w)
        linarith
      have haddRe : n48Val (n48Add acc.re (n48Mul s.re w)) = n48Val acc.re + n48Val (n48Mul s.re w) :=
        n48Add_val_of_abs_le le_rfl hmReAbs (by
          have h3 : 0 ≤ (ss.length : ℝ) / Q48R := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
          linarith)
      have haddIm : n48Val (n48Add acc.im (n48Mul s.im w)) = n48Val acc.im + n48Val (n48Mul s.im w) :=
        n48Add_val_of_abs_le le_rfl hmImAbs (by
          have h3 : 0 ≤ (ss.length : ℝ) / Q48R := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
          linarith)
      rw [evalSincSum48Aux_cons, hlenCast]
      generalize n48Add acc.re (n48Mul s.re w) = re1 at haddRe ⊢
      generalize n48Add acc.im (n48Mul s.im w) = im1 at haddIm ⊢
      have hacc1Re : |n48Val re1| + listProdNorm ss ws + (ss.length : ℝ) / Q48R ≤ 2000 := by
        rw [haddRe]
        have htri := abs_add_le (n48Val acc.re) (n48Val (n48Mul s.re w))
        linarith
      have hacc1Im : |n48Val im1| + listProdNorm ss ws + (ss.length : ℝ) / Q48R ≤ 2000 := by
        rw [haddIm]
        have htri := abs_add_le (n48Val acc.im) (n48Val (n48Mul s.im w))
        linarith
      have ⟨ihRe, ihIm⟩ := ih ws ⟨re1, im1⟩ hlen' hacc1Re hacc1Im
      rw [haddRe] at ihRe
      rw [haddIm] at ihIm
      simp only [listDotC, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add, cn48Val_re, cn48Val_im]
      refine ⟨?_, ?_⟩
      · have hsp : n48Val (evalSincSum48Aux ss ws ⟨re1, im1⟩).re -
            (n48Val acc.re + (n48Val s.re * n48Val w + (listDotC ss ws).re)) =
            (n48Val (evalSincSum48Aux ss ws ⟨re1, im1⟩).re -
              (n48Val acc.re + n48Val (n48Mul s.re w) + (listDotC ss ws).re)) +
            (n48Val (n48Mul s.re w) - n48Val s.re * n48Val w) := by ring
        rw [hsp]
        exact (abs_add_le _ _).trans (by linarith only [ihRe, hmRe])
      · have hsp : n48Val (evalSincSum48Aux ss ws ⟨re1, im1⟩).im -
            (n48Val acc.im + (n48Val s.im * n48Val w + (listDotC ss ws).im)) =
            (n48Val (evalSincSum48Aux ss ws ⟨re1, im1⟩).im -
              (n48Val acc.im + n48Val (n48Mul s.im w) + (listDotC ss ws).im)) +
            (n48Val (n48Mul s.im w) - n48Val s.im * n48Val w) := by ring
        rw [hsp]
        exact (abs_add_le _ _).trans (by linarith only [ihIm, hmIm])

/-- Complex norm accuracy of `evalSincSum48 sGrid wGrid` against the exact real/complex dot product. -/
theorem evalSincSum48_approx {sGrid : List CN48} {wGrid : List Nat}
    (hlen : sGrid.length = wGrid.length)
    (hbd : listProdNorm sGrid wGrid + (sGrid.length : ℝ) / Q48R ≤ 2000) :
    ‖cn48Val (evalSincSum48 sGrid wGrid) - listDotC sGrid wGrid‖ ≤
      2 * (sGrid.length : ℝ) / Q48R := by
  have hacc : |n48Val B48| + listProdNorm sGrid wGrid + (sGrid.length : ℝ) / Q48R ≤ 2000 := by
    rw [n48Val_B48, abs_zero, zero_add]; exact hbd
  have h := evalSincSum48Aux_approx sGrid wGrid ⟨B48, B48⟩ hlen hacc hacc
  simp only [n48Val_B48, zero_add] at h
  have hnorm := complex_norm_le_of_re_im (z := cn48Val (evalSincSum48 sGrid wGrid) - listDotC sGrid wGrid) h.1 h.2
  linarith

theorem listDotC_eq_sum :
    ∀ (ss : List CN48) (ws : List Nat) (hlen : ss.length = ws.length),
      listDotC ss ws = ∑ j : Fin ss.length, cn48Val (ss[j.1]'j.2) * (n48Val (ws[j.1]'(hlen ▸ j.2)) : ℂ)
  | [], [], _ => by simp [listDotC]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: ss, w :: ws, h => by
    have hlen' : ss.length = ws.length := by simpa using h
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [listDotC, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ]
    rw [listDotC_eq_sum ss ws hlen']

theorem listProdNorm_eq_sum :
    ∀ (ss : List CN48) (ws : List Nat) (hlen : ss.length = ws.length),
      listProdNorm ss ws = ∑ j : Fin ss.length, ‖cn48Val (ss[j.1]'j.2)‖ * |n48Val (ws[j.1]'(hlen ▸ j.2))|
  | [], [], _ => by simp [listProdNorm]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: ss, w :: ws, h => by
    have hlen' : ss.length = ws.length := by simpa using h
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [listProdNorm, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ]
    rw [listProdNorm_eq_sum ss ws hlen']

/-- The `2 R_s`-point integer stencil `Icc (⌊u⌋ - R_s + 1) (⌊u⌋ + R_s)` centered around `u`. -/
noncomputable def stencilSet (Rs : ℕ) (u : ℝ) : Finset ℤ :=
  Finset.Icc (⌊u⌋ - (Rs : ℤ) + 1) (⌊u⌋ + (Rs : ℤ))

/-- Index `k_j = ⌊u⌋ - R_s + 1 + j` mapping list position `j ∈ {0 .. 2 R_s - 1}` to stencil index. -/
noncomputable def stencilIdx (Rs : ℕ) (u : ℝ) (j : ℕ) : ℤ :=
  ⌊u⌋ - (Rs : ℤ) + 1 + (j : ℤ)

private theorem sum_stencilSet_eq_fin {α : Type*} [AddCommMonoid α] (Rs : ℕ) (u : ℝ) (f : ℤ → α) :
    ∑ k ∈ stencilSet Rs u, f k = ∑ j : Fin (2 * Rs), f (stencilIdx Rs u j.1) := by
  symm
  refine Finset.sum_nbij (fun j : Fin (2 * Rs) => stencilIdx Rs u j.1) ?_ ?_ ?_ ?_
  · intro j _
    simp only [stencilSet, stencilIdx, Finset.mem_Icc]
    have hj : (j.1 : ℤ) < (2 * Rs : ℕ) := by exact_mod_cast j.2
    push_cast at hj; omega
  · intro j₁ _ j₂ _ h
    simp only [stencilIdx] at h
    exact Fin.ext (by omega)
  · intro k hk
    simp only [stencilSet, Finset.mem_coe, Finset.mem_Icc] at hk
    have hnn : 0 ≤ k - (⌊u⌋ - (Rs : ℤ) + 1) := by omega
    have hlt : (k - (⌊u⌋ - (Rs : ℤ) + 1)).toNat < 2 * Rs := by omega
    refine ⟨⟨(k - (⌊u⌋ - (Rs : ℤ) + 1)).toNat, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    simp only [stencilIdx]
    omega
  · intro _ _; rfl

/-! ### 3. Explicit 5-Source Error Budget & Certified Sinc Endpoint Soundness -/

/-- Explicit decomposition of all 5 error sources for a `2 R_s`-point fixed-point Gaussian-windowed
    sinc evaluation at `t = t₀ + u · h`:
    1. `epsGridTerm`: OS-FFT grid sample error propagated through `∑ |φ_σ(u - k)|`,
    2. `epsFpTerm`: fixed-point weight quantization + Q48 dot-product & final arithmetic rounding,
    3. `epsTruncTerm`: Gaussian-windowed Whittaker–Shannon aliasing + finite `2 R_s`-point truncation tail,
    4. `epsPhaseTerm`: window phase / shift / rotation error `‖rot - exp(i φ(t))‖`,
    5. `epsRSTerm`: Riemann–Siegel correction error + RS remainder `hardyZErrorBoundRS₀ t`. -/
structure SincErrorBudget where
  epsGridTerm : ℝ
  epsFpTerm : ℝ
  epsTruncTerm : ℝ
  epsPhaseTerm : ℝ
  epsRSTerm : ℝ

/-- Total real error bound summing all 5 error sources. -/
def SincErrorBudget.total (b : SincErrorBudget) : ℝ :=
  b.epsGridTerm + b.epsFpTerm + b.epsTruncTerm + b.epsPhaseTerm + b.epsRSTerm

/-- Complete soundness certificate tying all inputs of `checkSincEndpoint48` to `t = t₀ + u · h`,
    cutoff `ν`, stencil half-width `R_s ≥ 2`, Gaussian width `σ > 0`, and all 5 error sources.
    Note: `2 ≤ Rs` and `sGrid.length = 2 * Rs`, `wGrid.length = 2 * Rs` strictly exclude the
    empty-list vacuity identified in `SincInterface.lean`. -/
structure SincEndpointCert (ν Rs : ℕ) (σ h g t0 u : ℝ)
    (sGrid : List CN48) (wGrid : List Nat) (rot : CN48) (corrTerm errBound48 : Nat) : Type where
  hν : 1 ≤ ν
  hRs : 2 ≤ Rs
  hLenS : sGrid.length = 2 * Rs
  hLenW : wGrid.length = 2 * Rs
  hσ : 0 < σ
  hh : 0 < h
  hg : 0 < g
  hNyq : (Real.log (ν : ℝ) / 2) * h / (2 * Real.pi) + g ≤ 1 / 2
  hT16 : 16 ≤ (t0 + u * h) / (2 * Real.pi)
  hFloor : ⌊Real.sqrt ((t0 + u * h) / (2 * Real.pi))⌋₊ = ν
  -- Non-overflow guards for `Q48` arithmetic (satisfied with huge margin at all RH heights)
  hProdBd : listProdNorm sGrid wGrid + ((2 * Rs : ℕ) : ℝ) / Q48R ≤ 2000
  hsHatBd : ‖cn48Val (evalSincSum48 sGrid wGrid)‖ ≤ 1000
  hRotNorm : ‖cn48Val rot‖ ≤ 1.05
  hCorrNorm : |n48Val corrTerm| ≤ 10
  -- Explicit non-negative error parameters for all 5 sources
  epsGrid : ℝ
  epsWeight : ℝ
  epsRot : ℝ
  epsCorr : ℝ
  hEpsGridNN : 0 ≤ epsGrid
  hEpsWeightNN : 0 ≤ epsWeight
  hEpsRotNN : 0 ≤ epsRot
  hEpsCorrNN : 0 ≤ epsCorr
  -- (1) Grid sample accuracy on every stencil point `k_j = ⌊u⌋ - R_s + 1 + j`
  hGridAcc : ∀ (j : Nat) (hj : j < 2 * Rs),
    ‖cn48Val (sGrid[j]'(hLenS.symm ▸ hj)) -
      centeredMainPoly ν (t0 + (stencilIdx Rs u j : ℝ) * h)‖ ≤ epsGrid
  -- (2) Fixed-point kernel weight accuracy on every stencil point `k_j`
  hWeightAcc : ∀ (j : Nat) (hj : j < 2 * Rs),
    |n48Val (wGrid[j]'(hLenW.symm ▸ hj)) -
      gaussSinc σ (u - (stencilIdx Rs u j : ℝ))| ≤ epsWeight
  -- (4) Window phase / rotation accuracy against `expI (θ(t) - (log ν / 2) · t)`
  hRotAcc : ‖cn48Val rot - expI (sincTargetPhase ν (t0 + u * h))‖ ≤ epsRot
  -- (5) Riemann–Siegel correction accuracy against `rsCorrTerm ν t`
  hCorrAcc : |n48Val corrTerm - rsCorrTerm ν (t0 + u * h)| ≤ epsCorr
  -- Budget dominance: `errBound48 / 2^48` covers the sum of ALL 5 error sources
  hBudget :
    let b : SincErrorBudget := {
      epsGridTerm := 2 * epsGrid * (∑ k ∈ stencilSet Rs u, |gaussSinc σ (u - (k : ℝ))|),
      epsFpTerm :=
        2 * (epsWeight * (∑ j : Fin (2 * Rs), ‖cn48Val (sGrid[j.1]'(hLenS.symm ▸ j.2))‖) +
             (4 * (Rs : ℝ)) / Q48R) + 4 / Q48R,
      epsTruncTerm := 2 * (2 * Real.sqrt (ν : ℝ) * (sincAliasErr σ g + sincTruncErr Rs σ)),
      epsPhaseTerm := 2 * epsRot * ‖cn48Val (evalSincSum48 sGrid wGrid)‖,
      epsRSTerm := epsCorr + hardyZErrorBoundRS₀ (t0 + u * h)
    }
    b.total ≤ (errBound48 : ℝ) / Q48R

/-- Core error bound: under `SincEndpointCert`, the Q48 value `zVal` inside `checkSincEndpoint48`
    approximates `Zeta.hardyZ (t₀ + u · h)` within `(errBound48 : ℝ) / Q48R`. -/
theorem checkSincEndpoint48_val_error {ν Rs : ℕ} {σ h g t0 u : ℝ}
    {sGrid : List CN48} {wGrid : List Nat} {rot : CN48} {corrTerm errBound48 : Nat}
    (hCert : SincEndpointCert ν Rs σ h g t0 u sGrid wGrid rot corrTerm errBound48) :
    let sHat := evalSincSum48 sGrid wGrid
    let re1 := n48Sub (n48Mul rot.re sHat.re) (n48Mul rot.im sHat.im)
    let ms := n48Add re1 re1
    let zVal := n48Add ms corrTerm
    |Zeta.hardyZ (t0 + u * h) - n48Val zVal| ≤ (errBound48 : ℝ) / Q48R := by
  intro sHat re1 ms zVal
  set t : ℝ := t0 + u * h
  set φ : ℝ := sincTargetPhase ν t
  have hLenEq : sGrid.length = wGrid.length := hCert.hLenS.trans hCert.hLenW.symm
  -- Step 1: Q48 arithmetic error in `re1`, `ms`, `zVal` (`≤ 4 / Q48R`)
  have hRotReLe : |n48Val rot.re| ≤ 1.05 :=
    (Complex.abs_re_le_norm (cn48Val rot)).trans hCert.hRotNorm
  have hRotImLe : |n48Val rot.im| ≤ 1.05 :=
    (Complex.abs_im_le_norm (cn48Val rot)).trans hCert.hRotNorm
  have hsHatReLe : |n48Val sHat.re| ≤ 1000 :=
    (Complex.abs_re_le_norm (cn48Val sHat)).trans hCert.hsHatBd
  have hsHatImLe : |n48Val sHat.im| ≤ 1000 :=
    (Complex.abs_im_le_norm (cn48Val sHat)).trans hCert.hsHatBd
  have hmRe := n48Mul_approx (n48Mul_noUnder_of_abs (x := rot.re) (y := sHat.re)
    (by exact (mul_le_mul hRotReLe hsHatReLe (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have hmIm := n48Mul_approx (n48Mul_noUnder_of_abs (x := rot.im) (y := sHat.im)
    (by exact (mul_le_mul hRotImLe hsHatImLe (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have hqSmall : (4 : ℝ) / Q48R ≤ 1 := by unfold Q48R Q48; norm_num
  have hprod1 : |n48Val (n48Mul rot.re sHat.re)| ≤ 1051 := by
    have h1 : |n48Val rot.re * n48Val sHat.re| ≤ 1050 := by
      rw [abs_mul]; exact (mul_le_mul hRotReLe hsHatReLe (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h2 := abs_sub_abs_le_abs_sub (n48Val (n48Mul rot.re sHat.re)) (n48Val rot.re * n48Val sHat.re)
    linarith
  have hprod2 : |n48Val (n48Mul rot.im sHat.im)| ≤ 1051 := by
    have h1 : |n48Val rot.im * n48Val sHat.im| ≤ 1050 := by
      rw [abs_mul]; exact (mul_le_mul hRotImLe hsHatImLe (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h2 := abs_sub_abs_le_abs_sub (n48Val (n48Mul rot.im sHat.im)) (n48Val rot.im * n48Val sHat.im)
    linarith
  have hre1Val : n48Val re1 = n48Val (n48Mul rot.re sHat.re) - n48Val (n48Mul rot.im sHat.im) :=
    n48Sub_val_of_abs_le hprod1 hprod2 (by norm_num)
  have hre1Err : |n48Val re1 - (cn48Val rot * cn48Val sHat).re| ≤ 2 / Q48R := by
    rw [hre1Val, Complex.mul_re, cn48Val_re, cn48Val_re, cn48Val_im, cn48Val_im]
    have hsp : (n48Val (n48Mul rot.re sHat.re) - n48Val (n48Mul rot.im sHat.im)) -
        (n48Val rot.re * n48Val sHat.re - n48Val rot.im * n48Val sHat.im) =
        (n48Val (n48Mul rot.re sHat.re) - n48Val rot.re * n48Val sHat.re) -
        (n48Val (n48Mul rot.im sHat.im) - n48Val rot.im * n48Val sHat.im) := by ring
    rw [hsp]; exact (abs_sub _ _).trans (by linarith only [hmRe, hmIm])
  have hre1Abs : |n48Val re1| ≤ 1052 := by
    have h1 : |(cn48Val rot * cn48Val sHat).re| ≤ 1050 := by
      calc |(cn48Val rot * cn48Val sHat).re| ≤ ‖cn48Val rot * cn48Val sHat‖ := Complex.abs_re_le_norm _
        _ = ‖cn48Val rot‖ * ‖cn48Val sHat‖ := norm_mul _ _
        _ ≤ 1.05 * 1000 := mul_le_mul hCert.hRotNorm hCert.hsHatBd (norm_nonneg _) (by norm_num)
        _ = 1050 := by norm_num
    have h2 := abs_sub_abs_le_abs_sub (n48Val re1) (cn48Val rot * cn48Val sHat).re
    linarith
  have hmsVal : n48Val ms = n48Val re1 + n48Val re1 :=
    n48Add_val_of_abs_le hre1Abs hre1Abs (by norm_num)
  have hmsAbs : |n48Val ms| ≤ 2104 := by
    rw [hmsVal]; exact (abs_add_le _ _).trans (by linarith only [hre1Abs])
  have hzValEq : n48Val zVal = n48Val ms + n48Val corrTerm :=
    n48Add_val_of_abs_le hmsAbs hCert.hCorrNorm (by norm_num)
  have hArithErr : |n48Val zVal - (2 * (cn48Val rot * cn48Val sHat).re + n48Val corrTerm)| ≤ 4 / Q48R := by
    rw [hzValEq, hmsVal]
    have hsp : (n48Val re1 + n48Val re1 + n48Val corrTerm) -
        (2 * (cn48Val rot * cn48Val sHat).re + n48Val corrTerm) =
        2 * (n48Val re1 - (cn48Val rot * cn48Val sHat).re) := by ring
    rw [hsp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  -- Step 2: Combine `evalSincSum48_approx`, weight error, and `gaussSinc_dirichlet_poly_error_le`
  have hDotErr : ‖cn48Val sHat - listDotC sGrid wGrid‖ ≤ (4 * (Rs : ℝ)) / Q48R := by
    have h1 := evalSincSum48_approx hLenEq (by rw [hCert.hLenS]; exact hCert.hProdBd)
    rw [hCert.hLenS, Nat.cast_mul, Nat.cast_ofNat] at h1
    linarith
  set sFn : ℤ → ℂ := fun k =>
    if hk : k ∈ stencilSet Rs u then
      have hj : (k - (⌊u⌋ - (Rs : ℤ) + 1)).toNat < 2 * Rs := by
        simp only [stencilSet, Finset.mem_Icc] at hk; omega
      cn48Val (sGrid[(k - (⌊u⌋ - (Rs : ℤ) + 1)).toNat]'(hCert.hLenS.symm ▸ hj))
    else 0
  have hsFnAt : ∀ (j : Fin (2 * Rs)), sFn (stencilIdx Rs u j.1) = cn48Val (sGrid[j.1]'(hCert.hLenS.symm ▸ j.2)) := by
    intro j
    have hmem : stencilIdx Rs u j.1 ∈ stencilSet Rs u := by
      simp only [stencilSet, stencilIdx, Finset.mem_Icc]
      have hj : (j.1 : ℤ) < (2 * Rs : ℕ) := by exact_mod_cast j.2
      push_cast at hj; omega
    have hidx : (stencilIdx Rs u j.1 - (⌊u⌋ - (Rs : ℤ) + 1)).toNat = j.1 := by
      simp only [stencilIdx]; omega
    dsimp only [sFn]
    simp only [hmem, ↓reduceDIte]
    congr 1
    simp only [hidx]
  have hGridFn : ∀ k ∈ stencilSet Rs u,
      ‖sFn k - centeredMainPoly ν (t0 + (k : ℝ) * h)‖ ≤ hCert.epsGrid := by
    intro k hk
    have hj : (k - (⌊u⌋ - (Rs : ℤ) + 1)).toNat < 2 * Rs := by
      simp only [stencilSet, Finset.mem_Icc] at hk; omega
    have hkEq : stencilIdx Rs u (k - (⌊u⌋ - (Rs : ℤ) + 1)).toNat = k := by
      simp only [stencilSet, Finset.mem_Icc] at hk; simp only [stencilIdx]; omega
    have h1 := hCert.hGridAcc (k - (⌊u⌋ - (Rs : ℤ) + 1)).toNat hj
    rw [hkEq] at h1
    simpa [sFn, hk] using h1
  have hSincAnalytic : ‖(∑ k ∈ stencilSet Rs u, sFn k * (gaussSinc σ (u - (k : ℝ)) : ℂ)) -
        centeredMainPoly ν t‖ ≤
      hCert.epsGrid * (∑ k ∈ stencilSet Rs u, |gaussSinc σ (u - (k : ℝ))|) +
      2 * Real.sqrt (ν : ℝ) * (sincAliasErr σ g + sincTruncErr Rs σ) :=
    gaussSinc_dirichlet_poly_error_le hCert.hν hCert.hRs hCert.hσ hCert.hh hCert.hg
      hCert.hNyq t0 u sFn hGridFn
  have hExactDotEq : ∑ k ∈ stencilSet Rs u, sFn k * (gaussSinc σ (u - (k : ℝ)) : ℂ) =
      ∑ j : Fin (2 * Rs), cn48Val (sGrid[j.1]'(hCert.hLenS.symm ▸ j.2)) *
        (gaussSinc σ (u - (stencilIdx Rs u j.1 : ℝ)) : ℂ) := by
    rw [sum_stencilSet_eq_fin]
    exact Finset.sum_congr rfl fun j _ => by rw [hsFnAt j]
  have hListDotFin : listDotC sGrid wGrid =
      ∑ j : Fin (2 * Rs), cn48Val (sGrid[j.1]'(hCert.hLenS.symm ▸ j.2)) *
        (n48Val (wGrid[j.1]'(hCert.hLenW.symm ▸ j.2)) : ℂ) := by
    rw [listDotC_eq_sum sGrid wGrid hLenEq]
    refine Finset.sum_nbij (fun j : Fin sGrid.length => ⟨j.1, hCert.hLenS ▸ j.2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
      (fun j _ => ⟨⟨j.1, hCert.hLenS.symm ▸ j.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
      (fun _ _ => rfl)
  have hWeightDiff : ‖listDotC sGrid wGrid - ∑ k ∈ stencilSet Rs u, sFn k * (gaussSinc σ (u - (k : ℝ)) : ℂ)‖ ≤
      hCert.epsWeight * (∑ j : Fin (2 * Rs), ‖cn48Val (sGrid[j.1]'(hCert.hLenS.symm ▸ j.2))‖) := by
    rw [hListDotFin, hExactDotEq, ← Finset.sum_sub_distrib]
    calc ‖∑ j : Fin (2 * Rs), (cn48Val (sGrid[j.1]'(hCert.hLenS.symm ▸ j.2)) *
            (n48Val (wGrid[j.1]'(hCert.hLenW.symm ▸ j.2)) : ℂ) -
            cn48Val (sGrid[j.1]'(hCert.hLenS.symm ▸ j.2)) * (gaussSinc σ (u - (stencilIdx Rs u j.1 : ℝ)) : ℂ))‖
        ≤ ∑ j : Fin (2 * Rs), ‖cn48Val (sGrid[j.1]'(hCert.hLenS.symm ▸ j.2)) *
            (((n48Val (wGrid[j.1]'(hCert.hLenW.symm ▸ j.2)) - gaussSinc σ (u - (stencilIdx Rs u j.1 : ℝ)) : ℝ) : ℂ))‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
          rw [Complex.ofReal_sub, mul_sub]
      _ ≤ ∑ j : Fin (2 * Rs), ‖cn48Val (sGrid[j.1]'(hCert.hLenS.symm ▸ j.2))‖ * hCert.epsWeight := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hCert.hWeightAcc j.1 j.2) (norm_nonneg _)
      _ = hCert.epsWeight * (∑ j : Fin (2 * Rs), ‖cn48Val (sGrid[j.1]'(hCert.hLenS.symm ▸ j.2))‖) := by
          rw [← Finset.sum_mul, mul_comm]
  have hsHatErr : ‖cn48Val sHat - centeredMainPoly ν t‖ ≤
      (4 * (Rs : ℝ)) / Q48R +
      hCert.epsWeight * (∑ j : Fin (2 * Rs), ‖cn48Val (sGrid[j.1]'(hCert.hLenS.symm ▸ j.2))‖) +
      hCert.epsGrid * (∑ k ∈ stencilSet Rs u, |gaussSinc σ (u - (k : ℝ))|) +
      2 * Real.sqrt (ν : ℝ) * (sincAliasErr σ g + sincTruncErr Rs σ) := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (cn48Val sHat) (listDotC sGrid wGrid) (centeredMainPoly ν t)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (listDotC sGrid wGrid)
      (∑ k ∈ stencilSet Rs u, sFn k * (gaussSinc σ (u - (k : ℝ)) : ℂ)) (centeredMainPoly ν t)
    linarith
  -- Step 3: Rotate & assemble all 5 error sources against `Zeta.hardyZ t`
  have hRotDiff : |2 * (cn48Val rot * cn48Val sHat).re - 2 * (expI φ * centeredMainPoly ν t).re| ≤
      2 * hCert.epsRot * ‖cn48Val sHat‖ + 2 * ‖cn48Val sHat - centeredMainPoly ν t‖ := by
    have hA : |(cn48Val rot * cn48Val sHat).re - (expI φ * cn48Val sHat).re| ≤
        hCert.epsRot * ‖cn48Val sHat‖ := by
      rw [← Complex.sub_re, ← sub_mul]
      exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hCert.hRotAcc (norm_nonneg _))
    have hB : |(expI φ * cn48Val sHat).re - (expI φ * centeredMainPoly ν t).re| ≤
        ‖cn48Val sHat - centeredMainPoly ν t‖ := by
      rw [← Complex.sub_re, ← mul_sub]
      exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_expI, one_mul])
    have hsp : 2 * (cn48Val rot * cn48Val sHat).re - 2 * (expI φ * centeredMainPoly ν t).re =
        2 * ((cn48Val rot * cn48Val sHat).re - (expI φ * centeredMainPoly ν t).re) := by ring
    rw [hsp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_sub_le (cn48Val rot * cn48Val sHat).re (expI φ * cn48Val sHat).re (expI φ * centeredMainPoly ν t).re
    linarith
  have hApproxErr : |hardyZApproximantRS₀ t - n48Val zVal| ≤
      2 * hCert.epsRot * ‖cn48Val sHat‖ + 2 * ‖cn48Val sHat - centeredMainPoly ν t‖ +
      hCert.epsCorr + 4 / Q48R := by
    rw [hardyZApproximantRS₀_eq_centered hCert.hFloor]
    have hsp : (2 * (expI φ * centeredMainPoly ν t).re + rsCorrTerm ν t) - n48Val zVal =
        -(n48Val zVal - (2 * (cn48Val rot * cn48Val sHat).re + n48Val corrTerm)) -
        (2 * (cn48Val rot * cn48Val sHat).re - 2 * (expI φ * centeredMainPoly ν t).re) -
        (n48Val corrTerm - rsCorrTerm ν t) := by ring
    rw [hsp]
    have hArithNeg : |-(n48Val zVal - (2 * (cn48Val rot * cn48Val sHat).re + n48Val corrTerm))| ≤ 4 / Q48R := by
      rw [abs_neg]; exact hArithErr
    refine ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hArithNeg hRotDiff)) hCert.hCorrAcc)).trans ?_
    linarith
  have hRSRem : |Zeta.hardyZ t - hardyZApproximantRS₀ t| ≤ hardyZErrorBoundRS₀ t :=
    abs_hardyZRemainderRS₀_le hCert.hT16
  have htri := abs_sub_le (Zeta.hardyZ t) (hardyZApproximantRS₀ t) (n48Val zVal)
  have hBud := hCert.hBudget
  dsimp only [SincErrorBudget.total] at hBud
  linarith

/-! ### 4. Sign Certification, Zero Existence, `T = 3.15 × 10¹⁰` Specializations & `OAIRHBridge` -/

private theorem sign_of_n48_sep {zReal : ℝ} {zVal errBound48 : Nat} {wantNeg : Bool}
    (herr : |zReal - n48Val zVal| ≤ (errBound48 : ℝ) / Q48R)
    (hcheck :
      let zNeg := Nat.blt zVal B48
      let zAbs := if zNeg then Nat.sub B48 zVal else Nat.sub zVal B48
      (Nat.blt errBound48 zAbs && (zNeg == wantNeg)) = true) :
    if wantNeg then zReal < 0 else 0 < zReal := by
  dsimp only at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
  rcases hcheck with ⟨hblt, hsign⟩
  have hlt : errBound48 < if Nat.blt zVal B48 then Nat.sub B48 zVal else Nat.sub zVal B48 :=
    Nat.blt_eq.mp hblt
  have hltR : (errBound48 : ℝ) / Q48R <
      ((if Nat.blt zVal B48 then Nat.sub B48 zVal else Nat.sub zVal B48 : Nat) : ℝ) / Q48R :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) Q48R_pos
  cases hw : wantNeg
  · simp only [Bool.false_eq_true, ite_false]
    have hnegF : Nat.blt zVal B48 = false := hsign.trans hw
    have hge : B48 ≤ zVal := Nat.le_of_not_lt fun h => by rw [Nat.blt_eq.mpr h] at hnegF; cases hnegF
    simp only [hnegF, Bool.false_eq_true, ite_false] at hltR
    have hval : ((Nat.sub zVal B48 : Nat) : ℝ) / Q48R = n48Val zVal := by
      unfold n48Val B48R; rw [nat_sub_eq, Nat.cast_sub hge]
    rw [hval] at hltR
    linarith [(abs_le.mp herr).1]
  · simp only [ite_true]
    have hnegT : Nat.blt zVal B48 = true := hsign.trans hw
    have hltB : zVal < B48 := Nat.blt_eq.mp hnegT
    simp only [hnegT, ite_true] at hltR
    have hval : ((Nat.sub B48 zVal : Nat) : ℝ) / Q48R = -n48Val zVal := by
      unfold n48Val B48R; rw [nat_sub_eq, Nat.cast_sub hltB.le]; ring
    rw [hval] at hltR
    linarith [(abs_le.mp herr).2]

/-- Soundness of a single `checkSincEndpoint48` evaluation: under `SincEndpointCert`
    (explicitly covering all 5 error sources and non-empty stencil length `2 R_s ≥ 4`),
    `checkSincEndpoint48 = true` certifies the strict sign of `Zeta.hardyZ (t₀ + u · h)`. -/
theorem checkSincEndpoint48_sound {ν Rs : ℕ} {σ h g t0 u : ℝ}
    {sGrid : List CN48} {wGrid : List Nat} {rot : CN48} {corrTerm errBound48 : Nat} {wantNeg : Bool}
    (hCert : SincEndpointCert ν Rs σ h g t0 u sGrid wGrid rot corrTerm errBound48)
    (hok : checkSincEndpoint48 sGrid wGrid rot corrTerm errBound48 wantNeg = true) :
    if wantNeg then Zeta.hardyZ (t0 + u * h) < 0 else 0 < Zeta.hardyZ (t0 + u * h) :=
  sign_of_n48_sep (checkSincEndpoint48_val_error hCert) hok

/-- Soundness of `checkSincBracket48` (sign change): certified opposite-sign integer sinc
    evaluations at `tLo = t₀ + uLo · h` and `tHi = t₀ + uHi · h` imply `hardyZ tLo * hardyZ tHi < 0`. -/
theorem checkSincBracket48_signChange {ν Rs : ℕ} {σ h g t0 uLo uHi : ℝ}
    {sGrid : List CN48} {wLo wHi : List Nat} {rotLo rotHi : CN48}
    {corrLo corrHi errBound48 : Nat} {initNeg : Bool}
    (hCertLo : SincEndpointCert ν Rs σ h g t0 uLo sGrid wLo rotLo corrLo errBound48)
    (hCertHi : SincEndpointCert ν Rs σ h g t0 uHi sGrid wHi rotHi corrHi errBound48)
    (hok : checkSincBracket48 sGrid wLo wHi rotLo rotHi corrLo corrHi errBound48 initNeg = true) :
    Zeta.hardyZ (t0 + uLo * h) * Zeta.hardyZ (t0 + uHi * h) < 0 := by
  unfold checkSincBracket48 at hok
  simp only [Bool.and_eq_true] at hok
  have h1 := checkSincEndpoint48_sound hCertLo hok.1
  have h2 := checkSincEndpoint48_sound hCertHi hok.2
  cases initNeg
  · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true] at h1 h2
    exact mul_neg_of_pos_of_neg h1 h2
  · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at h1 h2
    exact mul_neg_of_neg_of_pos h1 h2

/-- Soundness of `checkSincBracket48` (strict critical-line zero existence via IVT on `hardyZ`):
    concludes there exists `t ∈ (t₀ + uLo · h, t₀ + uHi · h)` with `riemannZeta (1/2 + I * t) = 0`. -/
theorem checkSincBracket48_zero {ν Rs : ℕ} {σ h g t0 uLo uHi : ℝ}
    {sGrid : List CN48} {wLo wHi : List Nat} {rotLo rotHi : CN48}
    {corrLo corrHi errBound48 : Nat} {initNeg : Bool}
    (hu : uLo ≤ uHi)
    (hCertLo : SincEndpointCert ν Rs σ h g t0 uLo sGrid wLo rotLo corrLo errBound48)
    (hCertHi : SincEndpointCert ν Rs σ h g t0 uHi sGrid wHi rotHi corrHi errBound48)
    (hok : checkSincBracket48 sGrid wLo wHi rotLo rotHi corrLo corrHi errBound48 initNeg = true) :
    ∃ t : ℝ, t0 + uLo * h < t ∧ t < t0 + uHi * h ∧
      riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  have hopp := checkSincBracket48_signChange hCertLo hCertHi hok
  have ha0 : 0 ≤ t0 + uLo * h := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 := (le_div_iff₀ h2pi).mp hCertLo.hT16
    linarith
  have hab : t0 + uLo * h ≤ t0 + uHi * h := by
    have := mul_le_mul_of_nonneg_right hu hCertLo.hh.le
    linarith
  have hcont : ContinuousOn Zeta.hardyZ (Set.Icc (t0 + uLo * h) (t0 + uHi * h)) :=
    continuousOn_hardyZ.mono fun t ht => ha0.trans ht.1
  obtain ⟨t, ht, hzero⟩ : ∃ t ∈ Set.Icc (t0 + uLo * h) (t0 + uHi * h), Zeta.hardyZ t = 0 := by
    rcases mul_neg_iff.mp hopp with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact intermediate_value_Icc' hab hcont ⟨hn.le, hp.le⟩
    · exact intermediate_value_Icc hab hcont ⟨hn.le, hp.le⟩
  have hne := ne_of_lt hopp
  exact ⟨t, lt_of_le_of_ne ht.1 (fun heq => left_ne_zero_of_mul hne (heq ▸ hzero)),
    lt_of_le_of_ne ht.2 (fun heq => right_ne_zero_of_mul hne (heq ▸ hzero)),
    (hardyZ_eq_zero_iff_riemannZeta (ha0.trans ht.1)).mp hzero⟩

/-- Helper turning a strict upper bound `truncCap` on `2 * √ν * (sincAliasErr σ g + sincTruncErr Rs σ)`
    plus the remaining 4 error sources into `SincEndpointCert.hBudget`. -/
theorem budget_of_truncCap {ν Rs : ℕ} {σ g u : ℝ} {sGrid : List CN48} {wGrid : List Nat}
    {epsGrid epsWeight epsRot epsCorr truncCap rsBound : ℝ} {errBound48 : Nat}
    (hLenS : sGrid.length = 2 * Rs)
    (hTrunc : 2 * Real.sqrt (ν : ℝ) * (sincAliasErr σ g + sincTruncErr Rs σ) < truncCap)
    (hRem :
      2 * epsGrid * (∑ k ∈ stencilSet Rs u, |gaussSinc σ (u - (k : ℝ))|) +
      (2 * (epsWeight * (∑ j : Fin (2 * Rs), ‖cn48Val (sGrid[j.1]'(hLenS.symm ▸ j.2))‖) +
           (4 * (Rs : ℝ)) / Q48R) + 4 / Q48R) +
      2 * truncCap +
      2 * epsRot * ‖cn48Val (evalSincSum48 sGrid wGrid)‖ +
      (epsCorr + rsBound) ≤ (errBound48 : ℝ) / Q48R) :
    (SincErrorBudget.mk
      (2 * epsGrid * (∑ k ∈ stencilSet Rs u, |gaussSinc σ (u - (k : ℝ))|))
      (2 * (epsWeight * (∑ j : Fin (2 * Rs), ‖cn48Val (sGrid[j.1]'(hLenS.symm ▸ j.2))‖) +
           (4 * (Rs : ℝ)) / Q48R) + 4 / Q48R)
      (2 * (2 * Real.sqrt (ν : ℝ) * (sincAliasErr σ g + sincTruncErr Rs σ)))
      (2 * epsRot * ‖cn48Val (evalSincSum48 sGrid wGrid)‖)
      (epsCorr + rsBound)).total ≤ (errBound48 : ℝ) / Q48R := by
  dsimp only [SincErrorBudget.total]; linarith

/-- **Concrete `T = 3.15 × 10¹⁰` (`ν = 70,805`) 26-Point Tier-1 Sinc Bracket Theorem**:
    plugs `OSFFTSincNarrow.sinc_budget_3e10_26pt_lt` (`< 111 / 10^7`) directly into the truncation
    component (`2 * 111 / 10^7`) alongside all 4 remaining error sources! -/
theorem checkSincBracket48_zero_3e10_26pt {h t0 uLo uHi : ℝ}
    {sGrid : List CN48} {wLo wHi : List Nat} {rotLo rotHi : CN48}
    {corrLo corrHi errBound48 : Nat} {initNeg : Bool}
    (hu : uLo ≤ uHi)
    (hCertLo : SincEndpointCert 70805 13 (212 / 100) h (45 / 100) t0 uLo sGrid wLo rotLo corrLo errBound48)
    (hCertHi : SincEndpointCert 70805 13 (212 / 100) h (45 / 100) t0 uHi sGrid wHi rotHi corrHi errBound48)
    (hok : checkSincBracket48 sGrid wLo wHi rotLo rotHi corrLo corrHi errBound48 initNeg = true) :
    (2 * Real.sqrt (70805 : ℝ) *
      (sincAliasErr (212 / 100) (45 / 100) + sincTruncErr 13 (212 / 100)) < 111 / 10000000) ∧
    ∃ t : ℝ, t0 + uLo * h < t ∧ t < t0 + uHi * h ∧
      riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 :=
  ⟨sinc_budget_3e10_26pt_lt, checkSincBracket48_zero hu hCertLo hCertHi hok⟩

/-- **Concrete `T = 3.15 × 10¹⁰` (`ν = 70,805`) 32-Point Tier-2 Sinc Bracket Theorem**:
    plugs `OSFFTSincNarrow.sinc_budget_3e10_32pt_lt` (`< 10⁻⁷`) directly! -/
theorem checkSincBracket48_zero_3e10_32pt {h t0 uLo uHi : ℝ}
    {sGrid : List CN48} {wLo wHi : List Nat} {rotLo rotHi : CN48}
    {corrLo corrHi errBound48 : Nat} {initNeg : Bool}
    (hu : uLo ≤ uHi)
    (hCertLo : SincEndpointCert 70805 16 (236 / 100) h (45 / 100) t0 uLo sGrid wLo rotLo corrLo errBound48)
    (hCertHi : SincEndpointCert 70805 16 (236 / 100) h (45 / 100) t0 uHi sGrid wHi rotHi corrHi errBound48)
    (hok : checkSincBracket48 sGrid wLo wHi rotLo rotHi corrLo corrHi errBound48 initNeg = true) :
    (2 * Real.sqrt (70805 : ℝ) *
      (sincAliasErr (236 / 100) (45 / 100) + sincTruncErr 16 (236 / 100)) < 1 / 10000000) ∧
    ∃ t : ℝ, t0 + uLo * h < t ∧ t < t0 + uHi * h ∧
      riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 :=
  ⟨sinc_budget_3e10_32pt_lt, checkSincBracket48_zero hu hCertLo hCertHi hok⟩

/-- **Concrete `T = 3.15 × 10¹⁰` (`ν = 70,805`) 36-Point Tier-3 Sinc Bracket Theorem**:
    plugs `OSFFTSincNarrow.sinc_budget_3e10_36pt_lt` (`< 10⁻⁸`) directly! -/
theorem checkSincBracket48_zero_3e10_36pt {h t0 uLo uHi : ℝ}
    {sGrid : List CN48} {wLo wHi : List Nat} {rotLo rotHi : CN48}
    {corrLo corrHi errBound48 : Nat} {initNeg : Bool}
    (hu : uLo ≤ uHi)
    (hCertLo : SincEndpointCert 70805 18 (250 / 100) h (45 / 100) t0 uLo sGrid wLo rotLo corrLo errBound48)
    (hCertHi : SincEndpointCert 70805 18 (250 / 100) h (45 / 100) t0 uHi sGrid wHi rotHi corrHi errBound48)
    (hok : checkSincBracket48 sGrid wLo wHi rotLo rotHi corrLo corrHi errBound48 initNeg = true) :
    (2 * Real.sqrt (70805 : ℝ) *
      (sincAliasErr (250 / 100) (45 / 100) + sincTruncErr 18 (250 / 100)) < 1 / 100000000) ∧
    ∃ t : ℝ, t0 + uLo * h < t ∧ t < t0 + uHi * h ∧
      riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 :=
  ⟨sinc_budget_3e10_36pt_lt, checkSincBracket48_zero hu hCertLo hCertHi hok⟩

/-- Certified `Buthe.ZeroBox` containment from a single verified `checkSincBracket48` bracket
    aligned to rational endpoints `(pLo / den, pHi / den)`. -/
theorem zeroBox_of_checkSincBracket48 {ν Rs den pLo pHi : ℕ} {σ h g t0 uLo uHi : ℝ}
    {sGrid : List CN48} {wLo wHi : List Nat} {rotLo rotHi : CN48}
    {corrLo corrHi errBound48 : Nat} {initNeg : Bool}
    (hLoEq : t0 + uLo * h = (pLo : ℝ) / (den : ℝ))
    (hHiEq : t0 + uHi * h = (pHi : ℝ) / (den : ℝ))
    (hu : uLo ≤ uHi)
    (hCertLo : SincEndpointCert ν Rs σ h g t0 uLo sGrid wLo rotLo corrLo errBound48)
    (hCertHi : SincEndpointCert ν Rs σ h g t0 uHi sGrid wHi rotHi corrHi errBound48)
    (hok : checkSincBracket48 sGrid wLo wHi rotLo rotHi corrLo corrHi errBound48 initNeg = true) :
    ∃ z : ℂ, z.re = 1 / 2 ∧ riemannZeta z = 0 ∧ (wideBoxOfRat den (pLo, pHi)).contains z := by
  obtain ⟨t, ht1, ht2, hζ⟩ := checkSincBracket48_zero hu hCertLo hCertHi hok
  rw [hLoEq] at ht1; rw [hHiEq] at ht2
  refine ⟨1 / 2 + Complex.I * (t : ℂ), by simp, hζ, ?_⟩
  unfold Buthe.ZeroBox.contains wideBoxOfRat
  simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im, zero_div, Complex.mul_im,
    Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im, Complex.ofReal_re, one_mul, zero_add,
    Rat.cast_div, Rat.cast_natCast]
  exact ⟨ht1.le, ht2.le⟩

/-- End-to-end lifting from per-bracket certified `checkSincBracket48` proofs to
    `ValidWideZeroList lo hi (brackets.map (wideBoxOfRat den))` AND unconditional critical-line
    tail certification `Buthe.CriticalLineOn hi tailHeight` via `OAIRHBridge`! -/
theorem validWideZeroList_and_OAI_RH_of_checkSincBracket48 {lo hi tailHeight den : ℕ}
    {brackets : List (Nat × Nat)}
    (hden : 0 < den)
    (hGeom : checkOneShotGeomAux (lo * den) (hi * den) brackets = true)
    (hBrackets : ∀ p ∈ brackets,
      ∃ (ν Rs : ℕ) (σ h g t0 uLo uHi : ℝ)
        (sGrid : List CN48) (wLo wHi : List Nat) (rotLo rotHi : CN48)
        (corrLo corrHi errBound48 : Nat) (initNeg : Bool),
        t0 + uLo * h = (p.1 : ℝ) / (den : ℝ) ∧
        t0 + uHi * h = (p.2 : ℝ) / (den : ℝ) ∧
        uLo ≤ uHi ∧
        Nonempty (SincEndpointCert ν Rs σ h g t0 uLo sGrid wLo rotLo corrLo errBound48) ∧
        Nonempty (SincEndpointCert ν Rs σ h g t0 uHi sGrid wHi rotHi corrHi errBound48) ∧
        checkSincBracket48 sGrid wLo wHi rotLo rotHi corrLo corrHi errBound48 initNeg = true)
    (hCount : Buthe.StageTwo.ZetaWindow.count (lo : ℝ) (hi : ℝ) ≤ brackets.length) :
    Buthe.Opt.Stage3ExplicitFormula.ValidWideZeroList lo hi (brackets.map (wideBoxOfRat den)) ∧
    Buthe.CriticalLineOn hi tailHeight := by
  refine ⟨validWideZeroList_of_sincNarrow hden hGeom (fun p hp => ?_) hCount,
    criticalLineOn_of_OAI_RH hi tailHeight⟩
  obtain ⟨ν, Rs, σ, h, g, t0, uLo, uHi, sGrid, wLo, wHi, rotLo, rotHi,
    corrLo, corrHi, errBound48, initNeg, hLoEq, hHiEq, hu, ⟨hCertLo⟩, ⟨hCertHi⟩, hok⟩ := hBrackets p hp
  obtain ⟨t, ht1, ht2, hζ⟩ := checkSincBracket48_zero hu hCertLo hCertHi hok
  exact ⟨t, hLoEq ▸ ht1, hHiEq ▸ ht2, hζ⟩

end Buthe.Opt.OSFFTSincBridge
