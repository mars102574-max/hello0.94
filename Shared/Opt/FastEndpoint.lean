import Opt.F128
import Buthe.StageTwo.EMTail
import Buthe.StageTwo.HighEndpoint
import Buthe.StageTwo.BatchReplay

namespace Buthe.StageTwo.Opt

open Complex Finset Native Enclosure HighEndpoint ZetaWindow

/-! # Zero-`ℚ`, Zero-AST Reflected 128-bit Endpoint Engine

Eliminates all four major bottlenecks of v4 `packed-em`:
1. Replaces `mkCpowNegSNamed` binary-splitting ASTs with pre-frozen `logN / invSqrtN` + `cosSin128` / `deltaRotate128`.
2. Replaces per-endpoint `termTable 0 W` + 48-term `Fx.cosSin` + binary-split `log`/`arctan` with band-relative `log1p128` + `arctanSmall128` + paired-endpoint `deltaRotate128`.
3. Replaces 96th-power exact `ℚ` `EMTail` with 128-bit shift fixed-point arithmetic using precomputed `B_{2k}/(2k)!`.
4. Replaces exact `ℚ` `marginOK` with one 128-bit integer inequality using band-level error constants.
-/

/-! ### 1. Global Precomputed 128-bit Bernoulli Table `B_{2k} / (2k)!` (`k = 1..48`) -/

def BernGood128 (k : Nat) : List F128 → Prop
  | [] => True
  | b :: bs => b.Encloses ((bernoulli (2 * k) : ℝ) * (6 : ℝ) ^ (2 * k - 1) / ((2 * k).factorial : ℝ)) ∧ BernGood128 (k + 1) bs

theorem bernGood128_take {k : Nat} {bs : List F128} (h : BernGood128 k bs) (n : Nat) :
    BernGood128 k (bs.take n) := by
  induction n generalizing k bs with
  | zero => trivial
  | succ n ih =>
    cases bs with
    | nil => trivial
    | cons b bs => exact ⟨h.1, ih h.2⟩

private def buildBern128 (k : Nat) : List EMTail.Entry → Option (List F128)
  | [] => some []
  | e :: es =>
    if Nat.ble 1 e.den then do
      let rest ← buildBern128 (k + 1) es
      return F128.ofRat e.neg (e.num * 6 ^ (2 * k - 1)) (e.den * (2 * k).factorial) :: rest
    else none

private theorem buildBern128_good : ∀ (k : Nat) (es : List EMTail.Entry) (out : List F128),
    EMTail.GoodFrom k es → buildBern128 k es = some out → BernGood128 k out
  | _, [], out, _, h => by
    simp only [buildBern128, Option.some.injEq] at h
    subst out; trivial
  | k, e :: es, out, ⟨he, hrest⟩, h => by
    unfold buildBern128 at h
    split at h
    · rename_i hden
      obtain ⟨rest, hr, rfl⟩ := by
        simpa only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] using h
      refine ⟨?_, buildBern128_good (k + 1) es rest hrest hr⟩
      have hdpos : 0 < e.den := Nat.le_of_ble_eq_true hden
      have hfpos : 0 < (2 * k).factorial := Nat.factorial_pos (2 * k)
      have hrat := F128.ofRat_encloses (Nat.mul_pos hdpos hfpos) e.neg (a := e.num * 6 ^ (2 * k - 1))
      convert hrat using 1
      rw [he]
      cases e.neg <;> simp only [sfrac, ite_true, ite_false, one_mul, neg_one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] <;> ring
    · cases h

open Lean Meta Elab Term in
elab "bern_table128%" : term => do
  let some bs := buildBern128 1 EMTail.table | throwError "failed to build bernTable128"
  let f128 (v : F128) : Expr := mkApp2 (mkConst ``F128.mk) (toExpr v.c) (mkNatLit v.r)
  mkListLit (mkConst ``F128) (bs.map f128)

def bernTable128 : List F128 := bern_table128%

theorem bernTable128_good : BernGood128 1 bernTable128 :=
  buildBern128_good 1 EMTail.table bernTable128 EMTail.table_good (by with_unfolding_all rfl)

theorem bernTable128_length : bernTable128.length = 48 := by decide

/-! ### 2. 128-bit Fixed-Point Euler–Maclaurin Tail `EMTail.analytic` -/

private noncomputable def rising (s : ℂ) (N n : Nat) : ℂ :=
  (ascPochhammer ℂ n).eval s * (((6 * N : Nat) : ℂ) ^ n)⁻¹

private theorem rising_next (s : ℂ) (N n : Nat) :
    rising s N (n + 1) = rising s N n * ((s + n) * ((6 * N : Nat) : ℂ)⁻¹) := by
  simp only [rising, ascPochhammer_succ_eval, pow_succ, mul_inv_rev]
  ring

private noncomputable def emTerm (s : ℂ) (N k : Nat) : ℂ :=
  ((bernoulli (2 * k) : ℝ) * (6 : ℝ) ^ (2 * k - 1) / ((2 * k).factorial : ℝ) : ℂ) * rising s N (2 * k - 1)

private theorem emTerm_eq (s : ℂ) (N k : Nat) :
    emTerm s N k = ((bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) : ℂ) *
      (ascPochhammer ℂ (2 * k - 1)).eval s * ((N : ℂ) ^ (2 * k - 1))⁻¹ := by
  simp only [emTerm, rising, Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_inv_rev]
  push_cast
  have h6 : (6 : ℂ) ^ (2 * k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h6]

private noncomputable def emPartialSum (s : ℂ) (N m : Nat) : ℂ :=
  ∑ k ∈ Finset.Icc 1 m, emTerm s N k

/-- Carry `p ≈ (s)_{2k-1}/(6N)^{2k-1}` and running real part `reFac ≈ (1/2 + (2k-1))/(6N)`.
    Because `t/(6N) < 1/2` and `|B_{2k} 6^{2k-1}/(2k)!| ∈ [0.02, 1]`, EVERY term stays O(1)→0
    with ZERO underflow/cancellation across all `k = 1..48`! -/
private def emSumAux (inv6N tInv6N : F128) : Nat → F128 → C128 → List F128 → C128
  | _, _, _, [] => C128.zero
  | k, reFac, p, b :: bs =>
    let term := p.mulReal b
    match bs with
    | [] => term
    | _ :: _ =>
      let p1 := p.mul (reFac, tInv6N)
      let reFac1 := reFac.add inv6N
      let p2 := p1.mul (reFac1, tInv6N)
      let reFac2 := reFac1.add inv6N
      term.add (emSumAux inv6N tInv6N (k + 1) reFac2 p2 bs)

private theorem emSumAux_encloses {N : Nat} {t : ℝ} {inv6N tInv6N : F128}
    (hInv6N : inv6N.Encloses (((6 * N : Nat) : ℝ)⁻¹))
    (hTInv6N : tInv6N.Encloses (t * ((6 * N : Nat) : ℝ)⁻¹)) :
    ∀ (k : Nat) (reFac : F128) (p : C128) (bs : List F128),
      0 < k →
      BernGood128 k bs →
      reFac.Encloses ((1 / 2 + ((2 * k - 1 : Nat) : ℝ)) * ((6 * N : Nat) : ℝ)⁻¹) →
      p.Encloses (rising (1 / 2 + I * (t : ℂ)) N (2 * k - 1)) →
      (emSumAux inv6N tInv6N k reFac p bs).Encloses
        (∑ j ∈ Finset.Icc k (k - 1 + bs.length), emTerm (1 / 2 + I * (t : ℂ)) N j)
  | k, _, _, [], _, _, _, _ => by
    simp only [emSumAux, List.length_nil, Nat.add_zero]
    have hempty : Finset.Icc k (k - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    exact C128.zero_encloses
  | k, reFac, p, [b], hk, ⟨hb, _⟩, _, hp => by
    simp only [emSumAux, List.length_singleton, show k - 1 + 1 = k by omega, Finset.Icc_self,
      Finset.sum_singleton]
    have hmul := C128.mulReal_encloses hp hb
    convert hmul using 1
    simp only [emTerm]
    push_cast; ring
  | k, reFac, p, b :: b' :: bs, hk, ⟨hb, hrest⟩, hre, hp => by
    have hdef : emSumAux inv6N tInv6N k reFac p (b :: b' :: bs) =
        (p.mulReal b).add
          (emSumAux inv6N tInv6N (k + 1) ((reFac.add inv6N).add inv6N)
            ((p.mul (reFac, tInv6N)).mul (reFac.add inv6N, tInv6N)) (b' :: bs)) := rfl
    rw [hdef]
    let s : ℂ := 1 / 2 + I * (t : ℂ)
    have hf1 : C128.Encloses (reFac, tInv6N) ((s + ((2 * k - 1 : Nat) : ℂ)) * ((6 * N : Nat) : ℂ)⁻¹) := by
      constructor
      · convert hre using 1
        simp [s, Complex.mul_re, Complex.add_re, Complex.add_im]
      · convert hTInv6N using 1
        simp [s, Complex.mul_im, Complex.add_re, Complex.add_im]
    have hp1 : (p.mul (reFac, tInv6N)).Encloses (rising s N (2 * k)) := by
      have h := C128.mul_encloses hp hf1
      convert h using 1
      have h2k : 2 * k = (2 * k - 1) + 1 := by omega
      conv_lhs => rw [h2k, rising_next]
    have hre1 : (reFac.add inv6N).Encloses ((1 / 2 + ((2 * k : Nat) : ℝ)) * ((6 * N : Nat) : ℝ)⁻¹) := by
      have h := F128.add_encloses hre hInv6N
      convert h using 1
      rw [show (2 * k : Nat) = (2 * k - 1) + 1 by omega]
      push_cast; ring
    have hf2 : C128.Encloses (reFac.add inv6N, tInv6N) ((s + ((2 * k : Nat) : ℂ)) * ((6 * N : Nat) : ℂ)⁻¹) := by
      constructor
      · convert hre1 using 1
        simp [s, Complex.mul_re, Complex.add_re, Complex.add_im]
      · convert hTInv6N using 1
        simp [s, Complex.mul_im, Complex.add_re, Complex.add_im]
    have hp2 : ((p.mul (reFac, tInv6N)).mul (reFac.add inv6N, tInv6N)).Encloses
        (rising s N (2 * (k + 1) - 1)) := by
      have h := C128.mul_encloses hp1 hf2
      convert h using 1
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, rising_next]
    have hre2 : ((reFac.add inv6N).add inv6N).Encloses
        ((1 / 2 + ((2 * (k + 1) - 1 : Nat) : ℝ)) * ((6 * N : Nat) : ℝ)⁻¹) := by
      have h := F128.add_encloses hre1 hInv6N
      convert h using 1
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      push_cast; ring
    have htail := emSumAux_encloses hInv6N hTInv6N (k + 1) _ _ (b' :: bs) (by omega) hrest hre2 hp2
    have hterm : (p.mulReal b).Encloses (emTerm s N k) := by
      have h := C128.mulReal_encloses hp hb
      convert h using 1
      simp only [emTerm, s]
      push_cast; ring
    have hsum := C128.add_encloses hterm htail
    convert hsum using 1
    have hsplit : Finset.Icc k (k - 1 + (b :: b' :: bs).length) =
        insert k (Finset.Icc (k + 1) (k + 1 - 1 + (b' :: bs).length)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, List.length_cons]; omega
    rw [hsplit, Finset.sum_insert (by simp)]

/-- Compute `N / (s - 1) + 1/2 + ∑_{k=1}^{M} B_{2k}/(2k)! * (s)_{2k-1}/N^{2k-1}` in `C128`. -/
def emTail128 (N : Nat) (invN t : F128) (bs : List F128) : Option C128 := do
  -- `s - 1 = -1/2 + it`, so `N / (s - 1) = (-N/2 - i N t) / (1/4 + t^2)`
  let denom := (F128.ofRat false 1 4).add (t.mul t)
  let invD ← denom.inv
  let nF := F128.ofInt N
  let quotRe := ((nF.divPow2 1).mul invD).neg
  let quotIm := ((nF.mul t).mul invD).neg
  let half := F128.ofInt 1 |>.divPow2 1
  let base : C128 := (quotRe.add half, quotIm)
  let inv6N := invN.divNat 6
  let halfInv6N := inv6N.divPow2 1
  let tInv6N := t.mul inv6N
  let p1 : C128 := (halfInv6N, tInv6N)
  let reFac1 := halfInv6N.add inv6N
  return base.add (emSumAux inv6N tInv6N 1 reFac1 p1 bs)

theorem emTail128_encloses {N : Nat} (hN : 0 < N) {invN t : F128} {tR : ℝ} {bs : List F128}
    {out : C128} (hInvN : invN.Encloses ((N : ℝ)⁻¹)) (ht : t.Encloses tR)
    (hbs : BernGood128 1 bs) (h : emTail128 N invN t bs = some out) :
    out.Encloses (EMTail.analytic (1 / 2 + I * (tR : ℂ)) N bs.length) := by
  obtain ⟨invD, hInvD, rfl⟩ := by
    simpa only [emTail128, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] using h
  let s : ℂ := 1 / 2 + I * (tR : ℂ)
  have hD : ((F128.ofRat false 1 4).add (t.mul t)).Encloses (1 / 4 + tR ^ 2) := by
    have hq : sfrac false 1 4 = (1 / 4 : ℝ) := by norm_num [sfrac]
    rw [← hq, sq]
    exact F128.add_encloses (F128.ofRat_encloses (by decide) false) (F128.mul_encloses ht ht)
  have hInvDE : invD.Encloses (1 / 4 + tR ^ 2)⁻¹ := F128.inv_encloses hD hInvD
  have hDpos : (0 : ℝ) < 1 / 4 + tR ^ 2 := by positivity
  have hQuot : C128.Encloses ((((F128.ofInt N).divPow2 1).mul invD).neg,
      (((F128.ofInt N).mul t).mul invD).neg) ((N : ℂ) / (s - 1)) := by
    have hsm1 : s - 1 = ((-1 / 2 : ℝ) : ℂ) + I * (tR : ℂ) := by
      apply Complex.ext <;> simp [s] <;> ring
    have hnormSq : Complex.normSq (s - 1) = 1 / 4 + tR ^ 2 := by
      rw [hsm1, Complex.normSq_apply]; simp; ring
    have hdiv : (N : ℂ) / (s - 1) =
        ⟨-(N : ℝ) / 2 * (1 / 4 + tR ^ 2)⁻¹, -(N : ℝ) * tR * (1 / 4 + tR ^ 2)⁻¹⟩ := by
      have hsne : s - 1 ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp [s] at this; norm_num at this
      rw [div_eq_iff hsne]
      apply Complex.ext <;> (simp [s]; field_simp [hDpos.ne']; ring)
    rw [hdiv]
    constructor
    · have h1 := F128.neg_encloses (F128.mul_encloses
        (F128.divPow2_encloses 1 (F128.ofInt_encloses N)) hInvDE)
      convert h1 using 1; norm_num; ring
    · have h1 := F128.neg_encloses (F128.mul_encloses
        (F128.mul_encloses (F128.ofInt_encloses N) ht) hInvDE)
      convert h1 using 1; push_cast; ring
  have hHalf : C128.Encloses ((F128.ofInt 1).divPow2 1, F128.zero) (1 / 2 : ℂ) := by
    constructor
    · convert F128.divPow2_encloses 1 (F128.ofInt_encloses 1) using 1; norm_num
    · simpa using F128.zero_encloses
  have hBase : C128.Encloses ((((F128.ofInt N).divPow2 1).mul invD).neg.add ((F128.ofInt 1).divPow2 1),
      (((F128.ofInt N).mul t).mul invD).neg) ((N : ℂ) / (s - 1) + 1 / 2) := by
    have h := C128.add_encloses hQuot hHalf
    simpa only [C128.add, F128.add, F128.zero, add_zero] using h
  have hInv6N : (invN.divNat 6).Encloses (((6 * N : Nat) : ℝ)⁻¹) := by
    convert F128.divNat_encloses (by decide : 0 < 6) hInvN using 1
    push_cast; ring
  have hHalfInv6N : ((invN.divNat 6).divPow2 1).Encloses ((1 / 2 : ℝ) * ((6 * N : Nat) : ℝ)⁻¹) := by
    convert F128.divPow2_encloses 1 hInv6N using 1; norm_num; ring
  have hTInv6N : (t.mul (invN.divNat 6)).Encloses (tR * ((6 * N : Nat) : ℝ)⁻¹) := F128.mul_encloses ht hInv6N
  have hP1 : C128.Encloses ((invN.divNat 6).divPow2 1, t.mul (invN.divNat 6)) (rising s N 1) := by
    constructor
    · convert hHalfInv6N using 1
      simp [rising, ascPochhammer_one, s, Complex.mul_re]
    · convert hTInv6N using 1
      simp [rising, ascPochhammer_one, s, Complex.mul_im]
  have hReFac1 : (((invN.divNat 6).divPow2 1).add (invN.divNat 6)).Encloses ((1 / 2 + ((1 : Nat) : ℝ)) * ((6 * N : Nat) : ℝ)⁻¹) := by
    convert F128.add_encloses hHalfInv6N hInv6N using 1; push_cast; ring
  have hSum := emSumAux_encloses hInv6N hTInv6N 1 _ _ bs (by omega) hbs hReFac1 hP1
  simp only [Nat.sub_self, zero_add] at hSum
  have hAll := C128.add_encloses hBase hSum
  convert hAll using 1
  simp only [EMTail.analytic, emTerm_eq, s]

/-! ### 3. Band-Relative Fast `theta128` and Paired-Endpoint Rotation -/

/-- `|arctan a - arctan b| ≤ |a - b|` (1-Lipschitz), used to reuse `arctan(1/(2t_l))` at `t_r`. -/
theorem abs_arctan_sub_le (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have hderiv : ∀ x : ℝ, ‖1 / (1 + x ^ 2)‖ ≤ (1 : ℝ) := fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (1 + x ^ 2)), one_div]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.arctan) (f' := fun x => 1 / (1 + x ^ 2)) (s := Set.univ)
    (fun x _ => (Real.hasDerivAt_arctan x).hasDerivWithinAt)
    (fun x _ => hderiv x) convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using h

/-- Adaptive `log(1 + x)` helper (avoids nested `match` blowup in proofs). -/
def log1pAdapt (x : F128) : Option F128 :=
  match log1p128 64 22 x with
  | some v => some v
  | none =>
    match log1p128 8 44 x with
    | some v => some v
    | none => log1p128 2 132 x

theorem log1pAdapt_encloses {x v : F128} {xR : ℝ} (hx : x.Encloses xR)
    (h : log1pAdapt x = some v) : v.Encloses (Real.log (1 + xR)) := by
  unfold log1pAdapt at h
  split at h
  · rename_i w hw; cases h; exact log1p128_encloses hx hw
  · split at h
    · rename_i w hw; cases h; exact log1p128_encloses hx hw
    · exact log1p128_encloses hx h

def log1pTiny (x : F128) : Option F128 :=
  match log1p128 (2 ^ 48) 2 x with
  | some v => some v
  | none => log1p128 64 22 x

theorem log1pTiny_encloses {x v : F128} {xR : ℝ} (hx : x.Encloses xR)
    (h : log1pTiny x = some v) : v.Encloses (Real.log (1 + xR)) := by
  unfold log1pTiny at h
  split at h
  · rename_i w hw; cases h; exact log1p128_encloses hx hw
  · exact log1p128_encloses hx h

def arctanAdapt (x : F128) : Option F128 :=
  match arctanSmall128 1000 7 x with
  | some v => some v
  | none =>
    match arctanSmall128 100 20 x with
    | some v => some v
    | none => arctanSmall128 4 64 x

theorem arctanAdapt_encloses {x v : F128} {xR : ℝ} (hx : x.Encloses xR)
    (h : arctanAdapt x = some v) : v.Encloses (Real.arctan xR) := by
  unfold arctanAdapt at h
  split at h
  · rename_i w hw; cases h; exact arctanSmall128_encloses (by decide) hx hw
  · split at h
    · rename_i w hw; cases h; exact arctanSmall128_encloses (by decide) hx hw
    · exact arctanSmall128_encloses (by decide) hx h

def deltaOrFull (csL : F128 × F128) (delta full : F128) : Option (F128 × F128) :=
  match deltaRotate128 csL delta with
  | some v => some v
  | none => cosSin128 full

theorem deltaOrFull_encloses {csL res : F128 × F128} {delta full : F128} {a d : ℝ}
    (hcs : csL.1.Encloses (Real.cos a) ∧ csL.2.Encloses (Real.sin a))
    (hd : delta.Encloses d) (hfull : full.Encloses (a + d))
    (h : deltaOrFull csL delta full = some res) :
    res.1.Encloses (Real.cos (a + d)) ∧ res.2.Encloses (Real.sin (a + d)) := by
  unfold deltaOrFull at h
  split at h
  · rename_i v hv; cases h; exact deltaRotate128_encloses hcs hd hv
  · exact cosSin128_encloses hfull h

/-- Band-level precomputed constants shared across all endpoints in a band. -/
structure TailCtx where
  N : Nat
  M : Nat
  invN : F128
  logN : F128
  invSqrtN : F128
  u0 : F128
  invU0 : F128
  logU0 : F128
  tMin : Nat
  tMax : Nat
  phaseCoeff : Nat
  emRem : Nat
  deriving Repr

structure TailCtx.Valid (ctx : TailCtx) : Prop where
  hN : 1 ≤ ctx.N
  hM : ctx.M ≤ 48
  hMin : 1 ≤ ctx.tMin
  hRange : ctx.tMin ≤ ctx.tMax
  hInvN : ctx.invN.Encloses ((ctx.N : ℝ)⁻¹)
  hLogN : ctx.logN.Encloses (Real.log ctx.N)
  hInvSqrtN : ctx.invSqrtN.Encloses ((Real.sqrt ctx.N)⁻¹)
  hAnchor : ∃ u0Val : ℝ, 0 < u0Val ∧ ctx.u0.Encloses u0Val ∧
    ctx.invU0.Encloses u0Val⁻¹ ∧ ctx.logU0.Encloses (Real.log u0Val)
  hPhase : 12 / (ctx.tMin : ℝ) ^ 4 ≤ (ctx.phaseCoeff : ℝ) / (Q : Nat)
  hRem :
    let B : Nat := ctx.tMax + 2 * ctx.M + 3
    (B : ℝ) / (1 / 2 + (2 * ctx.M + 1 : Nat)) *
      (4 / (6 : ℝ) ^ (2 * ctx.M + 2) * (B : ℝ) ^ (2 * ctx.M + 1) *
        ((ctx.N : ℝ) ^ (2 * ctx.M + 1))⁻¹) ≤ (ctx.emRem : ℝ) / (Q : Nat)

/-- Evaluate `log(1/16 + t^2/4)` relative to `ctx.u0`, and `arctan(1/(2t))`, returning `(u, invU, logU, inv2t, θ)`. -/
def thetaParts128 (ctx : TailCtx) (t : F128) : Option (F128 × F128 × F128 × F128 × F128) := do
  let t2 := t.divPow2 1
  let t4 := t.divPow2 2
  let u := (F128.ofRat false 1 16).add (t2.mul t2)
  let x := (u.sub ctx.u0).mul ctx.invU0
  let logRel ← log1pAdapt x
  let logU := ctx.logU0.add logRel
  let inv2t ← (t.smul 2).inv
  let atanY ← arctanAdapt inv2t
  let invU ← u.inv
  let invU3 := (invU.mul invU).mul invU
  let t2Cube := (t2.mul t2).mul t2
  let corr1 := (t2.mul invU).divNat 12
  let corr2 := ((((t2.smul 3).divPow2 4).sub t2Cube).mul invU3).divNat 360
  let θ := ((((t4.mul logU).sub ((halfPiF.sub atanY).divPow2 2)).sub t2).sub (t2.mul logPiF)).sub corr1 |>.add corr2
  return (u, invU, logU, inv2t, θ)

/-- Fast right-endpoint `θ(t_r)` reusing `(u_l, invU_l, logU_l, inv2t_l, atanY_l)`!
    Only 2-term `log1p128` and 1-Lipschitz `arctan` reuse! -/
def thetaRight128 (_tl tr ul invUl logUl inv2tl atanYl : F128) : Option F128 := do
  let t2 := tr.divPow2 1
  let t4 := tr.divPow2 2
  let ur := (F128.ofRat false 1 16).add (t2.mul t2)
  let dx := (ur.sub ul).mul invUl
  let dlog ← log1pTiny dx
  let logUr := logUl.add dlog
  let inv2tr ← (tr.smul 2).inv
  let atanYr := atanYl.addRad (inv2tr.sub inv2tl).absBound
  let invUr ← ur.inv
  let invUr3 := (invUr.mul invUr).mul invUr
  let t2Cube := (t2.mul t2).mul t2
  let corr1 := (t2.mul invUr).divNat 12
  let corr2 := ((((t2.smul 3).divPow2 4).sub t2Cube).mul invUr3).divNat 360
  return ((((t4.mul logUr).sub ((halfPiF.sub atanYr).divPow2 2)).sub t2).sub (t2.mul logPiF)).sub corr1 |>.add corr2

theorem theta_formula_encloses {tR : ℝ} (htPos : 0 < tR)
    {t logU atanY invU : F128}
    (ht : t.Encloses tR)
    (hLogU : logU.Encloses (Real.log (1 / 16 + tR ^ 2 / 4)))
    (hAtan : atanY.Encloses (Real.arctan (1 / (2 * tR))))
    (hInvU : invU.Encloses ((1 / 16 + tR ^ 2 / 4)⁻¹)) :
    let t2 := t.divPow2 1
    let t4 := t.divPow2 2
    let invU3 := (invU.mul invU).mul invU
    let t2Cube := (t2.mul t2).mul t2
    let corr1 := (t2.mul invU).divNat 12
    let corr2 := ((((t2.smul 3).divPow2 4).sub t2Cube).mul invU3).divNat 360
    ((((((t4.mul logU).sub ((halfPiF.sub atanY).divPow2 2)).sub t2).sub (t2.mul logPiF)).sub corr1).add corr2).Encloses
      (riemannSiegelThetaApproximant 2 0 tR) := by
  dsimp only
  rw [BSN.riemannSiegelThetaApproximant_two_zero htPos]
  have huPos : (0 : ℝ) < 1 / 16 + tR ^ 2 / 4 := by positivity
  have ht2 : (t.divPow2 1).Encloses (tR / 2) := by
    simpa [pow_one] using F128.divPow2_encloses 1 ht
  have ht4 : (t.divPow2 2).Encloses (tR / 4) := by
    convert F128.divPow2_encloses 2 ht using 1
  have h1 : ((t.divPow2 2).mul logU).Encloses (tR / 4 * Real.log (1 / 16 + tR ^ 2 / 4)) :=
    F128.mul_encloses ht4 hLogU
  have h2 : ((halfPiF.sub atanY).divPow2 2).Encloses (1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * tR)))) := by
    convert F128.divPow2_encloses 2 (F128.sub_encloses halfPiF_encloses hAtan) using 1
    norm_num; ring
  have h3 : ((t.divPow2 1).mul logPiF).Encloses (tR / 2 * Real.log Real.pi) :=
    F128.mul_encloses ht2 logPiF_encloses
  have hc1 : (((t.divPow2 1).mul invU).divNat 12).Encloses ((tR / 2) / (12 * (1 / 16 + tR ^ 2 / 4))) := by
    convert F128.divNat_encloses (by decide : 0 < 12) (F128.mul_encloses ht2 hInvU) using 1
    push_cast; field_simp [huPos.ne']
  have hInvU3 : ((invU.mul invU).mul invU).Encloses (((1 / 16 + tR ^ 2 / 4) ^ 3)⁻¹) := by
    convert F128.mul_encloses (F128.mul_encloses hInvU hInvU) hInvU using 1
    field_simp [huPos.ne']
  have ht2Cube : (((t.divPow2 1).mul (t.divPow2 1)).mul (t.divPow2 1)).Encloses ((tR / 2) ^ 3) := by
    convert F128.mul_encloses (F128.mul_encloses ht2 ht2) ht2 using 1; ring
  have h316 : (((t.divPow2 1).smul 3).divPow2 4).Encloses (3 * (1 / 16) * (tR / 2)) := by
    convert F128.divPow2_encloses 4 (F128.smul_encloses 3 ht2) using 1; norm_num; ring
  have hc2 : ((((((t.divPow2 1).smul 3).divPow2 4).sub
        (((t.divPow2 1).mul (t.divPow2 1)).mul (t.divPow2 1))).mul
        ((invU.mul invU).mul invU)).divNat 360).Encloses
      ((3 * (1 / 16) * (tR / 2) - (tR / 2) ^ 3) / (360 * (1 / 16 + tR ^ 2 / 4) ^ 3)) := by
    convert F128.divNat_encloses (by decide : 0 < 360)
      (F128.mul_encloses (F128.sub_encloses h316 ht2Cube) hInvU3) using 1
    push_cast; field_simp [huPos.ne']
  exact F128.add_encloses
    (F128.sub_encloses
      (F128.sub_encloses
        (F128.sub_encloses (F128.sub_encloses h1 h2) ht2) h3) hc1) hc2

/-- Evaluate `(cos θ(t_l), sin θ(t_l))` and `(cos θ(t_r), sin θ(t_r))` in one paired pass. -/
def thetaCosSinPair (ctx : TailCtx) (tl tr : F128) : Option ((F128 × F128) × (F128 × F128)) := do
  let t2 := tl.divPow2 1
  let t4 := tl.divPow2 2
  let ul := (F128.ofRat false 1 16).add (t2.mul t2)
  let x := (ul.sub ctx.u0).mul ctx.invU0
  let logRel ← log1pAdapt x
  let logUl := ctx.logU0.add logRel
  let inv2tl ← (tl.smul 2).inv
  let atanYl ← arctanAdapt inv2tl
  let invUl ← ul.inv
  let invUl3 := (invUl.mul invUl).mul invUl
  let t2Cube := (t2.mul t2).mul t2
  let corr1 := (t2.mul invUl).divNat 12
  let corr2 := ((((t2.smul 3).divPow2 4).sub t2Cube).mul invUl3).divNat 360
  let θl := ((((t4.mul logUl).sub ((halfPiF.sub atanYl).divPow2 2)).sub t2).sub (t2.mul logPiF)).sub corr1 |>.add corr2
  let csL ← cosSin128 θl
  let θr ← thetaRight128 tl tr ul invUl logUl inv2tl atanYl
  let csR ← deltaOrFull csL (θr.sub θl) θr
  return (csL, csR)

theorem thetaCosSinPair_encloses {ctx : TailCtx} (hctx : ctx.Valid) {tl tr : F128} {tlR trR : ℝ}
    (htlPos : 0 < tlR) (htrPos : 0 < trR) (htl : tl.Encloses tlR) (htr : tr.Encloses trR)
    {csL csR : F128 × F128} (h : thetaCosSinPair ctx tl tr = some (csL, csR)) :
    (csL.1.Encloses (Real.cos (riemannSiegelThetaApproximant 2 0 tlR)) ∧
     csL.2.Encloses (Real.sin (riemannSiegelThetaApproximant 2 0 tlR))) ∧
    (csR.1.Encloses (Real.cos (riemannSiegelThetaApproximant 2 0 trR)) ∧
     csR.2.Encloses (Real.sin (riemannSiegelThetaApproximant 2 0 trR))) := by
  obtain ⟨u0Val, hu0Pos, hu0, hInvU0, hLogU0⟩ := hctx.hAnchor
  simp only [thetaCosSinPair, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨logRel, hlogRel, inv2tl, hinv2tl, atanYl, hatanYl, invUl, hinvUl, csL', hcsL,
    θr, hθr, csR', hcsR, rfl, rfl⟩ := h
  have ht2l : (tl.divPow2 1).Encloses (tlR / 2) := by
    simpa [pow_one] using F128.divPow2_encloses 1 htl
  have hul : ((F128.ofRat false 1 16).add ((tl.divPow2 1).mul (tl.divPow2 1))).Encloses
      (1 / 16 + tlR ^ 2 / 4) := by
    have hq : sfrac false 1 16 = (1 / 16 : ℝ) := by norm_num [sfrac]
    have hsq : (tlR / 2) * (tlR / 2) = tlR ^ 2 / 4 := by ring
    rw [← hq, ← hsq]
    exact F128.add_encloses (F128.ofRat_encloses (by decide) false) (F128.mul_encloses ht2l ht2l)
  have hx : (((((F128.ofRat false 1 16).add ((tl.divPow2 1).mul (tl.divPow2 1))).sub ctx.u0).mul ctx.invU0)).Encloses
      ((1 / 16 + tlR ^ 2 / 4 - u0Val) * u0Val⁻¹) :=
    F128.mul_encloses (F128.sub_encloses hul hu0) hInvU0
  have hlogRelE := log1pAdapt_encloses hx hlogRel
  have hlogUl : (ctx.logU0.add logRel).Encloses (Real.log (1 / 16 + tlR ^ 2 / 4)) := by
    have h1 : 1 + (1 / 16 + tlR ^ 2 / 4 - u0Val) * u0Val⁻¹ = (1 / 16 + tlR ^ 2 / 4) / u0Val := by
      field_simp [hu0Pos.ne']; ring
    have h2 : Real.log u0Val + Real.log ((1 / 16 + tlR ^ 2 / 4) / u0Val) =
        Real.log (1 / 16 + tlR ^ 2 / 4) := by
      rw [Real.log_div (by positivity) hu0Pos.ne']; ring
    rw [h1] at hlogRelE
    rw [← h2]
    exact F128.add_encloses hLogU0 hlogRelE
  have hinv2tlE : inv2tl.Encloses (1 / (2 * tlR)) := by
    rw [one_div]
    exact F128.inv_encloses (by simpa using F128.smul_encloses 2 htl) hinv2tl
  have hatanYlE := arctanAdapt_encloses hinv2tlE hatanYl
  have hinvUlE : invUl.Encloses ((1 / 16 + tlR ^ 2 / 4)⁻¹) := F128.inv_encloses hul hinvUl
  have hθlE := theta_formula_encloses htlPos htl hlogUl hatanYlE hinvUlE
  have hcsLE := cosSin128_encloses hθlE hcsL
  -- Now right endpoint!
  simp only [thetaRight128, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hθr
  obtain ⟨dlog, hdlog, inv2tr, hinv2tr, invUr, hinvUr, rfl⟩ := hθr
  have ht2r : (tr.divPow2 1).Encloses (trR / 2) := by
    simpa [pow_one] using F128.divPow2_encloses 1 htr
  have hur : ((F128.ofRat false 1 16).add ((tr.divPow2 1).mul (tr.divPow2 1))).Encloses
      (1 / 16 + trR ^ 2 / 4) := by
    have hq : sfrac false 1 16 = (1 / 16 : ℝ) := by norm_num [sfrac]
    have hsq : (trR / 2) * (trR / 2) = trR ^ 2 / 4 := by ring
    rw [← hq, ← hsq]
    exact F128.add_encloses (F128.ofRat_encloses (by decide) false) (F128.mul_encloses ht2r ht2r)
  have hdx : (((((F128.ofRat false 1 16).add ((tr.divPow2 1).mul (tr.divPow2 1))).sub
      ((F128.ofRat false 1 16).add ((tl.divPow2 1).mul (tl.divPow2 1)))).mul invUl)).Encloses
      (((1 / 16 + trR ^ 2 / 4) - (1 / 16 + tlR ^ 2 / 4)) * (1 / 16 + tlR ^ 2 / 4)⁻¹) :=
    F128.mul_encloses (F128.sub_encloses hur hul) hinvUlE
  have hdlogE := log1pTiny_encloses hdx hdlog
  have hlogUr : ((ctx.logU0.add logRel).add dlog).Encloses (Real.log (1 / 16 + trR ^ 2 / 4)) := by
    have hulPos : (0 : ℝ) < 1 / 16 + tlR ^ 2 / 4 := by positivity
    have h1 : 1 + ((1 / 16 + trR ^ 2 / 4) - (1 / 16 + tlR ^ 2 / 4)) * (1 / 16 + tlR ^ 2 / 4)⁻¹ =
        (1 / 16 + trR ^ 2 / 4) / (1 / 16 + tlR ^ 2 / 4) := by field_simp [hulPos.ne']; ring
    have h2 : Real.log (1 / 16 + tlR ^ 2 / 4) + Real.log ((1 / 16 + trR ^ 2 / 4) / (1 / 16 + tlR ^ 2 / 4)) =
        Real.log (1 / 16 + trR ^ 2 / 4) := by
      rw [Real.log_div (by positivity) hulPos.ne']; ring
    rw [h1] at hdlogE
    rw [← h2]
    exact F128.add_encloses hlogUl hdlogE
  have hinv2trE : inv2tr.Encloses (1 / (2 * trR)) := by
    rw [one_div]
    exact F128.inv_encloses (by simpa using F128.smul_encloses 2 htr) hinv2tr
  have hatanYrE : (atanYl.addRad (inv2tr.sub inv2tl).absBound).Encloses (Real.arctan (1 / (2 * trR))) :=
    F128.addRad_encloses hatanYlE
      ((abs_arctan_sub_le _ _).trans (F128.abs_le_absBound (F128.sub_encloses hinv2trE hinv2tlE)))
  have hinvUrE : invUr.Encloses ((1 / 16 + trR ^ 2 / 4)⁻¹) := F128.inv_encloses hur hinvUr
  have hθrE := theta_formula_encloses htrPos htr hlogUr hatanYrE hinvUrE
  have hcsRE : csR'.1.Encloses (Real.cos (riemannSiegelThetaApproximant 2 0 trR)) ∧
      csR'.2.Encloses (Real.sin (riemannSiegelThetaApproximant 2 0 trR)) := by
    have hrot := deltaOrFull_encloses hcsLE (F128.sub_encloses hθrE hθlE)
      (by simpa [add_sub_cancel] using hθrE) hcsR
    rwa [add_sub_cancel] at hrot
  exact ⟨hcsLE, hcsRE⟩

/-! ### 4. Complete Fast Endpoint Pair Sign Check (`HasZero`) -/

/-- Compute `N^{-1/2 - it_l}` and `N^{-1/2 - it_r}` with only ONE `cosSin128` call! -/
def nPowPair128 (ctx : TailCtx) (tl tr : F128) : Option (C128 × C128) := do
  let csL ← cosSin128 (tl.mul ctx.logN)
  let csR ← deltaOrFull csL ((tr.sub tl).mul ctx.logN) (tr.mul ctx.logN)
  return ((csL.1.mul ctx.invSqrtN, (csL.2.mul ctx.invSqrtN).neg),
          (csR.1.mul ctx.invSqrtN, (csR.2.mul ctx.invSqrtN).neg))

theorem nPowPair128_encloses {ctx : TailCtx} (hctx : ctx.Valid) {lo hi : Nat}
    {pL pR : C128} (h : nPowPair128 ctx (F128.ofQ80 lo) (F128.ofQ80 hi) = some (pL, pR)) :
    pL.Encloses ((ctx.N : ℂ) ^ (-(1 / 2 + I * (sfrac false lo (2 ^ 80) : ℝ)))) ∧
    pR.Encloses ((ctx.N : ℂ) ^ (-(1 / 2 + I * (sfrac false hi (2 ^ 80) : ℝ)))) := by
  simp only [nPowPair128, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨csL, hcsL, csR, hcsR, rfl, rfl⟩ := h
  have htl := F128.ofQ80_encloses lo
  have htr := F128.ofQ80_encloses hi
  have hcsLE := cosSin128_encloses (F128.mul_encloses htl hctx.hLogN) hcsL
  have harg : sfrac false lo (2 ^ 80) * Real.log ctx.N +
      (sfrac false hi (2 ^ 80) - sfrac false lo (2 ^ 80)) * Real.log ctx.N =
      sfrac false hi (2 ^ 80) * Real.log ctx.N := by ring
  have hcsRE : csR.1.Encloses (Real.cos (sfrac false hi (2 ^ 80) * Real.log ctx.N)) ∧
      csR.2.Encloses (Real.sin (sfrac false hi (2 ^ 80) * Real.log ctx.N)) := by
    have hrot := deltaOrFull_encloses hcsLE
      (F128.mul_encloses (F128.sub_encloses htr htl) hctx.hLogN)
      (harg.symm ▸ F128.mul_encloses htr hctx.hLogN) hcsR
    rwa [harg] at hrot
  have hNble : Nat.ble 1 ctx.N = true := Nat.ble_eq.mpr hctx.hN
  constructor
  · rw [BSN.cpow_neg_s_mk _ lo (2 ^ 80) ctx.N rfl hNble]
    exact ⟨by simpa [sfrac_false_div, mul_comm] using F128.mul_encloses hcsLE.1 hctx.hInvSqrtN,
           by simpa [sfrac_false_div, mul_comm] using F128.neg_encloses (F128.mul_encloses hcsLE.2 hctx.hInvSqrtN)⟩
  · rw [BSN.cpow_neg_s_mk _ hi (2 ^ 80) ctx.N rfl hNble]
    exact ⟨by simpa [sfrac_false_div, mul_comm] using F128.mul_encloses hcsRE.1 hctx.hInvSqrtN,
           by simpa [sfrac_false_div, mul_comm] using F128.neg_encloses (F128.mul_encloses hcsRE.2 hctx.hInvSqrtN)⟩

/-- Pure integer sign check on `z ≈ zetaApproximant` and `cs ≈ (cos θ̃, sin θ̃)`. -/
@[inline] def signFromParts128 (ctx : TailCtx) (z : C128) (cs : F128 × F128) : Option Bool :=
  let v := (cs.1.mul z.1).sub (cs.2.mul z.2)
  let mag := z.1.absBound + z.2.absBound
  let phaseErr := ((ctx.phaseCoeff * mag) >>> BITS) + 1
  if Nat.blt (v.r + phaseErr + ctx.emRem) v.c.natAbs then
    some (decide (v.c < 0))
  else none

theorem signFromParts128_sound {ctx : TailCtx} (hctx : ctx.Valid) {p : Nat}
    (hlo : ctx.tMin * 2 ^ 80 ≤ p) (hhi : p ≤ ctx.tMax * 2 ^ 80)
    {z : C128} {cs : F128 × F128} {neg : Bool}
    (hz : z.Encloses (zetaApproximant (1 / 2 + I * (sfrac false p (2 ^ 80) : ℝ)) ctx.M ctx.N))
    (hcs : cs.1.Encloses (Real.cos (riemannSiegelThetaApproximant 2 0 (sfrac false p (2 ^ 80)))) ∧
           cs.2.Encloses (Real.sin (riemannSiegelThetaApproximant 2 0 (sfrac false p (2 ^ 80)))))
    (hok : signFromParts128 ctx z cs = some neg) :
    if neg then Zeta.hardyZ (sfrac false p (2 ^ 80)) < 0 else 0 < Zeta.hardyZ (sfrac false p (2 ^ 80)) := by
  unfold signFromParts128 at hok
  dsimp only at hok
  split at hok
  · rename_i hlt
    simp only [Option.some.injEq] at hok
    subst neg
    set t : ℝ := sfrac false p (2 ^ 80)
    set zC : ℂ := zetaApproximant (1 / 2 + I * (t : ℂ)) ctx.M ctx.N
    set θ : ℝ := riemannSiegelThetaApproximant 2 0 t
    have hdenPos : (0 : ℝ) < (2 ^ 80 : Nat) := by positivity
    have htMinR : (ctx.tMin : ℝ) ≤ t := by
      rw [show t = (p : ℝ) / (2 ^ 80 : Nat) by simp [t, sfrac_false_div]]
      rw [le_div_iff₀ hdenPos]; exact_mod_cast hlo
    have htMaxR : t ≤ (ctx.tMax : ℝ) := by
      rw [show t = (p : ℝ) / (2 ^ 80 : Nat) by simp [t, sfrac_false_div]]
      rw [div_le_iff₀ hdenPos]; exact_mod_cast hhi
    have htPos : 0 < t := lt_of_lt_of_le (by exact_mod_cast hctx.hMin) htMinR
    have hbudget : t + (2 * ctx.M + 1 : Nat) + 1 ≤ ((ctx.tMax + 2 * ctx.M + 3 : Nat) : ℝ) := by
      push_cast; linarith
    have hherr := HighEndpoint.hardy_error t ctx.M ctx.N (ctx.tMax + 2 * ctx.M + 3) htPos hctx.hN hbudget
    set v := (cs.1.mul z.1).sub (cs.2.mul z.2)
    have hv : v.Encloses (Real.cos θ * zC.re - Real.sin θ * zC.im) :=
      F128.sub_encloses (F128.mul_encloses hcs.1 hz.1) (F128.mul_encloses hcs.2 hz.2)
    have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
    have hmag : ‖zC‖ ≤ ((z.1.absBound + z.2.absBound : Nat) : ℝ) / (Q : Nat) := by
      calc ‖zC‖ ≤ |zC.re| + |zC.im| := Complex.norm_le_abs_re_add_abs_im zC
        _ ≤ (z.1.absBound : ℝ) / (Q : Nat) + (z.2.absBound : ℝ) / (Q : Nat) :=
            add_le_add (F128.abs_le_absBound hz.1) (F128.abs_le_absBound hz.2)
        _ = _ := by push_cast; ring
    have h12 : 12 / t ^ 4 ≤ (ctx.phaseCoeff : ℝ) / (Q : Nat) := by
      have hminPos : (0 : ℝ) < ctx.tMin := by exact_mod_cast hctx.hMin
      calc 12 / t ^ 4 ≤ 12 / (ctx.tMin : ℝ) ^ 4 := by gcongr
        _ ≤ (ctx.phaseCoeff : ℝ) / (Q : Nat) := hctx.hPhase
    have hphaseBound : 12 / t ^ 4 * ‖zC‖ ≤
        ((((ctx.phaseCoeff * (z.1.absBound + z.2.absBound)) >>> BITS) + 1 : Nat) : ℝ) / (Q : Nat) := by
      have h1 : 12 / t ^ 4 * ‖zC‖ ≤ ((ctx.phaseCoeff * (z.1.absBound + z.2.absBound) : Nat) : ℝ) / (Q : Nat) / (Q : Nat) := by
        calc 12 / t ^ 4 * ‖zC‖
            ≤ ((ctx.phaseCoeff : ℝ) / (Q : Nat)) * (((z.1.absBound + z.2.absBound : Nat) : ℝ) / (Q : Nat)) :=
              mul_le_mul h12 hmag (norm_nonneg _) (by positivity)
          _ = _ := by push_cast; ring
      have h2 := Fx.natDiv_bound (ctx.phaseCoeff * (z.1.absBound + z.2.absBound)) q_pos
      rw [← Nat.shiftRight_eq_div_pow] at h2
      calc 12 / t ^ 4 * ‖zC‖
          ≤ ((ctx.phaseCoeff * (z.1.absBound + z.2.absBound) : Nat) : ℝ) / (Q : Nat) / (Q : Nat) := h1
        _ ≤ ((((ctx.phaseCoeff * (z.1.absBound + z.2.absBound)) >>> BITS : Nat) : ℝ) + 1) / (Q : Nat) := by gcongr
        _ = _ := by push_cast; ring
    have htotalErr : |Zeta.hardyZ t - (v.c : ℝ) / (Q : Nat)| ≤
        ((v.r + (((ctx.phaseCoeff * (z.1.absBound + z.2.absBound)) >>> BITS) + 1) + ctx.emRem : Nat) : ℝ) / (Q : Nat) := by
      calc |Zeta.hardyZ t - (v.c : ℝ) / (Q : Nat)|
          ≤ |Zeta.hardyZ t - (Real.cos θ * zC.re - Real.sin θ * zC.im)| +
            |(Real.cos θ * zC.re - Real.sin θ * zC.im) - (v.c : ℝ) / (Q : Nat)| := abs_sub_le _ _ _
        _ ≤ (12 / t ^ 4 * ‖zC‖ + (ctx.emRem : ℝ) / (Q : Nat)) + (v.r : ℝ) / (Q : Nat) :=
            add_le_add (hherr.trans (add_le_add le_rfl hctx.hRem)) hv
        _ ≤ (((((ctx.phaseCoeff * (z.1.absBound + z.2.absBound)) >>> BITS) + 1 : Nat) : ℝ) / (Q : Nat) +
              (ctx.emRem : ℝ) / (Q : Nat)) + (v.r : ℝ) / (Q : Nat) := by gcongr
        _ = _ := by push_cast; ring
    have hltNat : v.r + (((ctx.phaseCoeff * (z.1.absBound + z.2.absBound)) >>> BITS) + 1) + ctx.emRem < v.c.natAbs :=
      Nat.blt_eq.mp hlt
    have hltR : ((v.r + (((ctx.phaseCoeff * (z.1.absBound + z.2.absBound)) >>> BITS) + 1) + ctx.emRem : Nat) : ℝ) / (Q : Nat) <
        (v.c.natAbs : ℝ) / (Q : Nat) := by
      exact div_lt_div_of_pos_right (by exact_mod_cast hltNat) hQR
    have hstrict : |Zeta.hardyZ t - (v.c : ℝ) / (Q : Nat)| < (v.c.natAbs : ℝ) / (Q : Nat) :=
      lt_of_le_of_lt htotalErr hltR
    by_cases hvc : v.c < 0
    · simp only [hvc, decide_true, ite_true]
      have habs : (v.c.natAbs : ℝ) = -(v.c : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hvc)]
      rw [habs, neg_div] at hstrict
      linarith [(abs_le.mp hstrict.le).2, hstrict, (abs_lt.mp hstrict).2]
    · simp only [hvc, decide_false, Bool.false_eq_true, ite_false]
      have habs : (v.c.natAbs : ℝ) = (v.c : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast not_lt.mp hvc)]
      rw [habs] at hstrict
      linarith [(abs_lt.mp hstrict).1]
  · cases hok

/-- Full reflected sign-change check for one box `[lo, hi]` given head-sum enclosures `(headL, headR)`. -/
def checkPairWithHeads (ctx : TailCtx) (bs : List F128) (lo hi : Nat) (headL headR : C128) : Bool :=
  if Nat.ble (ctx.tMin * 2 ^ 80) lo && Nat.ble lo hi && Nat.ble hi (ctx.tMax * 2 ^ 80) then
    let tl := F128.ofQ80 lo
    let tr := F128.ofQ80 hi
    match nPowPair128 ctx tl tr, emTail128 ctx.N ctx.invN tl bs, emTail128 ctx.N ctx.invN tr bs,
        thetaCosSinPair ctx tl tr with
    | some (pL, pR), some tailL, some tailR, some (csL, csR) =>
      let zL := headL.add (pL.mul tailL)
      let zR := headR.add (pR.mul tailR)
      match signFromParts128 ctx zL csL, signFromParts128 ctx zR csR with
      | some sL, some sR => sL != sR
      | _, _ => false
    | _, _, _, _ => false
  else false

theorem checkPairWithHeads_sound {ctx : TailCtx} (hctx : ctx.Valid) {bs : List F128}
    (hbsLen : bs.length = ctx.M) (hbs : BernGood128 1 bs)
    {lo hi : Nat} {headL headR : C128}
    (hL : headL.Encloses (BSN.headSumC (1 / 2 + I * (sfrac false lo (2 ^ 80) : ℝ)) ctx.N))
    (hR : headR.Encloses (BSN.headSumC (1 / 2 + I * (sfrac false hi (2 ^ 80) : ℝ)) ctx.N))
    (hok : checkPairWithHeads ctx bs lo hi headL headR = true) :
    HasZero ⟨lo, hi⟩ := by
  unfold checkPairWithHeads at hok
  dsimp only at hok
  split at hok
  · rename_i hrange
    simp only [Bool.and_eq_true] at hrange
    have hloMin : ctx.tMin * 2 ^ 80 ≤ lo := Nat.le_of_ble_eq_true hrange.1.1
    have hord : lo ≤ hi := Nat.le_of_ble_eq_true hrange.1.2
    have hhiMax : hi ≤ ctx.tMax * 2 ^ 80 := Nat.le_of_ble_eq_true hrange.2
    have hloMax : lo ≤ ctx.tMax * 2 ^ 80 := hord.trans hhiMax
    have hhiMin : ctx.tMin * 2 ^ 80 ≤ hi := hloMin.trans hord
    cases hnp : nPowPair128 ctx (F128.ofQ80 lo) (F128.ofQ80 hi) with
    | none => simp [hnp] at hok
    | some pr =>
      rcases pr with ⟨pL, pR⟩
      cases htl : emTail128 ctx.N ctx.invN (F128.ofQ80 lo) bs with
      | none => simp [hnp, htl] at hok
      | some tailL =>
        cases htr : emTail128 ctx.N ctx.invN (F128.ofQ80 hi) bs with
        | none => simp [hnp, htl, htr] at hok
        | some tailR =>
          cases hcs : thetaCosSinPair ctx (F128.ofQ80 lo) (F128.ofQ80 hi) with
          | none => simp [hnp, htl, htr, hcs] at hok
          | some csPair =>
            rcases csPair with ⟨csL, csR⟩
            simp only [hnp, htl, htr, hcs] at hok
            cases hsl : signFromParts128 ctx (headL.add (pL.mul tailL)) csL with
            | none => simp [hsl] at hok
            | some sL =>
              cases hsr : signFromParts128 ctx (headR.add (pR.mul tailR)) csR with
              | none => simp [hsl, hsr] at hok
              | some sR =>
                simp only [hsl, hsr] at hok
                have ⟨hpL, hpR⟩ := nPowPair128_encloses hctx hnp
                have htailLE := emTail128_encloses hctx.hN hctx.hInvN (F128.ofQ80_encloses lo) hbs htl
                have htailRE := emTail128_encloses hctx.hN hctx.hInvN (F128.ofQ80_encloses hi) hbs htr
                rw [hbsLen] at htailLE htailRE
                have hzL : (headL.add (pL.mul tailL)).Encloses
                    (zetaApproximant (1 / 2 + I * (sfrac false lo (2 ^ 80) : ℝ)) ctx.M ctx.N) := by
                  rw [BSN.zetaApproximant_eq_folded _ ctx.M ctx.N hctx.hN]
                  exact C128.add_encloses hL (C128.mul_encloses hpL htailLE)
                have hzR : (headR.add (pR.mul tailR)).Encloses
                    (zetaApproximant (1 / 2 + I * (sfrac false hi (2 ^ 80) : ℝ)) ctx.M ctx.N) := by
                  rw [BSN.zetaApproximant_eq_folded _ ctx.M ctx.N hctx.hN]
                  exact C128.add_encloses hR (C128.mul_encloses hpR htailRE)
                have htlPos : (0 : ℝ) < sfrac false lo (2 ^ 80) := by
                  rw [sfrac_false_div]
                  have : 0 < lo := lt_of_lt_of_le (Nat.mul_pos hctx.hMin (by positivity)) hloMin
                  positivity
                have htrPos : (0 : ℝ) < sfrac false hi (2 ^ 80) := by
                  rw [sfrac_false_div]
                  have : 0 < hi := lt_of_lt_of_le (Nat.mul_pos hctx.hMin (by positivity)) hhiMin
                  positivity
                have ⟨hcsLE, hcsRE⟩ := thetaCosSinPair_encloses hctx htlPos htrPos
                  (F128.ofQ80_encloses lo) (F128.ofQ80_encloses hi) hcs
                have hSignL := signFromParts128_sound hctx hloMin hloMax hzL hcsLE hsl
                have hSignR := signFromParts128_sound hctx hhiMin hhiMax hzR hcsRE hsr
                apply HighEndpoint.hasZero_of_grid_signs lo hi (Nat.ble_eq.mpr hord)
                have hden : (1208925819614629174706176 : Nat) = 2 ^ 80 := by norm_num
                rw [hden]
                cases sL <;> cases sR <;> simp at hok hSignL hSignR
                · exact mul_neg_of_pos_of_neg hSignL hSignR
                · exact mul_neg_of_neg_of_pos hSignL hSignR
  · cases hok

end Buthe.StageTwo.Opt
