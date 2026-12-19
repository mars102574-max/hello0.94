import Opt.FastBandEM

namespace Buthe.StageTwo.Opt

open Complex Finset Native Enclosure DirichletInterpolation SharedBand

/-! # Fast Prime-Sieve 128-bit Few-Block Band Builder (`FewBlockBuilder`)

Builds certified `MidBlock`s covering `[1, N)` in O(1) blocks (e.g. 4 blocks for `N = 467`,
vs 191 blocks in v4) using:
- Multiplicative prime factorization `n = p * m`: composites compute `(log n, 1/√n, n^{-1/2-ic})`
  with 1 add + 5 `F128.mul`s (zero `log`, zero `cosSin`, zero `sqrt`).
- Adjacent-log trick `log p = log(p - 1) + log(1 + 1/(p - 1))` for primes `p ≥ 5`:
  zero binary-splitting `logNat` calls for ALL primes `p ≥ 5`!
- Perfect low-bit-first binary tree `FreqTree` for O(log N) kernel lookups.
-/

/-! ### Global Precomputed `log 2` and `log 3` on `F128` -/

open Lean Meta Elab Term in
elab "log_nat128% " n:num : term => do
  let some e := Native.logNat n.getNat FastStage2.W128 | throwError "logNat failed"
  let some v := F128.ofEncl e | throwError "ofEncl failed"
  return mkApp2 (mkConst ``F128.mk) (toExpr v.c) (mkNatLit v.r)

def log2F : F128 := log_nat128% 2
def log3F : F128 := log_nat128% 3

set_option maxHeartbeats 0 in
theorem log2F_encloses : log2F.Encloses (Real.log 2) := by
  have h : (Native.logNat 2 FastStage2.W128).bind F128.ofEncl = some log2F := by
    with_unfolding_all rfl
  obtain ⟨e, he, hf⟩ := Option.bind_eq_some_iff.mp h
  simpa using F128.ofEncl_encloses (Native.logNat_encloses he) hf

set_option maxHeartbeats 0 in
theorem log3F_encloses : log3F.Encloses (Real.log 3) := by
  have h : (Native.logNat 3 FastStage2.W128).bind F128.ofEncl = some log3F := by
    with_unfolding_all rfl
  obtain ⟨e, he, hf⟩ := Option.bind_eq_some_iff.mp h
  simpa using F128.ofEncl_encloses (Native.logNat_encloses he) hf

/-! ### Depth-Indexed Low-Bit-First Binary Tree `FreqTree` -/

/-- Entry for frequency `n`: `(log n, 1/√n, n^{-1/2 - ic})`. -/
structure FreqEntry where
  lg : F128
  invSq : F128
  val : C128
  deriving Repr

def FreqEntry.Valid (c : ℝ) (n : Nat) (e : FreqEntry) : Prop :=
  0 < n ∧
  e.lg.Encloses (Real.log n) ∧
  e.invSq.Encloses ((Real.sqrt n)⁻¹) ∧
  C128.Encloses e.val ((n : ℂ) ^ (-(1 / 2 + I * (c : ℂ))))

inductive FreqTree where
  | leaf (e : Option FreqEntry)
  | node (l r : FreqTree)
  deriving Repr

def FreqTree.HasDepth : Nat → FreqTree → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.HasDepth d ∧ r.HasDepth d
  | _, _ => False

def FreqTree.empty : Nat → FreqTree
  | 0 => .leaf none
  | d + 1 => let t := FreqTree.empty d; .node t t

def FreqTree.get : Nat → FreqTree → Nat → Option FreqEntry
  | 0, .leaf e, _ => e
  | d + 1, .node l r, idx =>
    if idx &&& 1 == 0 then l.get d (idx >>> 1) else r.get d (idx >>> 1)
  | _, _, _ => none

def FreqTree.set : Nat → FreqTree → Nat → FreqEntry → FreqTree
  | 0, .leaf _, _, e => .leaf (some e)
  | d + 1, .node l r, idx, e =>
    if idx &&& 1 == 0 then .node (l.set d (idx >>> 1) e) r
    else .node l (r.set d (idx >>> 1) e)
  | _, t, _, _ => t

def FreqTree.Valid (c : ℝ) (d : Nat) (t : FreqTree) : Prop :=
  t.HasDepth d ∧ ∀ n < 2 ^ d, ∀ e, t.get d n = some e → e.Valid c n

private theorem freqTree_empty_depth : ∀ d, (FreqTree.empty d).HasDepth d
  | 0 => trivial
  | d + 1 => ⟨freqTree_empty_depth d, freqTree_empty_depth d⟩

private theorem freqTree_empty_get : ∀ d n, (FreqTree.empty d).get d n = none
  | 0, _ => rfl
  | d + 1, n => by
    simp only [FreqTree.empty, FreqTree.get]
    split <;> exact freqTree_empty_get d _

theorem freqTree_empty_valid (c : ℝ) (d : Nat) : (FreqTree.empty d).Valid c d :=
  ⟨freqTree_empty_depth d, fun n _ e h => by rw [freqTree_empty_get] at h; cases h⟩

private theorem freqTree_set_depth : ∀ d (t : FreqTree) idx e,
    t.HasDepth d → (t.set d idx e).HasDepth d
  | 0, .leaf _, _, _, _ => trivial
  | d + 1, .node l r, idx, e, ⟨hl, hr⟩ => by
    simp only [FreqTree.set]
    split
    · exact ⟨freqTree_set_depth d l _ e hl, hr⟩
    · exact ⟨hl, freqTree_set_depth d r _ e hr⟩

private theorem freqTree_get_set_same : ∀ d (t : FreqTree) idx e,
    t.HasDepth d → (t.set d idx e).get d idx = some e
  | 0, .leaf _, _, _, _ => rfl
  | d + 1, .node l r, idx, e, ⟨hl, hr⟩ => by
    simp only [FreqTree.set]
    split
    · rename_i h; simp only [FreqTree.get, h, ite_true]; exact freqTree_get_set_same d l _ e hl
    · rename_i h; simp only [FreqTree.get, h, ite_false]; exact freqTree_get_set_same d r _ e hr

private theorem nat_and_one (n : Nat) : (n &&& 1) = n % 2 := by
  rw [show (1 : Nat) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem freqTree_get_set_ne : ∀ d (t : FreqTree) i j e,
    t.HasDepth d → i < 2 ^ d → j < 2 ^ d → i ≠ j →
    (t.set d i e).get d j = t.get d j
  | 0, .leaf _, i, j, _, _, hi, hj, hne => by omega
  | d + 1, .node l r, i, j, e, ⟨hl, hr⟩, hi, hj, hne => by
    simp only [FreqTree.set, FreqTree.get]
    have hi2 : i >>> 1 = i / 2 := Nat.shiftRight_eq_div_pow i 1
    have hj2 : j >>> 1 = j / 2 := Nat.shiftRight_eq_div_pow j 1
    have him : i &&& 1 = i % 2 := nat_and_one i
    have hjm : j &&& 1 = j % 2 := nat_and_one j
    have hiLt : i >>> 1 < 2 ^ d := by rw [hi2]; rw [Nat.pow_succ] at hi; omega
    have hjLt : j >>> 1 < 2 ^ d := by rw [hj2]; rw [Nat.pow_succ] at hj; omega
    cases hbi : (i &&& 1 == 0) <;> cases hbj : (j &&& 1 == 0)
    · simp only [Bool.false_eq_true, ite_false, FreqTree.get, hbi, hbj]
      have hne2 : i >>> 1 ≠ j >>> 1 := by
        have hi1 : i % 2 ≠ 0 := by rw [← him]; intro h; simp [h] at hbi
        have hj1 : j % 2 ≠ 0 := by rw [← hjm]; intro h; simp [h] at hbj
        rw [hi2, hj2]; omega
      exact freqTree_get_set_ne d r (i >>> 1) (j >>> 1) e hr hiLt hjLt hne2
    · simp only [Bool.false_eq_true, ite_false, ite_true, FreqTree.get, hbi, hbj]
    · simp only [Bool.false_eq_true, ite_false, ite_true, FreqTree.get, hbi, hbj]
    · simp only [ite_true, FreqTree.get, hbi, hbj]
      have hne2 : i >>> 1 ≠ j >>> 1 := by
        have hi0 : i % 2 = 0 := by rw [← him]; exact eq_of_beq hbi
        have hj0 : j % 2 = 0 := by rw [← hjm]; exact eq_of_beq hbj
        rw [hi2, hj2]; omega
      exact freqTree_get_set_ne d l (i >>> 1) (j >>> 1) e hl hiLt hjLt hne2

theorem freqTree_set_valid {c : ℝ} {d n : Nat} {t : FreqTree} {e : FreqEntry}
    (ht : t.Valid c d) (hn : n < 2 ^ d) (he : e.Valid c n) :
    (t.set d n e).Valid c d := by
  refine ⟨freqTree_set_depth d t n e ht.1, ?_⟩
  intro m hm e' hget
  by_cases hmn : m = n
  · subst hmn
    rw [freqTree_get_set_same d t m e ht.1] at hget
    cases hget; exact he
  · rw [freqTree_get_set_ne d t n m e ht.1 hn hm (Ne.symm hmn)] at hget
    exact ht.2 m hm e' hget

/-! ### Multiplicative Sieve Entry Computation (Zero Binary Splitting for All `n ≥ 4`!) -/

/-- Compute `log(1 + 1/m)` cleanly with small adaptive Taylor count (zero binary splitting!). -/
def log1pInv (m : Nat) : Option F128 :=
  let r := F128.ofRat false 1 m
  if Nat.ble 65 m then log1p128 64 22 r
  else if Nat.ble 17 m then log1p128 16 33 r
  else if Nat.ble 5 m then log1p128 4 65 r
  else if Nat.ble 4 m then log1p128 3 82 r
  else none

private theorem log1pInv_encloses {m : Nat} (hm : 4 ≤ m) {v : F128} (h : log1pInv m = some v) :
    v.Encloses (Real.log (1 + 1 / (m : ℝ))) := by
  have hmpos : 0 < m := by omega
  have hr : (F128.ofRat false 1 m).Encloses (1 / (m : ℝ)) := by
    simpa [sfrac_false_div] using F128.ofRat_encloses hmpos false (a := 1)
  unfold log1pInv at h
  dsimp only at h
  split at h
  · exact log1p128_encloses hr h
  · split at h
    · exact log1p128_encloses hr h
    · split at h
      · exact log1p128_encloses hr h
      · split at h
        · exact log1p128_encloses hr h
        · cases h

def primeLog (d : Nat) (t : FreqTree) (n : Nat) : Option F128 :=
  if n == 2 then some log2F
  else if n == 3 then some log3F
  else do
    let prev ← t.get d (n - 1)
    let inc ← log1pInv (n - 1)
    return prev.lg.add inc

/-- Compute `FreqEntry` for `n` given `FreqTree` containing entries `< n`. -/
def makeFreqEntry (c : F128) (d : Nat) (t : FreqTree) (n : Nat) : Option FreqEntry :=
  if n == 0 then none
  else if n == 1 then
    some ⟨F128.zero, F128.ofInt 1, (F128.ofInt 1, F128.zero)⟩
  else
    let p := Native.smallFactor n n 2
    if Nat.ble 2 p && Nat.blt p n && Nat.beq (p * (n / p)) n then do
      let ep ← t.get d p
      let em ← t.get d (n / p)
      return ⟨ep.lg.add em.lg, ep.invSq.mul em.invSq, C128.mul ep.val em.val⟩
    else do
      let lg ← primeLog d t n
      let invSq ← (F128.sqrt (F128.ofInt n)).invPos
      let cs ← cosSin128 (c.mul lg)
      return ⟨lg, invSq, (cs.1.mul invSq, (cs.2.mul invSq).neg)⟩

private theorem primeLog_encloses {cR : ℝ} {d n : Nat} {t : FreqTree} {lg : F128}
    (ht : t.Valid cR d) (hnLt : n < 2 ^ d) (h : primeLog d t n = some lg) :
    lg.Encloses (Real.log n) := by
  unfold primeLog at h
  split at h
  · rename_i h2; have hn2 : n = 2 := eq_of_beq h2
    subst hn2; cases h; exact log2F_encloses
  · split at h
    · rename_i h3; have hn3 : n = 3 := eq_of_beq h3
      subst hn3; cases h; exact log3F_encloses
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨prev, hprev, inc, hinc, rfl⟩ := h
      have hnGe5 : 5 ≤ n := by
        unfold log1pInv at hinc; dsimp only at hinc
        split at hinc
        · rename_i hm64; have := Nat.le_of_ble_eq_true hm64; omega
        · split at hinc
          · rename_i hm16; have := Nat.le_of_ble_eq_true hm16; omega
          · split at hinc
            · rename_i hm5; have := Nat.le_of_ble_eq_true hm5; omega
            · split at hinc
              · rename_i hm4; have := Nat.le_of_ble_eq_true hm4; omega
              · cases hinc
      have hprevV := ht.2 (n - 1) (by omega) prev hprev
      have hincE := log1pInv_encloses (m := n - 1) (by omega) hinc
      have hmPosR : (0 : ℝ) < (n - 1 : Nat) := by exact_mod_cast (show 0 < n - 1 by omega)
      have hsumLog : Real.log (n - 1 : Nat) + Real.log (1 + 1 / ((n - 1 : Nat) : ℝ)) = Real.log n := by
        rw [← Real.log_mul hmPosR.ne' (by positivity)]
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hne : (n : ℝ) - 1 ≠ 0 := by
          have : (5 : ℝ) ≤ n := by exact_mod_cast hnGe5
          linarith
        field_simp [hne]; ring
      rw [← hsumLog]
      exact F128.add_encloses hprevV.2.1 hincE

private theorem makeFreqEntry_valid {cR : ℝ} {c : F128} {d n : Nat} {t : FreqTree} {e : FreqEntry}
    (hc : c.Encloses cR) (ht : t.Valid cR d) (hnLt : n < 2 ^ d)
    (h : makeFreqEntry c d t n = some e) : e.Valid cR n := by
  unfold makeFreqEntry at h
  dsimp only at h
  split at h
  · cases h
  · rename_i h0
    have hnPos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · exact absurd rfl h0
      · exact hp
    split at h
    · rename_i h1
      have hn1 : n = 1 := eq_of_beq h1
      subst hn1; cases h
      refine ⟨by omega, ?_, ?_, ?_⟩
      · simpa using F128.zero_encloses
      · simpa using F128.ofInt_encloses 1
      · simp only [Nat.cast_one, Complex.one_cpow]
        exact ⟨by simpa using F128.ofInt_encloses 1, F128.zero_encloses⟩
    · set p := Native.smallFactor n n 2
      split at h
      · rename_i hcomp
        simp only [Bool.and_eq_true] at hcomp
        have hp2 : 2 ≤ p := Nat.le_of_ble_eq_true hcomp.1.1
        have hpn : p < n := Nat.blt_eq.mp hcomp.1.2
        have hpm : p * (n / p) = n := Nat.eq_of_beq_eq_true hcomp.2
        simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        obtain ⟨ep, hep, em, hem, rfl⟩ := h
        have hpLt : p < 2 ^ d := hpn.trans hnLt
        have hmLt : n / p < 2 ^ d := (Nat.div_le_self n p).trans_lt hnLt
        have hvP := ht.2 p hpLt ep hep
        have hvM := ht.2 (n / p) hmLt em hem
        have hpPosR : (0 : ℝ) < p := by exact_mod_cast hvP.1
        have hmPosR : (0 : ℝ) < (n / p : Nat) := by exact_mod_cast hvM.1
        have hpmR : (n : ℝ) = (p : ℝ) * ((n / p : Nat) : ℝ) := by exact_mod_cast hpm.symm
        have hpmC : (n : ℂ) = (p : ℂ) * ((n / p : Nat) : ℂ) := by exact_mod_cast hpm.symm
        refine ⟨hnPos, ?_, ?_, ?_⟩
        · rw [hpmR, Real.log_mul hpPosR.ne' hmPosR.ne']
          exact F128.add_encloses hvP.2.1 hvM.2.1
        · rw [hpmR, Real.sqrt_mul hpPosR.le, mul_inv]
          exact F128.mul_encloses hvP.2.2.1 hvM.2.2.1
        · have hcpow : (n : ℂ) ^ (-(1 / 2 + I * (cR : ℂ))) =
              (p : ℂ) ^ (-(1 / 2 + I * (cR : ℂ))) * ((n / p : Nat) : ℂ) ^ (-(1 / 2 + I * (cR : ℂ))) := by
            rw [hpmC, ← Complex.ofReal_natCast p, ← Complex.ofReal_natCast (n / p),
              Complex.mul_cpow_ofReal_nonneg hpPosR.le hmPosR.le]
          rw [hcpow]
          exact C128.mul_encloses hvP.2.2.2 hvM.2.2.2
      · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        obtain ⟨lg, hlg, invSq, hinvSq, cs, hcs, rfl⟩ := h
        have hlgE := primeLog_encloses ht hnLt hlg
        have hinvSqE : invSq.Encloses ((Real.sqrt n)⁻¹) :=
          F128.invPos_encloses (F128.sqrt_encloses (F128.ofInt_encloses n)) hinvSq
        have hcsE := cosSin128_encloses (F128.mul_encloses hc hlgE) hcs
        refine ⟨hnPos, hlgE, hinvSqE, ?_⟩
        have hcpow : (n : ℂ) ^ (-(1 / 2 + I * (cR : ℂ))) =
            ⟨Real.cos (cR * Real.log n) * (Real.sqrt n)⁻¹,
             -(Real.sin (cR * Real.log n) * (Real.sqrt n)⁻¹)⟩ := by
          have hnR : (0 : ℝ) < n := by exact_mod_cast hnPos
          have nz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnPos.ne'
          rw [Complex.cpow_def_of_ne_zero nz, ← Complex.ofReal_natCast n,
            ← Complex.ofReal_log hnR.le]
          have harg : (Real.log n : ℂ) * -(1 / 2 + I * (cR : ℂ)) =
              ((-(Real.log n / 2) : ℝ) : ℂ) + ((-(cR * Real.log n) : ℝ) : ℂ) * I := by
            push_cast; ring
          rw [harg, Complex.exp_add, ← Complex.ofReal_exp]
          have hmag : Real.exp (-(Real.log n / 2)) = (Real.sqrt n)⁻¹ := by
            rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnR]
            congr 2; ring
          rw [hmag]
          apply Complex.ext
          · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring
          · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
              Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
        rw [hcpow]
        exact ⟨F128.mul_encloses hcsE.1 hinvSqE, F128.neg_encloses (F128.mul_encloses hcsE.2 hinvSqE)⟩

def buildSieveAux (c : F128) (d : Nat) : Nat → Nat → FreqTree → Option FreqTree
  | 0, _, t => some t
  | rem + 1, n, t => do
    let e ← makeFreqEntry c d t n
    buildSieveAux c d rem (n + 1) (t.set d n e)

theorem buildSieveAux_valid {cR : ℝ} {c : F128} {d : Nat} (hc : c.Encloses cR) :
    ∀ rem n t out, t.Valid cR d → n + rem ≤ 2 ^ d →
      buildSieveAux c d rem n t = some out → out.Valid cR d
  | 0, _, t, out, ht, _, h => by
    simp only [buildSieveAux, Option.some.injEq] at h; subst out; exact ht
  | rem + 1, n, t, out, ht, hlim, h => by
    simp only [buildSieveAux, bind, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, hrest⟩ := h
    have heV := makeFreqEntry_valid hc ht (by omega) he
    exact buildSieveAux_valid hc rem (n + 1) _ out
      (freqTree_set_valid ht (by omega) heV) (by omega) hrest

def buildSieve (c : F128) (d N : Nat) : Option FreqTree :=
  if N ≤ 2 ^ d then buildSieveAux c d (N - 1) 1 (FreqTree.empty d) else none

theorem buildSieve_valid {cR : ℝ} {c : F128} {d N : Nat} {out : FreqTree}
    (hc : c.Encloses cR) (h : buildSieve c d N = some out) : out.Valid cR d := by
  unfold buildSieve at h
  split at h
  · rename_i hle
    have h2d : 0 < 2 ^ d := Nat.two_pow_pos d
    exact buildSieveAux_valid hc (N - 1) 1 _ out (freqTree_empty_valid cR d) (by omega) h
  · cases h

/-! ### Fast Tree-Backed Mid-Log Coefficient Accumulator -/

private def addPowers128 (gap : F128) (v : C128) : List C128 → List C128
  | [] => []
  | c :: cs => C128.add c v :: addPowers128 gap (v.2.mul gap, (v.1.mul gap).neg) cs

private theorem length_addPowers128 (gap : F128) (v : C128) (cs : List C128) :
    (addPowers128 gap v cs).length = cs.length := by
  induction cs generalizing v <;> simp_all [addPowers128]

private theorem addPowers128_encloses {gap : F128} {g : ℝ} (hg : gap.Encloses g) :
    ∀ (cs : List C128) (v : C128) (z : ℂ) (f : Nat → ℂ),
      C128.Encloses v z →
      (∀ k < cs.length, C128.Encloses (cs.getD k C128.zero) (f k)) →
      ∀ k < cs.length, C128.Encloses ((addPowers128 gap v cs).getD k C128.zero)
        (f k + z * (-I * (g : ℂ)) ^ k)
  | [], _, _, _, _, _, k, hk => by simp at hk
  | c :: cs, v, z, f, hv, hc, k, hk => by
    cases k with
    | zero =>
      have h0 := hc 0 (by simp)
      simpa [addPowers128] using C128.add_encloses h0 hv
    | succ k =>
      have hv' : C128.Encloses (v.2.mul gap, (v.1.mul gap).neg) (z * (-I * (g : ℂ))) := by
        constructor
        · simpa [Complex.mul_re, Complex.mul_im] using F128.mul_encloses hv.2 hg
        · simpa [Complex.mul_re, Complex.mul_im] using F128.neg_encloses (F128.mul_encloses hv.1 hg)
      have hrec := addPowers128_encloses hg cs _ _ (fun j => f (j + 1)) hv'
        (fun j hj => by simpa using hc (j + 1) (by simpa using hj)) k (by simpa using hk)
      simpa [addPowers128, pow_succ', mul_assoc] using hrec

def accumBlockCoeffs (t : FreqTree) (d : Nat) (mu : F128) (deg start : Nat) :
    Nat → Option (List C128)
  | 0 => some (List.replicate deg C128.zero)
  | len + 1 => do
    let cs ← accumBlockCoeffs t d mu deg start len
    let e ← t.get d (start + len)
    return addPowers128 (e.lg.sub mu) e.val cs

theorem accumBlockCoeffs_encloses {cR muR : ℝ} {d : Nat} {t : FreqTree} {mu : F128}
    (ht : t.Valid cR d) (hmu : mu.Encloses muR) (deg start : Nat) :
    ∀ len cs, start + len ≤ 2 ^ d →
      accumBlockCoeffs t d mu deg start len = some cs →
      cs.length = deg ∧
      ∀ k < deg, C128.Encloses (cs.getD k C128.zero) (midCoeff cR muR start (start + len) k)
  | 0, cs, _, h => by
    simp only [accumBlockCoeffs, Option.some.injEq] at h; subst cs
    refine ⟨List.length_replicate, fun k hk => ?_⟩
    have hget : (List.replicate deg C128.zero).getD k C128.zero = C128.zero := by
      rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_replicate]
    rw [hget, midCoeff, Nat.add_zero, Ico_self, sum_empty]
    exact C128.zero_encloses
  | len + 1, cs, hlim, h => by
    simp only [accumBlockCoeffs, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨prev, hprev, e, he, rfl⟩ := h
    obtain ⟨hsz, hprevE⟩ := accumBlockCoeffs_encloses ht hmu deg start len prev (by omega) hprev
    have heV := ht.2 (start + len) (by omega) e he
    refine ⟨(length_addPowers128 ..).trans hsz, fun k hk => ?_⟩
    have hstep := addPowers128_encloses (F128.sub_encloses heV.2.1 hmu) prev e.val _
      (fun j => midCoeff cR muR start (start + len) j) heV.2.2.2
      (fun j hj => hprevE j (hsz ▸ hj)) k (hsz.symm ▸ hk)
    simpa only [midCoeff, ← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right start len)] using hstep

/-- Build a packed `MidBlock` directly from a valid `FreqTree`. -/
def buildMidBlock (t : FreqTree) (d first stop deg : Nat) (mu : F128) (truncRad : Nat) :
    Option MidBlock := do
  let cs ← accumBlockCoeffs t d mu deg first (stop - first)
  let xs := cs.map Prod.fst
  let ys := cs.map Prod.snd
  if fits128 B128_BOUND xs && fits128 B128_BOUND ys then
    some ⟨first, stop, deg, mu, truncRad,
      packVec128 B128_STRIDE B128_BOUND xs,
      packVec128 B128_STRIDE B128_BOUND ys⟩
  else none

theorem buildMidBlock_valid {cR maxDelta muR u : ℝ} {d first stop deg truncRad : Nat}
    {t : FreqTree} {mu : F128} {b : MidBlock}
    (ht : t.Valid cR d) (hmu : mu.Encloses muR)
    (hPos : 0 < first) (hLe : first ≤ stop) (hStopLim : stop ≤ 2 ^ d)
    (hDegPos : 0 < deg) (hDegLe : deg ≤ 128)
    (huSmall : u < deg + 1)
    (huSpread : ∀ n ∈ Ico first stop, maxDelta * |Real.log n - muR| ≤ u)
    (huRad : (stop - first : Nat) * DirichletInterpolation.radius u deg ≤ (truncRad : ℝ) / (Q : Nat))
    (h : buildMidBlock t d first stop deg mu truncRad = some b) :
    b.Valid cR maxDelta := by
  simp only [buildMidBlock, bind, Option.bind_eq_some_iff] at h
  obtain ⟨cs, hcs, hpack⟩ := h
  split at hpack
  · rename_i hfits
    simp only [Option.some.injEq] at hpack
    subst b
    simp only [Bool.and_eq_true] at hfits
    have hadd : first + (stop - first) = stop := Nat.add_sub_of_le hLe
    obtain ⟨hsz, hcsE⟩ := accumBlockCoeffs_encloses ht hmu deg first (stop - first) cs (by omega) hcs
    rw [hadd] at hcsE
    exact ⟨muR, hPos, hLe, hDegPos, hDegLe, hmu, ⟨u, huSmall, huSpread, huRad⟩,
      ⟨cs, hsz, hfits.1, hfits.2, rfl, rfl, hcsE⟩⟩
  · cases hpack

end Buthe.StageTwo.Opt
