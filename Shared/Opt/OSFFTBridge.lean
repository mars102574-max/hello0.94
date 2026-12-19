import Opt.OSFFTBridgeTheta
import Opt.OSFFTChunkedKernel

/-! # Unconditional Soundness Bridge for the Pure-`Init` 1-Mul Kronecker OS-FFT Kernel -/

namespace Buthe.StageTwo.Opt.OSBridge

open Complex Finset Native Enclosure Zeta.RiemannSiegel
open Buthe.StageTwo Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSChunked

set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 2400000

/-! ### 6. Soundness of `checkOneSampleDirect`, `extAndCheckTree`, and `checkOSWindow` -/

private theorem peel_eq_fun {α : Type} {v x : α} (hx : x = v) (f : α → Bool)
    (h : f v = true) : f x = true :=
  hx ▸ h

private theorem if_false_eq_true {c : Prop} [Decidable c] {e : Bool}
    (h : (if c then false else e) = true) : ¬c ∧ e = true := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; cases h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem not_bool_not_eq_true {b : Bool} (h : ¬((!b) = true)) : b = true := by
  cases b
  · exfalso; exact h rfl
  · rfl

open Lean Elab Tactic Meta in
local elab "peel_with " h:ident eqH:ident : tactic => withMainContext do
  let fvarId ← getFVarId h
  let eqId ← getFVarId eqH
  let ldecl ← fvarId.getDecl
  let ty := ldecl.type
  let some (_, lhs, _) := ty.eq? | throwError "not an equality: {ty}"
  match lhs.consumeMData with
  | .letE n t v b _ =>
    let eqTy := (← eqId.getDecl).type
    let some (_, x, _) := eqTy.eq? | throwError "not an eq: {eqTy}"
    let f := Expr.lam n t b .default
    let pf := mkApp6 (mkConst ``peel_eq_fun []) t v x (mkFVar eqId) f (mkFVar fvarId)
    let mvarId ← getMainGoal
    let (newId, mvarId) ← mvarId.note h.getId pf
    let mvarId ← mvarId.clear fvarId
    replaceMainGoal [mvarId]
    let _ := newId
  | _ => throwError "lhs is not a let/have: {lhs.ctorName} : {lhs}"

private theorem B48_eq_4096_Q48 : (B48 : ℝ) = 4096 * Q48R := by
  rw [Q48R_eq_pow48]
  have hB : B48 = 4096 * 2 ^ 48 := by unfold B48; decide
  rw [hB, Nat.cast_mul, Nat.cast_pow, show ((4096 : Nat) : ℝ) = 4096 from Nat.cast_ofNat,
    show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat]

private theorem n48Sub_val_of_abs_3000 {x y : Nat} (hx : |n48Val x| ≤ 2500) (hy : |n48Val y| ≤ 1500) :
    n48Val (n48Sub x y) = n48Val x - n48Val y := by
  unfold n48Val B48R at hx hy
  have h1 : -(2500 * Q48R) ≤ (x : ℝ) - (B48 : ℝ) := by
    have := (le_div_iff₀ Q48R_pos).mp (abs_le.mp hx).1; linarith
  have h2 : (y : ℝ) - (B48 : ℝ) ≤ 1500 * Q48R := by
    have := (div_le_iff₀ Q48R_pos).mp (abs_le.mp hy).2; linarith
  have hleR : (y : ℝ) ≤ ((x + B48 : Nat) : ℝ) := by
    rw [Nat.cast_add]; linarith only [h1, h2, B48_eq_4096_Q48, Q48R_pos]
  exact n48Sub_val (by exact_mod_cast hleR)

private theorem n48Add_val_of_abs_3000 {x y : Nat} (hx : |n48Val x| ≤ 2500) (hy : |n48Val y| ≤ 1500) :
    n48Val (n48Add x y) = n48Val x + n48Val y := by
  unfold n48Val B48R at hx hy
  have h1 : -(2500 * Q48R) ≤ (x : ℝ) - (B48 : ℝ) := by
    have := (le_div_iff₀ Q48R_pos).mp (abs_le.mp hx).1; linarith
  have h2 : -(1500 * Q48R) ≤ (y : ℝ) - (B48 : ℝ) := by
    have := (le_div_iff₀ Q48R_pos).mp (abs_le.mp hy).1; linarith
  have hleR : (B48 : ℝ) ≤ ((x + y : Nat) : ℝ) := by
    rw [Nat.cast_add]; linarith only [h1, h2, B48_eq_4096_Q48, Q48R_pos]
  exact n48Add_val (by exact_mod_cast hleR)

private theorem freqTree4_empty_get_none (d m : Nat) : (FreqTree4.empty d).get d m = none := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih => unfold FreqTree4.empty FreqTree4.get; split <;> exact ih _

private theorem if_else_eq_true {c a b : Bool} (h : (if c then a else b) = true) :
    (c = true ∧ a = true) ∨ (c = false ∧ b = true) := by
  cases c with
  | true => exact .inl ⟨rfl, h⟩
  | false => exact .inr ⟨rfl, h⟩

private theorem checkOneSampleDirect_destruct_eq {cIdx ν : Nat} {tp : WindowThetaPlan}
    {h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 : Nat}
    {orderSums : List (Nat × Nat)} {shBits wChunk : Nat} {chunks : List Nat}
    {wantNeg : Bool} {m : Nat}
    {wRaw wRe wIm : Nat} {dNeg : Bool} {dAbs δMag96 zMag48 : Nat} {rawC : CN48}
    {θ96 linMag quadMag phPos phNeg : Nat} {cs : CN48} {re1 msN48 : Nat} {msNeg : Bool}
    {msAbs rAbs iAbs amp48 phaseMulErr48 mainErr48 lazyBound : Nat}
    {tM96 T96 T48 s48 q48 invQ48 s96 p96 : Nat}
    (hwRaw : wRaw = Nat.land (Nat.shiftRight wChunk shBits) KRON_MASK264)
    (hwRe : wRe = Nat.land wRaw KRON_MASK88)
    (hwIm : wIm = Nat.shiftRight wRaw KRON_SUB)
    (hdNeg : dNeg = Nat.blt m cIdx)
    (hdAbs : dAbs = if dNeg then Nat.sub cIdx m else Nat.sub m cIdx)
    (hδMag96 : δMag96 = Nat.mul h96 dAbs)
    (hzMag48 : zMag48 = Nat.shiftRight (Nat.mul δMag96 halfDu96) 144)
    (hrawC : rawC = extractCombineOrders shBits kBaBc2 wRe wIm dNeg zMag48 0 false Q48 B48 B48 chunks orderSums)
    (hθ96 : θ96 = evalThetaFast96 tp dNeg δMag96)
    (hlinMag : linMag = Nat.shiftRight (Nat.mul halfDu96 δMag96) 96)
    (hquadMag : quadMag = Nat.mul halfAlpha96 (Nat.mul dAbs dAbs))
    (hphPos : phPos = if dNeg then Nat.add θ96 linMag else θ96)
    (hphNeg : phNeg = if dNeg then quadMag else Nat.add linMag quadMag)
    (hcs : cs = if Nat.ble phNeg phPos then cosSinPos48 (Nat.sub phPos phNeg) else cosSinNeg48 (Nat.sub phNeg phPos))
    (hre1 : re1 = n48Sub (n48Mul cs.re rawC.re) (n48Mul cs.im rawC.im))
    (hmsN48 : msN48 = n48Add re1 re1)
    (hmsNeg : msNeg = Nat.blt msN48 B48)
    (hmsAbs : msAbs = if msNeg then Nat.sub B48 msN48 else Nat.sub msN48 B48)
    (hrAbs : rAbs = if Nat.blt rawC.re B48 then Nat.sub B48 rawC.re else Nat.sub rawC.re B48)
    (hiAbs : iAbs = if Nat.blt rawC.im B48 then Nat.sub B48 rawC.im else Nat.sub rawC.im B48)
    (hamp48 : amp48 = Nat.add (Nat.add rAbs iAbs) Q48)
    (hphaseMulErr48 : phaseMulErr48 = Nat.add (Nat.shiftRight (Nat.mul amp48 (Nat.add tp.thetaErr48 256)) 47) 16)
    (hmainErr48 : mainErr48 = Nat.add baseErr48 phaseMulErr48)
    (hlazyBound : lazyBound = Nat.add (Nat.add mainErr48 (Nat.mul 3 tNegQuarterHi48)) errRS0_48)
    (htM96 : tM96 = if dNeg then Nat.sub tp.tc96 δMag96 else Nat.add tp.tc96 δMag96)
    (hT96 : T96 = Nat.shiftRight (Nat.mul tM96 invTwoPi96N) 96)
    (hT48 : T48 = Nat.shiftRight T96 48)
    (hs48 : s48 = Nat.sqrt (Nat.shiftLeft T48 48))
    (hq48 : q48 = Nat.sqrt (Nat.shiftLeft s48 48))
    (hinvQ48 : invQ48 = Nat.div (Nat.shiftLeft 1 96) q48)
    (hs96 : s96 = Nat.sqrt (Nat.shiftLeft T96 96))
    (hp96 : p96 = Nat.sub s96 (Nat.shiftLeft ν 96))
    (h : checkOneSampleDirect cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
      orderSums shBits wChunk chunks wantNeg m = true) :
    amp48 ≤ 1024 * Q48 ∧
    ((lazyBound < msAbs ∧ (msNeg == wantNeg) = true) ∨
     (0 < q48 ∧ ∃ corrB termB zN48,
       correctionN48 p96 = some corrB ∧
       termB = n48Mul corrB (Nat.add B48 invQ48) ∧
       zN48 = (if Nat.beq (Nat.land ν 1) 0 then n48Sub msN48 termB else n48Add msN48 termB) ∧
       Nat.add (Nat.add mainErr48 (Nat.shiftLeft 1 30)) errRS0_48 <
         (if Nat.blt zN48 B48 then Nat.sub B48 zN48 else Nat.sub zN48 B48) ∧
       (Nat.blt zN48 B48 == wantNeg) = true)) := by
  unfold checkOneSampleDirect at h
  peel_with h hwRaw; peel_with h hwRe; peel_with h hwIm
  peel_with h hdNeg; peel_with h hdAbs; peel_with h hδMag96; peel_with h hzMag48
  peel_with h hrawC; peel_with h hθ96; peel_with h hlinMag; peel_with h hquadMag
  peel_with h hphPos; peel_with h hphNeg; peel_with h hcs; peel_with h hre1
  peel_with h hmsN48; peel_with h hmsNeg; peel_with h hmsAbs
  peel_with h hrAbs; peel_with h hiAbs; peel_with h hamp48
  obtain ⟨hamp, h⟩ := if_false_eq_true h
  have hampLe : amp48 ≤ 1024 * Q48 := by
    have h1024 : Nat.shiftLeft 1024 48 = 1024 * Q48 := by decide
    refine Nat.le_of_not_lt fun hlt => hamp ?_
    have h2 : Nat.blt (1024 * Q48) amp48 = true := Nat.blt_eq.mpr hlt
    rw [← h1024] at h2; exact h2
  peel_with h hphaseMulErr48; peel_with h hmainErr48; peel_with h hlazyBound
  rcases if_else_eq_true h with ⟨hlazy, h1⟩ | ⟨_, h⟩
  · exact ⟨hampLe, .inl ⟨Nat.blt_eq.mp hlazy, h1⟩⟩
  · peel_with h htM96; peel_with h hT96; peel_with h hT48; peel_with h hs48; peel_with h hq48
    obtain ⟨hq0, h⟩ := if_false_eq_true h
    have hqPos : 0 < q48 := Nat.pos_of_ne_zero fun h0 => hq0 (Nat.beq_eq.mpr h0)
    peel_with h hinvQ48; peel_with h hs96; peel_with h hp96
    cases hcorr : correctionN48 p96 with
    | none => rw [hcorr] at h; cases h
    | some corrB =>
      rw [hcorr] at h; dsimp only at h
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      exact ⟨hampLe, .inr ⟨hqPos, corrB, n48Mul corrB (Nat.add B48 invQ48),
        (if Nat.beq (Nat.land ν 1) 0 then n48Sub msN48 (n48Mul corrB (Nat.add B48 invQ48))
         else n48Add msN48 (n48Mul corrB (Nat.add B48 invQ48))),
        rfl, rfl, rfl, Nat.blt_eq.mp h1, h2⟩⟩

private theorem n48Val_abs_eq (x : Nat) :
    let xNeg := Nat.blt x B48
    let xAbs := if xNeg then Nat.sub B48 x else Nat.sub x B48
    |n48Val x| = (xAbs : ℝ) / Q48R := by
  dsimp only; unfold n48Val
  by_cases hlt : x < B48
  · simp only [Nat.blt_eq.mpr hlt, ite_true]; rw [nat_sub_eq, Nat.cast_sub hlt.le, abs_div, abs_of_pos Q48R_pos]
    rw [abs_of_neg (by unfold B48R; linarith [show (x : ℝ) < B48 by exact_mod_cast hlt])]; unfold B48R; ring
  · have hb : Nat.blt x B48 = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
    simp only [hb, Bool.false_eq_true, ite_false]; rw [nat_sub_eq, Nat.cast_sub (Nat.le_of_not_lt hlt), abs_div, abs_of_pos Q48R_pos]
    rw [abs_of_nonneg (by unfold B48R; linarith [show (B48 : ℝ) ≤ x by exact_mod_cast (Nat.le_of_not_lt hlt)])]

private theorem sign_of_n48_bound {z : ℝ} {x bound : Nat} {wantNeg : Bool}
    (hdist : |z - n48Val x| ≤ (bound : ℝ) / Q48R)
    (hlt : bound < (if Nat.blt x B48 then Nat.sub B48 x else Nat.sub x B48))
    (hsign : (Nat.blt x B48 == wantNeg) = true) :
    if wantNeg then z < 0 else 0 < z := by
  have hwant : Nat.blt x B48 = wantNeg := by simpa using hsign
  have habs := n48Val_abs_eq x
  dsimp only at habs
  have hltR : (bound : ℝ) / Q48R < |n48Val x| := by
    rw [habs]; exact div_lt_div_of_pos_right (by exact_mod_cast hlt) Q48R_pos
  have hstrict : |z - n48Val x| < |n48Val x| := hdist.trans_lt hltR
  by_cases hneg : x < B48
  · have hb : Nat.blt x B48 = true := Nat.blt_eq.mpr hneg
    rw [hb] at hwant; subst hwant
    simp only [ite_true]
    have hxNeg : n48Val x < 0 := by
      unfold n48Val B48R
      exact div_neg_of_neg_of_pos (by linarith [show (x : ℝ) < B48 by exact_mod_cast hneg]) Q48R_pos
    rw [abs_of_neg hxNeg] at hstrict
    linarith [(abs_lt.mp hstrict).2]
  · have hb : Nat.blt x B48 = false := Bool.eq_false_iff.mpr fun hc => hneg (Nat.blt_eq.mp hc)
    rw [hb] at hwant; subst hwant
    simp only [Bool.false_eq_true, ite_false]
    have hgt : B48 < x := by
      simp only [hb, Bool.false_eq_true, ite_false] at hlt; rw [nat_sub_eq] at hlt; omega
    have hxPos : 0 < n48Val x := by
      unfold n48Val B48R
      exact div_pos (by linarith [show (B48 : ℝ) < x by exact_mod_cast hgt]) Q48R_pos
    rw [abs_of_pos hxPos] at hstrict
    linarith [(abs_lt.mp hstrict).1]

private theorem sum_bins_eq_Icc {α : Type*} [AddCommMonoid α] {K ν : Nat} {bins : Nat → Finset Nat}
    (hPart : (∀ k < K, ∀ n ∈ bins k, 1 ≤ n ∧ n ≤ ν) ∧
      (∀ k1 < K, ∀ k2 < K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
      (∀ n, 1 ≤ n → n ≤ ν → ∃ k < K, n ∈ bins k))
    (f : Nat → α) :
    ∑ k ∈ range K, ∑ n ∈ bins k, f n = ∑ n ∈ Finset.Icc 1 ν, f n := by
  have hdisj : Set.PairwiseDisjoint (↑(range K) : Set Nat) bins := by
    intro k1 hk1 k2 hk2 hne
    exact hPart.2.1 k1 (Finset.mem_range.mp hk1) k2 (Finset.mem_range.mp hk2) hne
  rw [← Finset.sum_biUnion hdisj]
  congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc]
  exact ⟨fun ⟨k, hk, hnk⟩ => hPart.1 k hk n hnk, fun ⟨h1, h2⟩ => hPart.2.2 n h1 h2⟩

private theorem sum_half_div_fact_le {R : Nat} (hR : R ≤ 8) :
    ∑ r ∈ range R, (1 / 2 : ℝ) ^ r / (Nat.factorial r : ℝ) ≤ 1.65 := by
  have h1 : ∑ r ∈ range R, (1 / 2 : ℝ) ^ r / (Nat.factorial r : ℝ) ≤
      ∑ r ∈ range 8, (1 / 2 : ℝ) ^ r / (Nat.factorial r : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hR) (fun _ _ _ => by positivity)
  have h2 : ∑ r ∈ range 8, (1 / 2 : ℝ) ^ r / (Nat.factorial r : ℝ) ≤ 1.65 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  exact h1.trans h2

private theorem sum_range_nat_le_28 {R : Nat} (hR : R ≤ 8) :
    ∑ r ∈ range R, (r : ℝ) ≤ 28 := by
  have h1 : ∑ r ∈ range R, (r : ℝ) ≤ ∑ r ∈ range 8, (r : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hR) (fun _ _ _ => by positivity)
  have h2 : ∑ r ∈ range 8, (r : ℝ) = 28 := by simp [Finset.sum_range_succ]; norm_num
  linarith

/-- Complete unconditional soundness of `checkOneSampleDirect` for ONE sample `m < cert.M`! -/
private theorem checkOneSampleDirect_sound {cert : OSWindowCert} {tp : WindowThetaPlan}
    {tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 : Nat}
    {orderSums : List (Nat × Nat)} {shBits wChunk : Nat} {chunks : List Nat}
    {wantNeg : Bool} {m : Nat}
    {bins : Nat → Finset Nat} {cRe cIm : Nat → Nat}
    {maxL1 maxConvErr48 taylorRad48 sieveErr48 : Nat}
    (hm : m < cert.M) (hShift : cert.tShift ≤ 80) (hduShift : cert.duShift ≤ 80)
    (hR1 : 1 ≤ cert.R) (hR8 : cert.R ≤ 8) (hK1 : 1 ≤ cert.K) (hKLe : cert.K ≤ 65536)
    (hM1 : 1 ≤ cert.M) (hMLe : cert.M ≤ 65536) (hcIdx : cert.cIdx < cert.M)
    (hν1 : 1 ≤ cert.ν) (hνLe : cert.ν ≤ 80000)
    (hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
    (hAlphaLe : Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96 ≤ 2 ^ 100)
    (htp : ThetaPlanValid cert tp)
    (hRS :
      let tR := gridPoint cert m
      let T := tR / (2 * Real.pi)
      16 ≤ T ∧ ⌊Real.sqrt T⌋₊ = cert.ν ∧
      T ^ (-(1 / 4) : ℝ) ≤ (tNegQuarterHi48 : ℝ) / Q48R ∧
      hardyZErrorBoundRS₀ tR ≤ (errRS0_48 : ℝ) / Q48R)
    (hBinsPart :
      (∀ k < cert.K, ∀ n ∈ bins k, 1 ≤ n ∧ n ≤ cert.ν) ∧
      (∀ k1 < cert.K, ∀ k2 < cert.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
      (∀ n, 1 ≤ n → n ≤ cert.ν → ∃ k < cert.K, n ∈ bins k))
    (hBinsGap : ∀ k < cert.K, ∀ n ∈ bins k,
      |Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)| ≤
        ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((n - 1 : Nat) : ℝ) / Q96R)
    (hmaxL1 : maxL1 ≤ Nat.shiftLeft 1000 30)
    (hmaxZ : Nat.add (Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
        (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)))
        (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)) 144) 2 ≤ Nat.shiftRight Q48 1)
    (hBaseEq : baseErr48 = Nat.add (Nat.add taylorRad48 (Nat.mul 6 maxConvErr48)) sieveErr48)
    (htayEq : taylorRad48 = Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1))
      (zPow48Hi (Nat.add (Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
        (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)))
        (Nat.shiftLeft cert.maxGap80 16)) 144) 2) cert.R Q48)) (factNat cert.R)) 4)
    (hsieveEq : sieveErr48 = Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
      (Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift) cert.ν)
        (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096)
    (hkBa : kBaBc2 = Nat.mul (Nat.mul (Nat.mul 2 cert.K) KRON_BA) KRON_BC)
    (hConvGe : 2 * cert.K * 2 ^ 18 + 1024 ≤ maxConvErr48 ∧ 9 * (maxL1 >>> 12) ≤ maxConvErr48)
    (hwChunk :
      let wRaw := Nat.land (Nat.shiftRight wChunk shBits) KRON_MASK264
      Nat.land wRaw KRON_MASK88 = ∑ k ∈ range cert.K, cRe (m + (cert.K - 1) - k) ∧
      Nat.shiftRight wRaw KRON_SUB = ∑ k ∈ range cert.K, cIm (m + (cert.K - 1) - k))
    (hLenC : chunks.length = cert.R) (hLenS : orderSums.length = cert.R)
    (hChunks : ∀ (r : Nat) (hr1 : r < chunks.length) (hr2 : r < orderSums.length),
      let raw264 := Nat.land (Nat.shiftRight chunks[r] shBits) KRON_MASK264
      let wRe := ∑ k ∈ range cert.K, cRe (m + (cert.K - 1) - k)
      let wIm := ∑ k ∈ range cert.K, cIm (m + (cert.K - 1) - k)
      let dec := decodeSlotCN48 kBaBc2 (orderSums[r]).1 (orderSums[r]).2 wRe wIm raw264
      let halfAlpha96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      let betaR := (halfAlpha96 : ℝ) / Q96R
      let target := expI (betaR * (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) ^ 2) *
        ∑ k ∈ range cert.K, expI (-(((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) * (k : ℝ) * (duR cert * hR cert)) *
          binTarget (tCenter cert) (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r
      ‖cn48Val dec - target‖ ≤ (maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range cert.K, binSieveErr (tCenter cert) (bins k) ∧
      ‖cn48Val dec‖ ≤ 1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R)
    (hCheck : checkOneSampleDirect cert.cIdx cert.ν tp
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))
      (Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
      (Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1)
      tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 orderSums shBits wChunk chunks wantNeg m = true) :
    if wantNeg then Zeta.hardyZ (gridPoint cert m) < 0 else 0 < Zeta.hardyZ (gridPoint cert m) := by
  set h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
  set du96 := Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)
  set halfDu96 := Nat.shiftRight du96 1
  set alpha96 := Nat.shiftRight (Nat.mul du96 h96) 96
  set halfAlpha96 := Nat.shiftRight alpha96 1
  set maxGap96 := Nat.shiftLeft cert.maxGap80 16
  set tR : ℝ := gridPoint cert m
  set tcR : ℝ := tCenter cert
  set dInt : ℝ := (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ)
  set δR : ℝ := dInt * hR cert
  set betaR : ℝ := (halfAlpha96 : ℝ) / Q96R
  set dNeg := Nat.blt m cert.cIdx
  set dAbs := if dNeg then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx
  set δMag96 := Nat.mul h96 dAbs
  set zMag48 := Nat.shiftRight (Nat.mul δMag96 halfDu96) 144
  set zR : ℝ := δR * (duR cert / 2)
  have htEq : tR = tcR + δR := gridPoint_eq_tCenter_add cert m
  have hh96R : (h96 : ℝ) / Q96R = hR cert := by
    dsimp only [h96]; unfold hR Q96R
    rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow]
    have hpow : ((2 ^ 96 : Nat) : ℝ) = (2 : ℝ) ^ cert.tShift * (2 : ℝ) ^ (96 - cert.tShift) := by
      rw [← pow_add, show cert.tShift + (96 - cert.tShift) = 96 by clear * - hShift; omega]; norm_cast
    rw [hpow, Nat.cast_ofNat, mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), Nat.cast_pow, Nat.cast_ofNat]
  have hdu96R : (du96 : ℝ) / Q96R = duR cert := by
    dsimp only [du96]; unfold duR Q96R
    rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow]
    have hpow : ((2 ^ 96 : Nat) : ℝ) = (2 : ℝ) ^ cert.duShift * (2 : ℝ) ^ (96 - cert.duShift) := by
      rw [← pow_add, show cert.duShift + (96 - cert.duShift) = 96 by clear * - hduShift; omega]; norm_cast
    rw [hpow, Nat.cast_ofNat, mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), Nat.cast_pow, Nat.cast_ofNat]
  have hduEven : du96 = 2 * halfDu96 := by
    dsimp only [halfDu96, du96]; rw [nat_shiftRight_div, pow_one, nat_shiftLeft_mul, nat_sub_eq]
    have h2 : 2 ^ (96 - cert.duShift) = 2 * 2 ^ (95 - cert.duShift) := by
      rw [← pow_succ', show 95 - cert.duShift + 1 = 96 - cert.duShift by clear * - hduShift; omega]
    rw [h2, ← mul_assoc, mul_comm cert.duNum 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hhalfDuR : (halfDu96 : ℝ) / Q96R = duR cert / 2 := by
    rw [← hdu96R, hduEven, Nat.cast_mul]; push_cast; ring
  have hdAbsR : (dAbs : ℝ) = |dInt| ∧ dInt = if dNeg then -|dInt| else |dInt| := by
    dsimp only [dAbs, dNeg, dInt]
    by_cases hlt : m < cert.cIdx
    · simp only [Nat.blt_eq.mpr hlt, ite_true]; rw [nat_sub_eq, Nat.cast_sub hlt.le]
      simp only [Int.cast_sub, Int.cast_natCast]
      have hneg : (m : ℝ) - (cert.cIdx : ℝ) < 0 := by
        have : (m : ℝ) < (cert.cIdx : ℝ) := by exact_mod_cast hlt
        linarith
      rw [abs_of_neg hneg]; constructor <;> ring
    · have hb : Nat.blt m cert.cIdx = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
      simp only [hb, Bool.false_eq_true, ite_false]; rw [nat_sub_eq, Nat.cast_sub (Nat.le_of_not_lt hlt)]
      simp only [Int.cast_sub, Int.cast_natCast]
      have hnn : 0 ≤ (m : ℝ) - (cert.cIdx : ℝ) := by
        have : (cert.cIdx : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hlt)
        linarith
      rw [abs_of_nonneg hnn]; exact ⟨rfl, rfl⟩
  have hδMagR : (δMag96 : ℝ) / Q96R = |δR| := by
    dsimp only [δMag96, δR]; rw [nat_mul_eq, Nat.cast_mul, mul_div_right_comm,
      hh96R, hdAbsR.1, abs_mul, abs_of_nonneg (show 0 ≤ hR cert by unfold hR; positivity)]; ring
  have hδSign : δR = if dNeg then -|δR| else |δR| := by
    dsimp only [δR]
    have hh0 : 0 ≤ hR cert := by unfold hR; positivity
    rw [abs_mul, abs_of_nonneg hh0]
    cases hd : dNeg
    · simp only [Bool.false_eq_true, ite_false]
      have := hdAbsR.2; simp only [hd, Bool.false_eq_true, ite_false] at this; rw [← this]
    · simp only [ite_true]
      have := hdAbsR.2; simp only [hd, ite_true] at this; rw [← neg_mul, ← this]
  have hzSign : zR = if dNeg then -|zR| else |zR| := by
    dsimp only [zR]
    have hdu0 : 0 ≤ duR cert / 2 := by unfold duR; positivity
    rw [abs_mul, abs_of_nonneg hdu0]
    cases hd : dNeg
    · simp only [Bool.false_eq_true, ite_false]
      have := hδSign; simp only [hd, Bool.false_eq_true, ite_false] at this; rw [← this]
    · simp only [ite_true]
      have := hδSign; simp only [hd, ite_true] at this; rw [← neg_mul, ← this]
  have hdAbsMax : dAbs ≤ max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx) := by
    dsimp only [dAbs, dNeg]; split_ifs with hlt
    · rw [nat_sub_eq]; exact le_trans (Nat.sub_le _ _) (le_max_left _ _)
    · rw [nat_sub_eq, nat_sub_eq, nat_sub_eq]; exact le_trans (Nat.sub_le_sub_right (Nat.le_sub_one_of_lt hm) _) (le_max_right _ _)
  have hδMagMax : δMag96 ≤ Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)) := by
    dsimp only [δMag96]; simp only [nat_mul_eq]; exact Nat.mul_le_mul_left h96 hdAbsMax
  have hzMagLeN : zMag48 + 2 ≤ Q48 / 2 := by
    have h1 : zMag48 ≤ Nat.shiftRight (Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx))) halfDu96) 144 := by
      dsimp only [zMag48]; rw [nat_shiftRight_div, nat_shiftRight_div, nat_mul_eq, nat_mul_eq]
      exact Nat.div_le_div_right (Nat.mul_le_mul_right halfDu96 hδMagMax)
    have h2 : Nat.shiftRight Q48 1 = Q48 / 2 := by rw [nat_shiftRight_div]; rfl
    rw [nat_add_eq, h2] at hmaxZ; omega
  have hzMagErr : |((zMag48 : ℝ) / Q48R) - (|zR|)| ≤ 1 / Q48R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul δMag96 halfDu96) 144
    have hpow : ((2 ^ 144 : Nat) : ℝ) * Q48R = Q96R * Q96R := by
      rw [Q48R_eq_pow48, Q96R_eq_pow96, Nat.cast_pow, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat,
        ← pow_add, ← pow_add]
    have hzAbs : |zR| = ((Nat.mul δMag96 halfDu96 : Nat) : ℝ) / (Q96R * Q96R) := by
      dsimp only [zR]; rw [abs_mul, abs_of_nonneg (show 0 ≤ duR cert / 2 by unfold duR; positivity), ← hδMagR, ← hhalfDuR,
        nat_mul_eq, Nat.cast_mul]; ring
    have heq : (zMag48 : ℝ) / Q48R - |zR| =
        ((zMag48 : ℝ) - ((Nat.mul δMag96 halfDu96 : Nat) : ℝ) / ((2 ^ 144 : Nat) : ℝ)) / Q48R := by
      rw [hzAbs, ← hpow, sub_div, div_div]
    rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hsh Q48R_pos.le
  have hzMagLe : (zMag48 : ℝ) / Q48R ≤ 1 / 2 := by
    rw [div_le_div_iff₀ Q48R_pos (by norm_num : (0 : ℝ) < 2), one_mul]
    have : zMag48 * 2 ≤ Q48 := by unfold Q48 at hzMagLeN ⊢; omega
    unfold Q48R; exact_mod_cast this
  have hzLe : |zR| ≤ 1 / 2 := by
    have h1 : (zMag48 : ℝ) / Q48R + 1 / Q48R ≤ 1 / 2 := by
      rw [← add_div, div_le_div_iff₀ Q48R_pos (by norm_num : (0 : ℝ) < 2), one_mul]
      have : (zMag48 + 1) * 2 ≤ Q48 := by unfold Q48 at hzMagLeN ⊢; omega
      unfold Q48R; exact_mod_cast this
    linarith [(abs_le.mp hzMagErr).1]
  -- Step 1: Destruct `checkOneSampleDirect` in O(1) (opaque `set` bindings, ZERO `let` unfolding) and extract `rawC` error!
  set wRaw := Nat.land (Nat.shiftRight wChunk shBits) KRON_MASK264
  set wRe := Nat.land wRaw KRON_MASK88
  set wIm := Nat.shiftRight wRaw KRON_SUB
  let rawC := extractCombineOrders shBits kBaBc2 wRe wIm dNeg zMag48 0 false Q48 B48 B48 chunks orderSums
  let θ96 := evalThetaFast96 tp dNeg δMag96
  let linMag := Nat.shiftRight (Nat.mul halfDu96 δMag96) 96
  let quadMag := Nat.mul halfAlpha96 (Nat.mul dAbs dAbs)
  let phPos := if dNeg then Nat.add θ96 linMag else θ96
  let phNeg := if dNeg then quadMag else Nat.add linMag quadMag
  let cs := if Nat.ble phNeg phPos then cosSinPos48 (Nat.sub phPos phNeg) else cosSinNeg48 (Nat.sub phNeg phPos)
  let re1 := n48Sub (n48Mul cs.re rawC.re) (n48Mul cs.im rawC.im)
  let msN48 := n48Add re1 re1
  let msNeg := Nat.blt msN48 B48
  let msAbs := if msNeg then Nat.sub B48 msN48 else Nat.sub msN48 B48
  let rAbs := if Nat.blt rawC.re B48 then Nat.sub B48 rawC.re else Nat.sub rawC.re B48
  let iAbs := if Nat.blt rawC.im B48 then Nat.sub B48 rawC.im else Nat.sub rawC.im B48
  let amp48 := Nat.add (Nat.add rAbs iAbs) Q48
  let phaseMulErr48 := Nat.add (Nat.shiftRight (Nat.mul amp48 (Nat.add tp.thetaErr48 256)) 47) 16
  let mainErr48 := Nat.add baseErr48 phaseMulErr48
  let lazyBound := Nat.add (Nat.add mainErr48 (Nat.mul 3 tNegQuarterHi48)) errRS0_48
  let tM96 := if dNeg then Nat.sub tp.tc96 δMag96 else Nat.add tp.tc96 δMag96
  let T96 := Nat.shiftRight (Nat.mul tM96 invTwoPi96N) 96
  let T48 := Nat.shiftRight T96 48
  let s48 := Nat.sqrt (Nat.shiftLeft T48 48)
  let q48 := Nat.sqrt (Nat.shiftLeft s48 48)
  let invQ48 := Nat.div (Nat.shiftLeft 1 96) q48
  let s96 := Nat.sqrt (Nat.shiftLeft T96 96)
  let p96 := Nat.sub s96 (Nat.shiftLeft cert.ν 96)
  obtain ⟨hampLe, hBranch⟩ := checkOneSampleDirect_destruct_eq
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hCheck
  set targets : Nat → ℂ := fun r =>
    expI (betaR * dInt ^ 2) *
      ∑ k ∈ range cert.K, expI (-dInt * (k : ℝ) * (duR cert * hR cert)) *
        binTarget tcR (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r
  set sumTarget : ℂ := ∑ r ∈ range cert.R, ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) * targets r
  set ordErr : ℝ := (maxConvErr48 : ℝ) / Q48R + ∑ k ∈ range cert.K, binSieveErr tcR (bins k)
  have hmaxL1Le : (maxL1 : ℝ) / Q30R ≤ 1000 := by
    rw [div_le_iff₀ Q30R_pos]
    have : (maxL1 : ℝ) ≤ ((Nat.shiftLeft 1000 30 : Nat) : ℝ) := by exact_mod_cast hmaxL1
    rw [nat_shiftLeft_mul] at this; unfold Q30R; push_cast at this ⊢; linarith
  have hord0 : 0 ≤ ordErr := by
    have htc0 : 0 ≤ tcR := by dsimp only [tcR]; unfold tCenter gridPoint; positivity
    dsimp only [ordErr]
    exact add_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ => by unfold binSieveErr; exact Finset.sum_nonneg fun n _ => by positivity)
  have hrawErr0 := extractCombineOrders_spec hzSign hzLe hzMagErr hzMagLe
    chunks 0 false Q48 B48 B48 orderSums targets (fun _ => ordErr) ((maxL1 : ℝ) / Q30R)
    (by omega) (by omega) (by positivity) hmaxL1Le
    (fun _ _ => hord0)
    (by simp [n48Val_B48]) (by simp [n48Val_B48])
    (by simp) (by rw [div_self Q48R_pos.ne']; norm_num)
    (fun i hi hi2 => by
      have hc := hChunks i hi hi2
      simpa only [Nat.zero_add, wRe, wIm, hwChunk.1, hwChunk.2, targets, ordErr, tcR, dInt, betaR, halfAlpha96, alpha96, du96, h96] using hc)
  have hrawErr : ‖cn48Val rawC - sumTarget‖ ≤
      1.65 * ordErr + (112 * (1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R) + 12) / Q48R := by
    have hzero : cn48Val ⟨B48, B48⟩ = 0 := by apply Complex.ext <;> simp [n48Val_B48]
    simp only [hzero, zero_add, hLenC] at hrawErr0
    have hwReEq : wRe = ∑ k ∈ range cert.K, cRe (m + (cert.K - 1) - k) := hwChunk.1
    have hwImEq : wIm = ∑ k ∈ range cert.K, cIm (m + (cert.K - 1) - k) := hwChunk.2
    have hrawEq : rawC = extractCombineOrders shBits kBaBc2
        (∑ k ∈ range cert.K, cRe (m + (cert.K - 1) - k))
        (∑ k ∈ range cert.K, cIm (m + (cert.K - 1) - k))
        dNeg zMag48 0 false Q48 B48 B48 chunks orderSums := by
      dsimp only [rawC]; rw [hwReEq, hwImEq]
    rw [hrawEq]
    refine hrawErr0.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hA : (∑ r ∈ range cert.R, |zR| ^ r / (Nat.factorial r : ℝ)) * ordErr ≤ 1.65 * ordErr := by
      have hsum : ∑ r ∈ range cert.R, |zR| ^ r / (Nat.factorial r : ℝ) ≤ 1.65 :=
        (Finset.sum_le_sum fun r _ => div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hzLe r) (Nat.cast_nonneg _)).trans
          (sum_half_div_fact_le hR8)
      exact mul_le_mul_of_nonneg_right hsum hord0
    have hB : ∑ r ∈ range cert.R, (4 * (r : ℝ) * (1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R) + 1.42) / Q48R ≤
        (112 * (1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R) + 12) / Q48R := by
      rw [← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsr := sum_range_nat_le_28 hR8
      have hR_le : (cert.R : ℝ) ≤ 8 := by exact_mod_cast hR8
      have hpos : 0 ≤ 1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R := by positivity
      have h1 : 4 * (∑ r ∈ range cert.R, (r : ℝ)) * (1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R) ≤
          112 * (1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R) := by
        calc _ ≤ (4 * 28) * (1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R) := mul_le_mul_of_nonneg_right (by linarith) hpos
          _ = 112 * _ := by ring
      linarith
    exact add_le_add hA hB
  -- Step 2: Taylor approximation `headSumC` vs `expI (-δR*(duR/2) - betaR*dInt^2) * sumTarget`!
  have hmaxDeltaLe : Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)) ≤ 2 ^ 114 := by
    have hmulLe : Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx))) halfDu96 <
        (2 ^ 47) * (2 ^ 144) := by
      have hq : Nat.shiftRight Q48 1 = 2 ^ 47 := by unfold Q48; decide
      rw [hq, nat_add_eq, nat_shiftRight_div] at hmaxZ
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mp (by omega)
    have hmul2 : Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx))) (2 ^ 77) <
        2 ^ 114 * 2 ^ 77 := by
      have h1 : Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx))) (2 ^ 77) ≤
          Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx))) halfDu96 := by
        simp only [nat_mul_eq]; exact Nat.mul_le_mul_left _ hHalfDuLb
      have h2 : (2 ^ 47 : Nat) * 2 ^ 144 = 2 ^ 114 * 2 ^ 77 := by decide
      rw [← h2]; exact lt_of_le_of_lt h1 hmulLe
    simp only [nat_mul_eq] at hmul2
    exact (Nat.lt_of_mul_lt_mul_right hmul2).le
  have htayBound :
      ‖BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1) -
        expI (-zR - betaR * dInt ^ 2) * sumTarget‖ ≤ (taylorRad48 : ℝ) / (2 * Q48R) := by
    rw [headSumC_eq_sum_dirTerm, ← sum_bins_eq_Icc hBinsPart]
    -- Rewrite `expI (-zR - betaR * dInt^2) * sumTarget` as a double sum over bins `k` and `n ∈ bins k`:
    have hsumTargetEq : expI (-zR - betaR * dInt ^ 2) * sumTarget =
        ∑ k ∈ range cert.K, ∑ n ∈ bins k,
          dirTerm tcR n * expI (-δR * (duR cert / 2 + (k : ℝ) * duR cert)) *
            ∑ r ∈ range cert.R, (-Complex.I * ((δR * (Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ) := by
      dsimp only [sumTarget, targets]
      rw [Finset.mul_sum]
      have hstep1 : ∀ r ∈ range cert.R,
          expI (-zR - betaR * dInt ^ 2) * (((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) *
            (expI (betaR * dInt ^ 2) * ∑ k ∈ range cert.K, expI (-dInt * (k : ℝ) * (duR cert * hR cert)) *
              binTarget tcR (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r)) =
          ∑ k ∈ range cert.K, ∑ n ∈ bins k,
            dirTerm tcR n * expI (-δR * (duR cert / 2 + (k : ℝ) * duR cert)) *
              ((-Complex.I * ((δR * (Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ)) := by
        intro r _
        have hcancel : expI (-zR - betaR * dInt ^ 2) * expI (betaR * dInt ^ 2) = expI (-zR) := by
          rw [← expI_add]; exact congrArg expI (by ring)
        rw [show expI (-zR - betaR * dInt ^ 2) * (((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) *
            (expI (betaR * dInt ^ 2) * ∑ k ∈ range cert.K, expI (-dInt * (k : ℝ) * (duR cert * hR cert)) *
              binTarget tcR (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r)) =
            (expI (-zR - betaR * dInt ^ 2) * expI (betaR * dInt ^ 2)) *
              ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) *
              ∑ k ∈ range cert.K, expI (-dInt * (k : ℝ) * (duR cert * hR cert)) *
                binTarget tcR (duR cert / 2) (duR cert / 2 + (k : ℝ) * duR cert) (bins k) r by ring,
          hcancel, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold binTarget; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hhdPosR : (duR cert / 2 : ℝ) ≠ 0 := by
          rw [← hhalfDuR]
          have : (0 : ℝ) < halfDu96 := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hHalfDuLb)
          exact (div_pos this Q96R_pos).ne'
        have hphase : expI (-zR) * expI (-dInt * (k : ℝ) * (duR cert * hR cert)) =
            expI (-δR * (duR cert / 2 + (k : ℝ) * duR cert)) := by
          rw [← expI_add]; exact congrArg expI (by dsimp only [zR, δR]; ring)
        have hpow : (-Complex.I * (zR : ℂ)) ^ r * (((Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) / (duR cert / 2) : ℝ) : ℂ) ^ r =
            (-Complex.I * ((δR * (Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) : ℝ) : ℂ)) ^ r := by
          rw [← mul_pow]; refine congrArg (· ^ r) ?_
          rw [mul_assoc, ← Complex.ofReal_mul]
          refine congrArg (-Complex.I * ·) (congrArg Complex.ofReal ?_)
          dsimp only [zR]; rw [mul_assoc, mul_div_cancel₀ _ hhdPosR]
        calc expI (-zR) * ((-Complex.I * (zR : ℂ)) ^ r / (Nat.factorial r : ℂ)) *
              (expI (-dInt * (k : ℝ) * (duR cert * hR cert)) *
                (dirTerm tcR n * (((Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) / (duR cert / 2) : ℝ) : ℂ) ^ r))
            = dirTerm tcR n * (expI (-zR) * expI (-dInt * (k : ℝ) * (duR cert * hR cert))) *
                (((-Complex.I * (zR : ℂ)) ^ r * (((Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) / (duR cert / 2) : ℝ) : ℂ) ^ r) /
                  (Nat.factorial r : ℂ)) := by ring
          _ = _ := by rw [hphase, hpow]
      rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.mul_sum]
    rw [hsumTargetEq, ← Finset.sum_sub_distrib]
    set maxGapZ48 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx))) maxGap96) 144) 2
    have htermB : ∀ k ∈ range cert.K,
        ‖∑ n ∈ bins k, dirTerm tR n - ∑ n ∈ bins k,
          dirTerm tcR n * expI (-δR * (duR cert / 2 + (k : ℝ) * duR cert)) *
            ∑ r ∈ range cert.R, (-Complex.I * ((δR * (Real.log n - (duR cert / 2 + (k : ℝ) * duR cert)) : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ)‖ ≤
        ∑ n ∈ bins k, (1 / Real.sqrt n) * (((maxGapZ48 : ℝ) / Q48R) ^ cert.R / (Nat.factorial cert.R : ℝ)) := by
      intro k hk
      have hkLt : k < cert.K := Finset.mem_range.mp hk
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hnB := hBinsPart.1 k hkLt n hn
      set uk := duR cert / 2 + (k : ℝ) * duR cert
      set ξ := Real.log n - uk
      have hdirSplit : dirTerm tR n = dirTerm tcR n * expI (-δR * uk) * expI (-δR * ξ) := by
        unfold dirTerm; rw [htEq, mul_assoc, mul_assoc, ← expI_add, ← expI_add]
        exact congrArg (((1 / Real.sqrt n : ℝ) : ℂ) * ·) (congrArg expI (by dsimp only [ξ]; ring))
      rw [hdirSplit, ← mul_sub, norm_mul, norm_mul, norm_dirTerm tcR hnB.1, norm_expI, mul_one]
      have hξ := hBinsGap k hkLt n hn
      have hargLe : |δR * ξ| ≤ (maxGapZ48 : ℝ) / Q48R := by
        rw [abs_mul]
        have hδLe : |δR| ≤ ((Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)) : Nat) : ℝ) / Q96R := by
          rw [← hδMagR]; exact div_le_div_of_nonneg_right (by exact_mod_cast hδMagMax) Q96R_pos.le
        have hδ18 : |δR| ≤ ((2 ^ 114 : Nat) : ℝ) / Q96R :=
          hδLe.trans (div_le_div_of_nonneg_right (by exact_mod_cast hmaxDeltaLe) Q96R_pos.le)
        have hA : |δR| * ((maxGap96 : ℝ) / Q96R) ≤
            (((Nat.shiftRight (Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx))) maxGap96) 144 : Nat) : ℝ) + 1) / Q48R := by
          have hsh := (nat_shiftRight_bounds (Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx))) maxGap96) 144).2
          have hpow : ((2 ^ 144 : Nat) : ℝ) * Q48R = Q96R * Q96R := by
            rw [Q48R_eq_pow48, Q96R_eq_pow96, Nat.cast_pow, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat,
              ← pow_add, ← pow_add]
          have h1 : |δR| * ((maxGap96 : ℝ) / Q96R) ≤
              ((Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx))) maxGap96 : Nat) : ℝ) / (Q96R * Q96R) := by
            rw [nat_mul_eq, Nat.cast_mul, mul_div_mul_comm]
            exact mul_le_mul_of_nonneg_right hδLe (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le)
          rw [← hpow, ← div_div] at h1
          exact h1.trans (div_le_div_of_nonneg_right hsh.le Q48R_pos.le)
        have hB : |δR| * (64 * ((n - 1 : Nat) : ℝ) / Q96R) ≤ 1 / Q48R := by
          have hnR : ((n - 1 : Nat) : ℝ) ≤ 80000 := by exact_mod_cast (show n - 1 ≤ 80000 by clear * - hnB hνLe; omega)
          calc |δR| * (64 * ((n - 1 : Nat) : ℝ) / Q96R)
              ≤ (((2 ^ 114 : Nat) : ℝ) / Q96R) * (64 * 80000 / Q96R) :=
                mul_le_mul hδ18 (div_le_div_of_nonneg_right (by linarith) Q96R_pos.le) (by positivity) (by positivity)
            _ = (((2 : ℝ) ^ 18) * (64 * 80000)) / Q96R := by
                rw [Q96R_eq_pow96, Nat.cast_pow, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat,
                  show (114 : Nat) = 18 + 96 by rfl, pow_add, mul_div_cancel_right₀ _ (by positivity)]
                ring
            _ ≤ 1 / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
        have hsum : |δR| * |ξ| ≤ |δR| * ((maxGap96 : ℝ) / Q96R) + |δR| * (64 * ((n - 1 : Nat) : ℝ) / Q96R) := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left hξ (abs_nonneg _)
        have hmgEq : (maxGapZ48 : ℝ) / Q48R =
            (((Nat.shiftRight (Nat.mul (Nat.mul h96 (max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx))) maxGap96) 144 : Nat) : ℝ) + 1) / Q48R + 1 / Q48R := by
          dsimp only [maxGapZ48]; rw [nat_add_eq, Nat.cast_add, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat]; ring
        linarith
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have htb := exp_neg_I_taylor_bound cert.R (δR * ξ)
      have hrew : expI (-δR * ξ) = Complex.exp (-Complex.I * ((δR * ξ : ℝ) : ℂ)) := by
        unfold expI; exact congrArg Complex.exp (by push_cast; ring)
      rw [hrew]
      exact htb.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hargLe cert.R) (Nat.cast_nonneg _))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum htermB).trans ?_)
    rw [sum_bins_eq_Icc hBinsPart, ← Finset.sum_mul]
    have hsumSq : ∑ n ∈ Finset.Icc 1 cert.ν, (1 : ℝ) / Real.sqrt n ≤ 2 * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) := by
      have h1 := sum_inv_sqrt_le cert.ν
      have h2 : Real.sqrt cert.ν ≤ ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) := by
        have hlt : cert.ν < (Nat.sqrt cert.ν + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt cert.ν
        have hR : (cert.ν : ℝ) ≤ (((Nat.sqrt cert.ν + 1 : Nat) : ℝ)) ^ 2 := by exact_mod_cast hlt.le
        rw [nat_add_eq]; exact (Real.sqrt_le_sqrt hR).trans (by rw [Real.sqrt_sq (Nat.cast_nonneg _)])
      linarith
    have hzPow : ((maxGapZ48 : ℝ) / Q48R) ^ cert.R ≤ (zPow48Hi maxGapZ48 cert.R Q48 : ℝ) / Q48R := by
      have h := zPow48Hi_ge maxGapZ48 cert.R Q48 1 ((maxGapZ48 : ℝ) / Q48R)
        (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) le_rfl (by norm_num) (by rw [show (Q48 : ℝ) / Q48R = 1 from div_self Q48R_pos.ne'])
      simpa only [one_mul] using h
    calc (∑ n ∈ Finset.Icc 1 cert.ν, (1 : ℝ) / Real.sqrt n) * (((maxGapZ48 : ℝ) / Q48R) ^ cert.R / (Nat.factorial cert.R : ℝ))
        ≤ (2 * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ)) * (((zPow48Hi maxGapZ48 cert.R Q48 : ℝ) / Q48R) / (Nat.factorial cert.R : ℝ)) :=
          mul_le_mul hsumSq (div_le_div_of_nonneg_right hzPow (Nat.cast_nonneg _)) (div_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) _) (Nat.cast_nonneg _)) (mul_nonneg zero_le_two (Nat.cast_nonneg _))
      _ = ((4 * (Nat.add (Nat.sqrt cert.ν) 1 : ℝ) * (zPow48Hi maxGapZ48 cert.R Q48 : ℝ)) / (factNat cert.R : ℝ)) / (2 * Q48R) := by
          rw [factNat_eq]; ring
      _ ≤ (taylorRad48 : ℝ) / (2 * Q48R) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hfacPos : 0 < factNat cert.R := by rw [factNat_eq]; exact Nat.factorial_pos _
          set numTay := Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) (zPow48Hi maxGapZ48 cert.R Q48)
          have hd := (abs_le.mp (abs_nat_div_sub_le numTay (factNat cert.R) hfacPos)).1
          have hnum : (numTay : ℝ) = 4 * (Nat.add (Nat.sqrt cert.ν) 1 : ℝ) * (zPow48Hi maxGapZ48 cert.R Q48 : ℝ) := by
            dsimp only [numTay]; simp only [nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat]
          have htay2 : taylorRad48 = numTay / factNat cert.R + 4 := htayEq
          rw [← hnum, htay2, Nat.cast_add, show ((4 : Nat) : ℝ) = 4 from Nat.cast_ofNat]
          linarith only [hd]
  -- Step 3: Compare `2 * ‖rawC - sumTarget‖ + 2 * ‖headSumC - expI(...) * sumTarget‖ ≤ baseErr48 / Q48R`!
  have hsieveBound : 3.3 * ∑ k ∈ range cert.K, binSieveErr tcR (bins k) ≤ (sieveErr48 : ℝ) / Q48R := by
    have hsum : ∑ k ∈ range cert.K, binSieveErr tcR (bins k) =
        ∑ n ∈ Finset.Icc 1 cert.ν, (920 / Q48R + 130 * (tcR + 1) * Real.sqrt n / Q96R) := by
      unfold binSieveErr; exact sum_bins_eq_Icc hBinsPart _
    rw [hsum]
    have hsqNu : ∀ n ∈ Finset.Icc 1 cert.ν, Real.sqrt n ≤ ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) := by
      intro n hn
      have hnLe : (n : ℝ) ≤ (cert.ν : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      have hlt : cert.ν < (Nat.sqrt cert.ν + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt cert.ν
      have hR : (cert.ν : ℝ) ≤ (((Nat.sqrt cert.ν + 1 : Nat) : ℝ)) ^ 2 := by exact_mod_cast hlt.le
      rw [nat_add_eq]; exact (Real.sqrt_le_sqrt (hnLe.trans hR)).trans (by rw [Real.sqrt_sq (Nat.cast_nonneg _)])
    have htcGe100 : 100 ≤ tcR := htp.ht0Ge100.trans (gridPoint_mono cert (Nat.zero_le _))
    set tcInt := Nat.shiftRight (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift
    have htcInt : tcR < (tcInt : ℝ) + 1 ∧ (tcInt : ℝ) ≤ tcR := by
      have hb := nat_shiftRight_bounds (Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)) cert.tShift
      have htcD : tcR = ((Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum) : Nat) : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ) := by
        dsimp only [tcR]; unfold tCenter gridPoint; simp only [nat_add_eq, nat_mul_eq]
      rw [htcD]; exact ⟨hb.2, hb.1⟩
    have htc1 : tcR + 1 ≤ 1.03 * (tcInt : ℝ) := by linarith
    have htermLe : ∑ n ∈ Finset.Icc 1 cert.ν, (920 / Q48R + 130 * (tcR + 1) * Real.sqrt n / Q96R) ≤
        (cert.ν : ℝ) * (920 / Q48R) + (cert.ν : ℝ) * (130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R) := by
      calc _ ≤ ∑ _n ∈ Finset.Icc 1 cert.ν, (920 / Q48R + 130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R) := by
            refine Finset.sum_le_sum fun n hn => add_le_add le_rfl ?_
            refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
            exact mul_le_mul (by linarith) (hsqNu n hn) (Real.sqrt_nonneg _) (by positivity)
        _ = (cert.ν : ℝ) * (920 / Q48R + 130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ = _ := by ring
    have h1 : 3.3 * ((cert.ν : ℝ) * (920 / Q48R)) ≤ ((Nat.mul cert.ν (Nat.shiftLeft 1 12) : Nat) : ℝ) / Q48R := by
      rw [nat_mul_eq, nat_shiftLeft_mul, one_mul, Nat.cast_mul, mul_div_assoc]
      have : (3.3 : ℝ) * ((cert.ν : ℝ) * (920 / Q48R)) = (cert.ν : ℝ) * (3036 / Q48R) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le) (Nat.cast_nonneg _)
    have h2 : 3.3 * ((cert.ν : ℝ) * (130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R)) ≤
        ((Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38 : Nat) : ℝ) / Q48R + 1 / Q48R := by
      have hsh := (nat_shiftRight_bounds (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38).2
      have hpow : ((2 ^ 38 : Nat) : ℝ) * Q48R * 1024 = Q96R := by
        rw [Q48R_eq_pow48, Q96R_eq_pow96, Nat.cast_pow, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat,
          show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num, ← pow_add, ← pow_add]
      have hle : 3.3 * ((cert.ν : ℝ) * (130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R)) ≤
          ((Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1) : Nat) : ℝ) / ((2 ^ 38 : Nat) : ℝ) / Q48R := by
        rw [div_div, show ((2 ^ 38 : Nat) : ℝ) * Q48R = Q96R / 1024 by linarith, div_div_eq_mul_div,
          nat_mul_eq, nat_mul_eq, Nat.cast_mul, Nat.cast_mul]
        have heq : 3.3 * ((cert.ν : ℝ) * (130 * (1.03 * (tcInt : ℝ)) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) / Q96R)) =
            441.87 * ((tcInt : ℝ) * (cert.ν : ℝ) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ)) / Q96R := by ring
        rw [heq]; refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
        have hnn : 0 ≤ (tcInt : ℝ) * (cert.ν : ℝ) * ((Nat.add (Nat.sqrt cert.ν) 1 : Nat) : ℝ) := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        linarith
      have hshD := div_le_div_of_nonneg_right hsh.le Q48R_pos.le
      rw [add_div] at hshD; linarith
    rw [hsieveEq]; simp only [nat_add_eq, Nat.cast_add, add_div]
    rw [show ((4096 : Nat) : ℝ) = 4096 from Nat.cast_ofNat]
    have h4096 : (1 : ℝ) / Q48R ≤ 4096 / Q48R := div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    linarith only [htermLe, h1, h2, h4096]
  have hbaseBound :
      2 * ‖cn48Val rawC - sumTarget‖ + 2 * ‖BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1) -
        expI (-zR - betaR * dInt ^ 2) * sumTarget‖ ≤ (baseErr48 : ℝ) / Q48R := by
    have hraw2 : 2 * ‖cn48Val rawC - sumTarget‖ ≤
        6 * ((maxConvErr48 : ℝ) / Q48R) + (sieveErr48 : ℝ) / Q48R := by
      have hextra : 2 * ((112 * (1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R) + 12) / Q48R) ≤
          2.7 * ((maxConvErr48 : ℝ) / Q48R) := by
        have hq2 : (2 : ℝ) / Q48R ≤ 1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
        have hnum : 2 * (112 * (1.01 * ((maxL1 : ℝ) / Q30R) + 2 / Q48R) + 12) ≤ 227000 := by linarith
        have hconv : (524288 : ℝ) ≤ (maxConvErr48 : ℝ) := by
          have h524 : 524288 ≤ 2 * cert.K * 2 ^ 18 := by
            calc 524288 = 2 * 1 * 2 ^ 18 := by decide
              _ ≤ 2 * cert.K * 2 ^ 18 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK1)
          have : 524288 ≤ maxConvErr48 := le_trans (h524.trans (Nat.le_add_right _ 1024)) hConvGe.1
          exact_mod_cast this
        rw [← mul_div_assoc (2 : ℝ), ← mul_div_assoc (2.7 : ℝ)]; refine div_le_div_of_nonneg_right ?_ Q48R_pos.le; linarith
      dsimp only [ordErr] at hrawErr
      have hconv0 : 0 ≤ (maxConvErr48 : ℝ) / Q48R := by positivity
      linarith
    have htay2 : 2 * ‖BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1) -
        expI (-zR - betaR * dInt ^ 2) * sumTarget‖ ≤ (taylorRad48 : ℝ) / Q48R := by
      have := mul_le_mul_of_nonneg_left htayBound (by norm_num : (0 : ℝ) ≤ 2)
      rwa [show (2 : ℝ) * ((taylorRad48 : ℝ) / (2 * Q48R)) = (taylorRad48 : ℝ) / Q48R by ring] at this
    rw [hBaseEq]; simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
    rw [show ((6 : Nat) : ℝ) = 6 from Nat.cast_ofNat]; linarith only [hraw2, htay2]
  -- Step 4: Phase error & `msN48` vs `mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR cert.ν`!
  have hθV := htp.htheta m hm
  have hθLe : θ96 ≤ 2 ^ 137 := hθV.1
  have hθErr : |(θ96 : ℝ) / Q96R - riemannSiegelThetaApproximant 2 0 tR| ≤ (tp.thetaErr48 : ℝ) / Q48R := hθV.2
  have hlinLe : linMag ≤ 2 ^ 95 := by
    dsimp only [linMag]
    have hmul : Nat.mul halfDu96 δMag96 < 2 ^ 191 := by
      have h1 : Nat.mul δMag96 halfDu96 < 2 ^ 191 := by
        have h2 : zMag48 < 2 ^ 47 := by clear * - hzMagLeN; unfold Q48 at hzMagLeN; omega
        dsimp only [zMag48] at h2; rw [nat_shiftRight_div] at h2
        have h3 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (n := 144) (by decide : 0 < 2))).mp h2
        exact h3.trans_eq (by decide : 2 ^ 47 * 2 ^ 144 = 2 ^ 191)
      simpa [nat_mul_eq, Nat.mul_comm] using h1
    rw [nat_shiftRight_div]
    exact (Nat.div_le_div_right hmul.le).trans (by decide)
  have hquadLe : quadMag ≤ 2 ^ 131 := by
    dsimp only [quadMag]
    have hha : halfAlpha96 ≤ 2 ^ 99 := by
      dsimp only [halfAlpha96]; rw [nat_shiftRight_div]
      exact (Nat.div_le_div_right hAlphaLe).trans (by decide)
    have hda : dAbs ≤ 2 ^ 16 := by
      have : dAbs ≤ cert.M := by dsimp only [dAbs]; split_ifs <;> (rw [nat_sub_eq]; clear * - hm hcIdx; omega)
      clear * - this hMLe; omega
    simp only [nat_mul_eq]
    calc halfAlpha96 * (dAbs * dAbs) ≤ 2 ^ 99 * (2 ^ 16 * 2 ^ 16) :=
          Nat.mul_le_mul hha (Nat.mul_le_mul hda hda)
      _ = 2 ^ 131 := by decide
  have hph140 : (if Nat.ble phNeg phPos then Nat.sub phPos phNeg else Nat.sub phNeg phPos) ≤ 2 ^ 140 := by
    have hp : phPos ≤ 2 ^ 137 + 2 ^ 95 := by dsimp only [phPos]; split_ifs <;> ((try rw [nat_add_eq]); clear * - hθLe hlinLe; omega)
    have hn : phNeg ≤ 2 ^ 95 + 2 ^ 131 := by dsimp only [phNeg]; split_ifs <;> ((try rw [nat_add_eq]); clear * - hlinLe hquadLe; omega)
    split_ifs <;> (rw [nat_sub_eq]; clear * - hp hn; omega)
  set φNum : ℝ := if Nat.ble phNeg phPos then ((Nat.sub phPos phNeg : Nat) : ℝ) / Q96R
                  else -(((Nat.sub phNeg phPos : Nat) : ℝ) / Q96R)
  set φEx : ℝ := riemannSiegelThetaApproximant 2 0 tR - zR - betaR * dInt ^ 2
  have hcsSpec : |n48Val cs.re - Real.cos φNum| ≤ 224 / Q48R ∧ |n48Val cs.im - Real.sin φNum| ≤ 224 / Q48R := by
    dsimp only [cs, φNum]; split_ifs with hle
    · exact cosSinPos48_spec (by simp only [hle, ite_true] at hph140; exact hph140)
    · exact cosSinNeg48_spec (by simp only [hle, Bool.false_eq_true, ite_false] at hph140; exact hph140)
  have hφDiff : |φNum - φEx| ≤ (tp.thetaErr48 : ℝ) / Q48R + 1 / Q96R := by
    have hφNumEq : φNum = ((phPos : ℝ) - (phNeg : ℝ)) / Q96R := by
      dsimp only [φNum]; split_ifs with hle
      · rw [nat_sub_eq, Nat.cast_sub (Nat.le_of_ble_eq_true hle)]
      · have hlt : phPos < phNeg := Nat.lt_of_not_ge fun hc => hle (Nat.ble_eq.mpr hc)
        rw [nat_sub_eq, Nat.cast_sub hlt.le]; ring
    have hlinErr : |((linMag : ℝ) / Q96R) - (|zR|)| ≤ 1 / Q96R := by
      have hsh := abs_nat_shiftRight_sub_le (Nat.mul halfDu96 δMag96) 96
      have hq : ((2 ^ 96 : Nat) : ℝ) = Q96R := rfl; rw [hq] at hsh
      have hzA : |zR| = ((Nat.mul halfDu96 δMag96 : Nat) : ℝ) / (Q96R * Q96R) := by
        dsimp only [zR]; rw [abs_mul, abs_of_nonneg (show 0 ≤ duR cert / 2 by unfold duR; positivity), ← hδMagR, ← hhalfDuR,
          nat_mul_eq, Nat.cast_mul]; ring
      have heq : (linMag : ℝ) / Q96R - |zR| =
          ((linMag : ℝ) - ((Nat.mul halfDu96 δMag96 : Nat) : ℝ) / Q96R) / Q96R := by
        rw [hzA, sub_div, div_div]
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hsh Q96R_pos.le
    have hquadEq : (quadMag : ℝ) / Q96R = betaR * dInt ^ 2 := by
      dsimp only [quadMag, betaR]; simp only [nat_mul_eq, Nat.cast_mul]
      rw [hdAbsR.1, ← sq, sq_abs]; ring
    have hsplit : φNum - φEx = ((θ96 : ℝ) / Q96R - riemannSiegelThetaApproximant 2 0 tR) +
        (if dNeg then (linMag : ℝ) / Q96R - |zR| else -((linMag : ℝ) / Q96R - |zR|)) := by
      rw [hφNumEq]; dsimp only [phPos, phNeg, φEx]
      cases hd : dNeg
      · simp only [Bool.false_eq_true, ite_false, nat_add_eq, Nat.cast_add]
        have hz := hzSign; simp only [hd, Bool.false_eq_true, ite_false] at hz
        rw [sub_div, add_div, hquadEq, hz, abs_abs]; ring
      · simp only [ite_true, nat_add_eq, Nat.cast_add]
        have hz := hzSign; simp only [hd, ite_true] at hz
        rw [sub_div, add_div, hquadEq, hz, abs_neg, abs_abs]; ring
    rw [hsplit]
    have h2 : |(if dNeg then (linMag : ℝ) / Q96R - |zR| else -((linMag : ℝ) / Q96R - |zR|))| ≤ 1 / Q96R := by
      cases hd : dNeg
      · simp only [Bool.false_eq_true, ite_false, abs_neg]; exact hlinErr
      · simp only [ite_true]; exact hlinErr
    exact (abs_add_le _ _).trans (add_le_add hθErr h2)
  have hcsExRe : |n48Val cs.re - Real.cos φEx| ≤ ((tp.thetaErr48 : ℝ) + 225) / Q48R := by
    have h1 := (Real.abs_cos_sub_cos_le φNum φEx).trans hφDiff
    have hq : (1 : ℝ) / Q96R ≤ 1 / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    have htri := abs_sub_le (n48Val cs.re) (Real.cos φNum) (Real.cos φEx)
    rw [add_div]; linarith [hcsSpec.1]
  have hcsExIm : |n48Val cs.im - Real.sin φEx| ≤ ((tp.thetaErr48 : ℝ) + 225) / Q48R := by
    have h1 := (Real.abs_sin_sub_sin_le φNum φEx).trans hφDiff
    have hq : (1 : ℝ) / Q96R ≤ 1 / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    have htri := abs_sub_le (n48Val cs.im) (Real.sin φNum) (Real.sin φEx)
    rw [add_div]; linarith [hcsSpec.2]
  have hcsB : |n48Val cs.re| ≤ 1.01 ∧ |n48Val cs.im| ≤ 1.01 := by
    have hq : (224 : ℝ) / Q48R ≤ 0.01 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    exact ⟨by linarith [abs_sub_abs_le_abs_sub (n48Val cs.re) (Real.cos φNum), Real.abs_cos_le_one φNum, hcsSpec.1],
           by linarith [abs_sub_abs_le_abs_sub (n48Val cs.im) (Real.sin φNum), Real.abs_sin_le_one φNum, hcsSpec.2]⟩
  have hrAbsEq : |n48Val rawC.re| = (rAbs : ℝ) / Q48R := n48Val_abs_eq rawC.re
  have hiAbsEq : |n48Val rawC.im| = (iAbs : ℝ) / Q48R := n48Val_abs_eq rawC.im
  have hrLe1024 : |n48Val rawC.re| ≤ 1024 := by
    rw [hrAbsEq, div_le_iff₀ Q48R_pos]; unfold Q48R Q48
    exact_mod_cast (show rAbs ≤ 1024 * 2 ^ 48 by
      have h : rAbs + iAbs + Q48 ≤ 1024 * Q48 := by simpa only [amp48, nat_add_eq] using hampLe
      unfold Q48 at h; clear * - h; omega)
  have hiLe1024 : |n48Val rawC.im| ≤ 1024 := by
    rw [hiAbsEq, div_le_iff₀ Q48R_pos]; unfold Q48R Q48
    exact_mod_cast (show iAbs ≤ 1024 * 2 ^ 48 by
      have h : rAbs + iAbs + Q48 ≤ 1024 * Q48 := by simpa only [amp48, nat_add_eq] using hampLe
      unfold Q48 at h; clear * - h; omega)
  have hm1 := n48Mul_approx (n48Mul_noUnder_of_abs (x := cs.re) (y := rawC.re)
    ((mul_le_mul hcsB.1 hrLe1024 (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have hm2 := n48Mul_approx (n48Mul_noUnder_of_abs (x := cs.im) (y := rawC.im)
    ((mul_le_mul hcsB.2 hiLe1024 (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have hre1Eq : n48Val re1 = n48Val (n48Mul cs.re rawC.re) - n48Val (n48Mul cs.im rawC.im) := by
    have hq1 : (1 : ℝ) / Q48R ≤ 1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    have hp1 : |n48Val (n48Mul cs.re rawC.re)| ≤ 1036 := by
      have := mul_le_mul hcsB.1 hrLe1024 (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at this
      linarith [abs_sub_abs_le_abs_sub (n48Val (n48Mul cs.re rawC.re)) (n48Val cs.re * n48Val rawC.re)]
    have hp2 : |n48Val (n48Mul cs.im rawC.im)| ≤ 1036 := by
      have := mul_le_mul hcsB.2 hiLe1024 (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at this
      linarith [abs_sub_abs_le_abs_sub (n48Val (n48Mul cs.im rawC.im)) (n48Val cs.im * n48Val rawC.im)]
    exact n48Sub_val_of_abs_3000 (by linarith only [hp1]) (by linarith only [hp2])
  have hre1Abs : |n48Val re1| ≤ 1038 := by
    have hq1 : (1 : ℝ) / Q48R ≤ 1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    have hsumR : |n48Val rawC.re| + |n48Val rawC.im| ≤ 1024 := by
      rw [hrAbsEq, hiAbsEq, ← add_div, div_le_iff₀ Q48R_pos]; unfold Q48R Q48
      exact_mod_cast (show rAbs + iAbs ≤ 1024 * 2 ^ 48 by
        have h : rAbs + iAbs + Q48 ≤ 1024 * Q48 := by simpa only [amp48, nat_add_eq] using hampLe
        unfold Q48 at h; clear * - h; omega)
    have hp1 : |n48Val (n48Mul cs.re rawC.re)| ≤ 1.01 * |n48Val rawC.re| + 1 / Q48R := by
      have := mul_le_mul_of_nonneg_right hcsB.1 (abs_nonneg (n48Val rawC.re))
      rw [← abs_mul] at this
      linarith [abs_sub_abs_le_abs_sub (n48Val (n48Mul cs.re rawC.re)) (n48Val cs.re * n48Val rawC.re)]
    have hp2 : |n48Val (n48Mul cs.im rawC.im)| ≤ 1.01 * |n48Val rawC.im| + 1 / Q48R := by
      have := mul_le_mul_of_nonneg_right hcsB.2 (abs_nonneg (n48Val rawC.im))
      rw [← abs_mul] at this
      linarith [abs_sub_abs_le_abs_sub (n48Val (n48Mul cs.im rawC.im)) (n48Val cs.im * n48Val rawC.im)]
    rw [hre1Eq]; exact (abs_sub (n48Val (n48Mul cs.re rawC.re)) (n48Val (n48Mul cs.im rawC.im))).trans (by linarith only [hp1, hp2, hsumR, hq1])
  have hmsEq : n48Val msN48 = 2 * n48Val re1 := by
    have hadd := n48Add_val_of_abs_3000 (by linarith only [hre1Abs]) (by linarith only [hre1Abs])
    dsimp only [msN48]; linarith only [hadd]
  have hmsAbs2080 : |n48Val msN48| ≤ 2080 := by rw [hmsEq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hphaseErr : |n48Val msN48 - 2 * (expI φEx * cn48Val rawC).re| ≤ (phaseMulErr48 : ℝ) / Q48R := by
    have hexRe : (expI φEx * cn48Val rawC).re = Real.cos φEx * n48Val rawC.re - Real.sin φEx * n48Val rawC.im := by
      unfold expI; rw [Complex.mul_re, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; simp
    rw [hmsEq, hre1Eq, hexRe]
    have hsp : 2 * (n48Val (n48Mul cs.re rawC.re) - n48Val (n48Mul cs.im rawC.im)) -
        2 * (Real.cos φEx * n48Val rawC.re - Real.sin φEx * n48Val rawC.im) =
        2 * ((n48Val (n48Mul cs.re rawC.re) - n48Val cs.re * n48Val rawC.re) -
             (n48Val (n48Mul cs.im rawC.im) - n48Val cs.im * n48Val rawC.im)) +
        2 * ((n48Val cs.re - Real.cos φEx) * n48Val rawC.re - (n48Val cs.im - Real.sin φEx) * n48Val rawC.im) := by ring
    rw [hsp]
    have h1 : |2 * ((n48Val (n48Mul cs.re rawC.re) - n48Val cs.re * n48Val rawC.re) -
        (n48Val (n48Mul cs.im rawC.im) - n48Val cs.im * n48Val rawC.im))| ≤ 4 / Q48R := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_sub (n48Val (n48Mul cs.re rawC.re) - n48Val cs.re * n48Val rawC.re)
        (n48Val (n48Mul cs.im rawC.im) - n48Val cs.im * n48Val rawC.im)]
    have h2 : |2 * ((n48Val cs.re - Real.cos φEx) * n48Val rawC.re - (n48Val cs.im - Real.sin φEx) * n48Val rawC.im)| ≤
        2 * ((amp48 : ℝ) / Q48R) * (((tp.thetaErr48 : ℝ) + 256) / Q48R) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri := abs_sub ((n48Val cs.re - Real.cos φEx) * n48Val rawC.re) ((n48Val cs.im - Real.sin φEx) * n48Val rawC.im)
      rw [abs_mul, abs_mul] at htri
      have hA := mul_le_mul_of_nonneg_right hcsExRe (abs_nonneg (n48Val rawC.re))
      have hB := mul_le_mul_of_nonneg_right hcsExIm (abs_nonneg (n48Val rawC.im))
      have hampGe : |n48Val rawC.re| + |n48Val rawC.im| ≤ (amp48 : ℝ) / Q48R := by
        rw [hrAbsEq, hiAbsEq]; dsimp only [amp48]; simp only [nat_add_eq, Nat.cast_add, add_div]
        have : (0 : ℝ) ≤ (Q48 : ℝ) / Q48R := by positivity
        linarith
      have hthLe : ((tp.thetaErr48 : ℝ) + 225) / Q48R ≤ ((tp.thetaErr48 : ℝ) + 256) / Q48R :=
        div_le_div_of_nonneg_right (by linarith) Q48R_pos.le
      calc _ ≤ 2 * (((tp.thetaErr48 : ℝ) + 225) / Q48R * (|n48Val rawC.re| + |n48Val rawC.im|)) := by linarith
        _ ≤ 2 * (((tp.thetaErr48 : ℝ) + 256) / Q48R * ((amp48 : ℝ) / Q48R)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hthLe hampGe (add_nonneg (abs_nonneg _) (abs_nonneg _)) (div_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) Q48R_pos.le)) (by norm_num)
        _ = 2 * ((amp48 : ℝ) / Q48R) * (((tp.thetaErr48 : ℝ) + 256) / Q48R) := by ring
    have h3 : 2 * ((amp48 : ℝ) / Q48R) * (((tp.thetaErr48 : ℝ) + 256) / Q48R) + 4 / Q48R ≤ (phaseMulErr48 : ℝ) / Q48R := by
      have hsh := (nat_shiftRight_bounds (Nat.mul amp48 (Nat.add tp.thetaErr48 256)) 47).2
      have hpow : 2 * ((2 ^ 47 : Nat) : ℝ) = Q48R := by
        rw [Q48R_eq_pow48, Nat.cast_pow, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat, ← pow_succ']
      have heq : 2 * ((amp48 : ℝ) / Q48R) * (((tp.thetaErr48 : ℝ) + 256) / Q48R) =
          (((Nat.mul amp48 (Nat.add tp.thetaErr48 256) : Nat) : ℝ) / ((2 ^ 47 : Nat) : ℝ)) / Q48R := by
        simp only [nat_mul_eq, nat_add_eq, Nat.cast_mul, Nat.cast_add]
        rw [show ((256 : Nat) : ℝ) = 256 from Nat.cast_ofNat]
        have h2 : (2 : ℝ) * ((amp48 : ℝ) / Q48R) = (amp48 : ℝ) / ((2 ^ 47 : Nat) : ℝ) := by
          rw [← hpow, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
        rw [h2]; ring
      rw [heq]; dsimp only [phaseMulErr48]
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ Q48R_pos.le
      have h16 : (((Nat.add (Nat.shiftRight (Nat.mul amp48 (Nat.add tp.thetaErr48 256)) 47) 16 : Nat) : ℝ)) =
          ((Nat.shiftRight (Nat.mul amp48 (Nat.add tp.thetaErr48 256)) 47 : Nat) : ℝ) + 16 := by
        rw [nat_add_eq, Nat.cast_add, show ((16 : Nat) : ℝ) = 16 from Nat.cast_ofNat]
      rw [h16]; linarith only [hsh]
    exact (abs_add_le _ _).trans (by linarith only [h1, h2, h3])
  have hmainErr : |n48Val msN48 - mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR cert.ν| ≤
      (mainErr48 : ℝ) / Q48R := by
    rw [mainSumOfPhase_eq_two_re_headSumC]
    have hmid : |2 * (expI φEx * cn48Val rawC).re -
        2 * (Complex.exp (Complex.I * (riemannSiegelThetaApproximant 2 0 tR : ℂ)) *
          BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1)).re| ≤ (baseErr48 : ℝ) / Q48R := by
      have hθExp : Complex.exp (Complex.I * (riemannSiegelThetaApproximant 2 0 tR : ℂ)) =
          expI (riemannSiegelThetaApproximant 2 0 tR) := rfl
      have hφSplit : expI φEx = expI (riemannSiegelThetaApproximant 2 0 tR) * expI (-zR - betaR * dInt ^ 2) := by
        dsimp only [φEx]; rw [← expI_add]; exact congrArg expI (by ring)
      rw [hθExp, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Complex.sub_re]
      refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)).trans ?_
      rw [hφSplit, mul_assoc, ← mul_sub, norm_mul, norm_expI, one_mul]
      have htri := norm_sub_le_norm_sub_add_norm_sub (expI (-zR - betaR * dInt ^ 2) * cn48Val rawC)
        (expI (-zR - betaR * dInt ^ 2) * sumTarget) (BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1))
      rw [← mul_sub, norm_mul, norm_expI, one_mul, norm_sub_rev (expI (-zR - betaR * dInt ^ 2) * sumTarget)] at htri
      linarith
    dsimp only [mainErr48]; rw [nat_add_eq, Nat.cast_add, add_div]
    exact (abs_sub_le (n48Val msN48) (2 * (expI φEx * cn48Val rawC).re)
      (2 * (Complex.exp (Complex.I * (riemannSiegelThetaApproximant 2 0 tR : ℂ)) *
        BSN.headSumC (1 / 2 + Complex.I * (tR : ℂ)) (cert.ν + 1)).re)).trans (by linarith only [hphaseErr, hmid])
  -- Step 5: Split on lazy branch vs fallback branch of `checkOneSampleDirect`!
  set T : ℝ := tR / (2 * Real.pi)
  have hT16 : 16 ≤ T := hRS.1
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT16
  have hfloor : ⌊Real.sqrt T⌋₊ = cert.ν := hRS.2.1
  set pR : ℝ := Real.sqrt T - (cert.ν : ℝ)
  have hp0 : 0 ≤ pR := by dsimp only [pR]; rw [← hfloor]; exact sub_nonneg.mpr (Nat.floor_le (Real.sqrt_nonneg _))
  have hp1 : pR ≤ 1 := by dsimp only [pR]; rw [← hfloor]; linarith [Nat.lt_floor_add_one (Real.sqrt T)]
  have hremRS := abs_hardyZRemainderRS₀_le hT16
  have hremLe : |Zeta.hardyZ tR - hardyZApproximantRS₀ tR| ≤ (errRS0_48 : ℝ) / Q48R :=
    hremRS.trans hRS.2.2.2
  rcases hBranch with ⟨hlazy, hsignLazy⟩ | ⟨hq48Pos, corrB, termB, zN48, hcorr, htermB, hzN48, hstrict, hsign⟩
  · -- LAZY BRANCH: `|(-1)^ν * T^{-1/4} * correction pR| ≤ 3 * tNegQuarterHi48 / Q48R`!
    have hcorrTerm : |(-1 : ℝ) ^ cert.ν * T ^ (-(1 / 4) : ℝ) * correction pR| ≤
        3 * ((tNegQuarterHi48 : ℝ) / Q48R) := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (Real.rpow_pos_of_pos hTpos _)]
      calc T ^ (-(1 / 4) : ℝ) * |correction pR|
          ≤ ((tNegQuarterHi48 : ℝ) / Q48R) * (11 / 5) :=
            mul_le_mul hRS.2.2.1 (abs_correction_le' hp0 hp1) (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)
        _ ≤ 3 * ((tNegQuarterHi48 : ℝ) / Q48R) := by
            have : (0 : ℝ) ≤ (tNegQuarterHi48 : ℝ) / Q48R := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
            linarith
    have happroxDiff : |hardyZApproximantRS₀ tR - n48Val msN48| ≤
        (mainErr48 : ℝ) / Q48R + 3 * ((tNegQuarterHi48 : ℝ) / Q48R) := by
      unfold hardyZApproximantRS₀; rw [hfloor]
      have hsp : (mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR cert.ν -
          (-1 : ℝ) ^ cert.ν * T ^ (-(1 / 4) : ℝ) * correction pR) - n48Val msN48 =
          -(n48Val msN48 - mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR cert.ν) -
          (-1 : ℝ) ^ cert.ν * T ^ (-(1 / 4) : ℝ) * correction pR := by ring
      rw [hsp]
      exact (abs_sub _ _).trans (add_le_add (by rw [abs_neg]; exact hmainErr) hcorrTerm)
    have hzDist : |Zeta.hardyZ tR - n48Val msN48| ≤ (lazyBound : ℝ) / Q48R := by
      dsimp only [lazyBound]; simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
      rw [show ((3 : Nat) : ℝ) = 3 from Nat.cast_ofNat]
      exact (abs_sub_le (Zeta.hardyZ tR) (hardyZApproximantRS₀ tR) (n48Val msN48)).trans (by linarith only [hremLe, happroxDiff])
    exact sign_of_n48_bound hzDist hlazy hsignLazy
  · -- FALLBACK BRANCH: explicit `correctionN48 p96` + `invQ48`!
      have htM96R : (tM96 : ℝ) / Q96R = tR := by
        dsimp only [tM96]
        cases hd : dNeg
        · simp only [Bool.false_eq_true, ite_false, nat_add_eq, Nat.cast_add, add_div, htp.htcEq, hδMagR]
          have hδ := hδSign; simp only [hd, Bool.false_eq_true, ite_false] at hδ; rw [← hδ, htEq]
        · simp only [ite_true]
          have hδ := hδSign; simp only [hd, ite_true] at hδ
          have ht0 : 0 ≤ tR := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hleR : (δMag96 : ℝ) ≤ (tp.tc96 : ℝ) := by
            have : (δMag96 : ℝ) / Q96R ≤ (tp.tc96 : ℝ) / Q96R := by rw [hδMagR, htp.htcEq]; linarith
            exact (div_le_div_iff_of_pos_right Q96R_pos).mp this
          have hleN : δMag96 ≤ tp.tc96 := by exact_mod_cast hleR
          rw [nat_sub_eq, Nat.cast_sub hleN, sub_div, htp.htcEq, hδMagR]; linarith
      have htRLe : tR ≤ 40000000000 := (gridPoint_mono cert (Nat.le_sub_one_of_lt hm)).trans htp.htEndLe
      have hT96Err : |(T96 : ℝ) / Q96R - T| ≤ 1 / (2 ^ 55 : ℝ) := by
        have hsh := abs_nat_shiftRight_sub_le (Nat.mul tM96 invTwoPi96N) 96
        have hq : ((2 ^ 96 : Nat) : ℝ) = Q96R := rfl; rw [hq] at hsh
        have h1 : |(T96 : ℝ) / Q96R - tR * ((invTwoPi96N : ℝ) / Q96R)| ≤ 1 / Q96R := by
          have heq : (T96 : ℝ) / Q96R - tR * ((invTwoPi96N : ℝ) / Q96R) =
              ((T96 : ℝ) - ((Nat.mul tM96 invTwoPi96N : Nat) : ℝ) / Q96R) / Q96R := by
            rw [← htM96R, nat_mul_eq, Nat.cast_mul]; ring
          rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hsh Q96R_pos.le
        have h2 : |tR * ((invTwoPi96N : ℝ) / Q96R) - T| ≤ 40000000000 / Q96R := by
          have heq : tR * ((invTwoPi96N : ℝ) / Q96R) - T = tR * ((invTwoPi96N : ℝ) / Q96R - 1 / (2 * Real.pi)) := by
            dsimp only [T]; ring
          rw [heq, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
          calc tR * |(invTwoPi96N : ℝ) / Q96R - 1 / (2 * Real.pi)|
              ≤ 40000000000 * (1 / Q96R) := mul_le_mul htRLe (by simpa only [one_div] using verifiedQ96Consts.invTwoPi) (abs_nonneg _) (by norm_num)
            _ = 40000000000 / Q96R := by ring
        have hnum : 1 / Q96R + 40000000000 / Q96R ≤ 1 / (2 ^ 55 : ℝ) := by
          rw [← add_div]; exact div_Q96R_le_of_le (by norm_num) (by norm_num)
        exact (abs_sub_le ((T96 : ℝ) / Q96R) (tR * ((invTwoPi96N : ℝ) / Q96R)) T).trans (by linarith only [h1, h2, hnum])
      have hT48Err : |(T48 : ℝ) / Q48R - T| ≤ 2 / Q48R := by
        have hsh := abs_nat_shiftRight_sub_le T96 48
        have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by
          rw [Nat.cast_pow, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat, Q48R_eq_pow48]
        have hQ : Q48R * Q48R = Q96R := Q96R_eq_Q48R_sq.symm
        rw [h48] at hsh
        have h1 : |(T48 : ℝ) / Q48R - (T96 : ℝ) / Q96R| ≤ 1 / Q48R := by
          have heq : (T48 : ℝ) / Q48R - (T96 : ℝ) / Q96R = ((T48 : ℝ) - (T96 : ℝ) / Q48R) / Q48R := by
            rw [← hQ, sub_div, div_div]
          rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hsh Q48R_pos.le
        have h2 : (1 : ℝ) / (2 ^ 55 : ℝ) ≤ 1 / Q48R := by
          rw [Q48R_eq_pow48]
          exact div_le_div_of_nonneg_left (by norm_num) (pow_pos zero_lt_two _) (pow_le_pow_right₀ (by norm_num) (by decide))
        exact (abs_sub_le ((T48 : ℝ) / Q48R) ((T96 : ℝ) / Q96R) T).trans (by linarith only [h1, h2, hT96Err])
      -- Helper for `|Nat.sqrt (a <<< k) / 2^k - √x|`
      have hs96Err : |(s96 : ℝ) / Q96R - Real.sqrt T| ≤ 1 / Q48R := by
        have hlo : (s96 : ℝ) ^ 2 ≤ (T96 : ℝ) * Q96R := by
          have h1 : s96 * s96 ≤ Nat.shiftLeft T96 96 := Nat.sqrt_le _
          rw [nat_shiftLeft_mul, ← sq] at h1; exact_mod_cast h1
        have hhi : (T96 : ℝ) * Q96R < ((s96 : ℝ) + 1) ^ 2 := by
          have h1 : Nat.shiftLeft T96 96 < (s96 + 1) * (s96 + 1) := Nat.lt_succ_sqrt _
          rw [nat_shiftLeft_mul, ← sq] at h1; exact_mod_cast h1
        have hsT : |(s96 : ℝ) / Q96R - Real.sqrt ((T96 : ℝ) / Q96R)| ≤ 1 / Q96R := by
          have h1 : (s96 : ℝ) / Q96R ≤ Real.sqrt ((T96 : ℝ) / Q96R) := by
            rw [Real.le_sqrt (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le) (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le), div_pow, div_le_div_iff₀ (sq_pos_of_pos Q96R_pos) Q96R_pos]
            nlinarith only [hlo, Q96R_pos]
          have h2 : Real.sqrt ((T96 : ℝ) / Q96R) < ((s96 : ℝ) + 1) / Q96R := by
            rw [Real.sqrt_lt' (div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) Q96R_pos), div_pow, div_lt_div_iff₀ Q96R_pos (sq_pos_of_pos Q96R_pos)]
            nlinarith only [hhi, Q96R_pos]
          rw [add_div] at h2; rw [abs_le]; constructor <;> linarith only [h1, h2]
        have hsqDiff : |Real.sqrt ((T96 : ℝ) / Q96R) - Real.sqrt T| ≤ 1 / (2 ^ 57 : ℝ) := by
          have h4 : 4 ≤ Real.sqrt T := by
            have : (4 : ℝ) ^ 2 ≤ T := by linarith only [hT16]
            exact (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] : (4 : ℝ) = Real.sqrt (4 ^ 2)).le.trans (Real.sqrt_le_sqrt this)
          have hden : 4 ≤ Real.sqrt ((T96 : ℝ) / Q96R) + Real.sqrt T := by linarith only [h4, Real.sqrt_nonneg ((T96 : ℝ) / Q96R)]
          have hmul : (Real.sqrt ((T96 : ℝ) / Q96R) - Real.sqrt T) * (Real.sqrt ((T96 : ℝ) / Q96R) + Real.sqrt T) =
              (T96 : ℝ) / Q96R - T := by
            have hs1 := Real.sq_sqrt (div_nonneg (Nat.cast_nonneg T96) Q96R_pos.le)
            have hs2 := Real.sq_sqrt hTpos.le
            nlinarith only [hs1, hs2]
          have hdiv : Real.sqrt ((T96 : ℝ) / Q96R) - Real.sqrt T = ((T96 : ℝ) / Q96R - T) / (Real.sqrt ((T96 : ℝ) / Q96R) + Real.sqrt T) := by
            rw [eq_div_iff (by linarith only [hden])]; exact hmul
          rw [hdiv, abs_div, abs_of_pos (show 0 < Real.sqrt ((T96 : ℝ) / Q96R) + Real.sqrt T by linarith only [hden])]
          calc _ ≤ (1 / (2 ^ 55 : ℝ)) / 4 := div_le_div₀ (by norm_num) hT96Err (by norm_num) hden
            _ = 1 / (2 ^ 57 : ℝ) := by norm_num
        have hnum : 1 / Q96R + 1 / (2 ^ 57 : ℝ) ≤ 1 / Q48R := by
          have h1 : (1 : ℝ) / Q96R ≤ (1 / 2) / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
          have h2 : (1 : ℝ) / (2 ^ 57 : ℝ) ≤ (1 / 2) / Q48R := by
            rw [Q48R_eq_pow48, div_div, show (2 : ℝ) * (2 : ℝ) ^ 48 = (2 : ℝ) ^ 49 by rw [← pow_succ']]
            exact div_le_div_of_nonneg_left (by norm_num) (pow_pos zero_lt_two _) (pow_le_pow_right₀ (by norm_num) (by decide))
          linarith only [h1, h2]
        exact (abs_sub_le ((s96 : ℝ) / Q96R) (Real.sqrt ((T96 : ℝ) / Q96R)) (Real.sqrt T)).trans (by linarith only [hsT, hsqDiff, hnum])
      have hp96Err : |(p96 : ℝ) / Q96R - pR| ≤ 1 / Q48R := by
        dsimp only [p96, pR]
        by_cases hge : Nat.shiftLeft cert.ν 96 ≤ s96
        · rw [nat_sub_eq, Nat.cast_sub hge, nat_shiftLeft_mul, Nat.cast_mul, sub_div,
            show ((cert.ν : ℝ) * Q96R) / Q96R = (cert.ν : ℝ) from mul_div_cancel_right₀ _ Q96R_pos.ne']
          have : (s96 : ℝ) / Q96R - (cert.ν : ℝ) - (Real.sqrt T - (cert.ν : ℝ)) = (s96 : ℝ) / Q96R - Real.sqrt T := by ring
          rw [this]; exact hs96Err
        · have hlt : s96 < cert.ν * 2 ^ 96 := by rw [nat_shiftLeft_mul] at hge; clear * - hge; omega
          have hp0N : Nat.sub s96 (Nat.shiftLeft cert.ν 96) = 0 := by rw [nat_sub_eq, nat_shiftLeft_mul]; clear * - hlt; omega
          rw [hp0N, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg hp0]
          have hsLeNu : (s96 : ℝ) / Q96R ≤ (cert.ν : ℝ) := by
            rw [div_le_iff₀ Q96R_pos]; unfold Q96R; exact_mod_cast hlt.le
          linarith only [(abs_le.mp hs96Err).1, hsLeNu]
      have hcorrSpec := correctionN48_spec hp0 hp1 hp96Err hcorr
      have hinvQErr : |(invQ48 : ℝ) / Q48R - T ^ (-(1 / 4) : ℝ)| ≤ 3 / Q48R := by
        have h4 : 4 ≤ Real.sqrt T := by
          have : (4 : ℝ) ^ 2 ≤ T := by linarith only [hT16]
          exact (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] : (4 : ℝ) = Real.sqrt (4 ^ 2)).le.trans (Real.sqrt_le_sqrt this)
        have h2 : 2 ≤ Real.sqrt (Real.sqrt T) := by
          have : (2 : ℝ) ^ 2 ≤ Real.sqrt T := by linarith only [h4]
          exact (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] : (2 : ℝ) = Real.sqrt (2 ^ 2)).le.trans (Real.sqrt_le_sqrt this)
        have hT14Eq : Real.sqrt (Real.sqrt T) = T ^ ((1 / 4 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hTpos.le]; norm_num
        have hTneg14 : T ^ (-(1 / 4) : ℝ) = (Real.sqrt (Real.sqrt T))⁻¹ := by
          rw [hT14Eq, Real.rpow_neg hTpos.le]
        have hs48Err : |(s48 : ℝ) / Q48R - Real.sqrt T| ≤ 2 / Q48R := by
          have hlo : (s48 : ℝ) ^ 2 ≤ (T48 : ℝ) * Q48R := by
            have h1 : s48 * s48 ≤ Nat.shiftLeft T48 48 := Nat.sqrt_le _
            rw [nat_shiftLeft_mul, ← sq] at h1; unfold Q48R Q48; exact_mod_cast h1
          have hhi : (T48 : ℝ) * Q48R < ((s48 : ℝ) + 1) ^ 2 := by
            have h1 : Nat.shiftLeft T48 48 < (s48 + 1) * (s48 + 1) := Nat.lt_succ_sqrt _
            rw [nat_shiftLeft_mul, ← sq] at h1; unfold Q48R Q48; exact_mod_cast h1
          have hA : |(s48 : ℝ) / Q48R - Real.sqrt ((T48 : ℝ) / Q48R)| ≤ 1 / Q48R := by
            have ha : (s48 : ℝ) / Q48R ≤ Real.sqrt ((T48 : ℝ) / Q48R) := by
              rw [Real.le_sqrt (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le), div_pow, div_le_div_iff₀ (sq_pos_of_pos Q48R_pos) Q48R_pos]
              nlinarith only [hlo, Q48R_pos]
            have hb : Real.sqrt ((T48 : ℝ) / Q48R) < ((s48 : ℝ) + 1) / Q48R := by
              rw [Real.sqrt_lt' (div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) Q48R_pos), div_pow, div_lt_div_iff₀ Q48R_pos (sq_pos_of_pos Q48R_pos)]
              nlinarith only [hhi, Q48R_pos]
            rw [add_div] at hb; rw [abs_le]; constructor <;> linarith only [ha, hb]
          have hB : |Real.sqrt ((T48 : ℝ) / Q48R) - Real.sqrt T| ≤ 1 / Q48R := by
            have hden : 4 ≤ Real.sqrt ((T48 : ℝ) / Q48R) + Real.sqrt T := by linarith only [h4, Real.sqrt_nonneg ((T48 : ℝ) / Q48R)]
            have hmul : (Real.sqrt ((T48 : ℝ) / Q48R) - Real.sqrt T) * (Real.sqrt ((T48 : ℝ) / Q48R) + Real.sqrt T) =
                (T48 : ℝ) / Q48R - T := by
              have hs1 := Real.sq_sqrt (div_nonneg (Nat.cast_nonneg T48) Q48R_pos.le)
              have hs2 := Real.sq_sqrt hTpos.le
              nlinarith only [hs1, hs2]
            have hdiv : Real.sqrt ((T48 : ℝ) / Q48R) - Real.sqrt T = ((T48 : ℝ) / Q48R - T) / (Real.sqrt ((T48 : ℝ) / Q48R) + Real.sqrt T) := by
              rw [eq_div_iff (by linarith only [hden])]; exact hmul
            rw [hdiv, abs_div, abs_of_pos (show 0 < Real.sqrt ((T48 : ℝ) / Q48R) + Real.sqrt T by linarith only [hden])]
            calc _ ≤ (2 / Q48R) / 4 := div_le_div₀ (div_nonneg zero_le_two Q48R_pos.le) hT48Err (by norm_num) hden
              _ = (1 / 2) / Q48R := by ring
              _ ≤ 1 / Q48R := div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
          exact (abs_sub_le ((s48 : ℝ) / Q48R) (Real.sqrt ((T48 : ℝ) / Q48R)) (Real.sqrt T)).trans (by linarith only [hA, hB])
        have hq48Err : |(q48 : ℝ) / Q48R - Real.sqrt (Real.sqrt T)| ≤ 2 / Q48R := by
          have hlo : (q48 : ℝ) ^ 2 ≤ (s48 : ℝ) * Q48R := by
            have h1 : q48 * q48 ≤ Nat.shiftLeft s48 48 := Nat.sqrt_le _
            rw [nat_shiftLeft_mul, ← sq] at h1; unfold Q48R Q48; exact_mod_cast h1
          have hhi : (s48 : ℝ) * Q48R < ((q48 : ℝ) + 1) ^ 2 := by
            have h1 : Nat.shiftLeft s48 48 < (q48 + 1) * (q48 + 1) := Nat.lt_succ_sqrt _
            rw [nat_shiftLeft_mul, ← sq] at h1; unfold Q48R Q48; exact_mod_cast h1
          have hA : |(q48 : ℝ) / Q48R - Real.sqrt ((s48 : ℝ) / Q48R)| ≤ 1 / Q48R := by
            have ha : (q48 : ℝ) / Q48R ≤ Real.sqrt ((s48 : ℝ) / Q48R) := by
              rw [Real.le_sqrt (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le), div_pow, div_le_div_iff₀ (sq_pos_of_pos Q48R_pos) Q48R_pos]
              nlinarith only [hlo, Q48R_pos]
            have hb : Real.sqrt ((s48 : ℝ) / Q48R) < ((q48 : ℝ) + 1) / Q48R := by
              rw [Real.sqrt_lt' (div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) Q48R_pos), div_pow, div_lt_div_iff₀ Q48R_pos (sq_pos_of_pos Q48R_pos)]
              nlinarith only [hhi, Q48R_pos]
            rw [add_div] at hb; rw [abs_le]; constructor <;> linarith only [ha, hb]
          have hB : |Real.sqrt ((s48 : ℝ) / Q48R) - Real.sqrt (Real.sqrt T)| ≤ 1 / Q48R := by
            have hden : 2 ≤ Real.sqrt ((s48 : ℝ) / Q48R) + Real.sqrt (Real.sqrt T) := by linarith only [h2, Real.sqrt_nonneg ((s48 : ℝ) / Q48R)]
            have hmul : (Real.sqrt ((s48 : ℝ) / Q48R) - Real.sqrt (Real.sqrt T)) * (Real.sqrt ((s48 : ℝ) / Q48R) + Real.sqrt (Real.sqrt T)) =
                (s48 : ℝ) / Q48R - Real.sqrt T := by
              have hs1 := Real.sq_sqrt (div_nonneg (Nat.cast_nonneg s48) Q48R_pos.le)
              have hs2 := Real.sq_sqrt (Real.sqrt_nonneg T)
              nlinarith only [hs1, hs2]
            have hdiv : Real.sqrt ((s48 : ℝ) / Q48R) - Real.sqrt (Real.sqrt T) =
                ((s48 : ℝ) / Q48R - Real.sqrt T) / (Real.sqrt ((s48 : ℝ) / Q48R) + Real.sqrt (Real.sqrt T)) := by
              rw [eq_div_iff (by linarith only [hden])]; exact hmul
            rw [hdiv, abs_div, abs_of_pos (show 0 < Real.sqrt ((s48 : ℝ) / Q48R) + Real.sqrt (Real.sqrt T) by linarith only [hden])]
            calc _ ≤ (2 / Q48R) / 2 := div_le_div₀ (div_nonneg zero_le_two Q48R_pos.le) hs48Err (by norm_num) hden
              _ = 1 / Q48R := by ring
          exact (abs_sub_le ((q48 : ℝ) / Q48R) (Real.sqrt ((s48 : ℝ) / Q48R)) (Real.sqrt (Real.sqrt T))).trans (by linarith only [hA, hB])
        have hq48Ge : 1.9 ≤ (q48 : ℝ) / Q48R := by
          have hq : (2 : ℝ) / Q48R ≤ 0.1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
          linarith only [(abs_le.mp hq48Err).1, h2, hq]
        have hdiv := abs_nat_div_sub_le (Nat.shiftLeft 1 96) q48 hq48Pos
        have h1 : |(invQ48 : ℝ) / Q48R - ((q48 : ℝ) / Q48R)⁻¹| ≤ 1 / Q48R := by
          have h96 : ((Nat.shiftLeft 1 96 : Nat) : ℝ) = Q48R * Q48R := by
            rw [nat_shiftLeft_mul, one_mul, show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl, Q96R_eq_Q48R_sq]
          have heq : (invQ48 : ℝ) / Q48R - ((q48 : ℝ) / Q48R)⁻¹ =
              ((invQ48 : ℝ) - ((Nat.shiftLeft 1 96 : Nat) : ℝ) / (q48 : ℝ)) / Q48R := by
            rw [h96, inv_div, sub_div, div_right_comm _ (q48 : ℝ) Q48R, mul_div_cancel_right₀ _ Q48R_pos.ne']
          rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hdiv Q48R_pos.le
        have h2d : |((q48 : ℝ) / Q48R)⁻¹ - (Real.sqrt (Real.sqrt T))⁻¹| ≤ 1 / Q48R := by
          have heq : ((q48 : ℝ) / Q48R)⁻¹ - (Real.sqrt (Real.sqrt T))⁻¹ =
              -((q48 : ℝ) / Q48R - Real.sqrt (Real.sqrt T)) / (((q48 : ℝ) / Q48R) * Real.sqrt (Real.sqrt T)) := by
            rw [inv_sub_inv (by linarith only [hq48Ge]) (by linarith only [h2])]; ring
          rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos (show 0 < (q48 : ℝ) / Q48R by linarith only [hq48Ge]) (show 0 < Real.sqrt (Real.sqrt T) by linarith only [h2]))]
          calc _ ≤ (2 / Q48R) / (1.9 * 2) := div_le_div₀ (div_nonneg zero_le_two Q48R_pos.le) hq48Err (by norm_num) (mul_le_mul hq48Ge h2 (by norm_num) (by linarith only [hq48Ge]))
            _ = (1 / 1.9) / Q48R := by ring
            _ ≤ 1 / Q48R := div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
        rw [hTneg14]
        exact (abs_sub_le ((invQ48 : ℝ) / Q48R) (((q48 : ℝ) / Q48R)⁻¹) (Real.sqrt (Real.sqrt T))⁻¹).trans (by linarith only [h1, h2d])
      have hTneg14Le : T ^ (-(1 / 4) : ℝ) ≤ 1 / 2 := by
        have h4 : (2 : ℝ) ≤ T ^ (1 / 4 : ℝ) := by
          have h1 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
          calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
            _ = (16 : ℝ) ^ (1 / 4 : ℝ) := by rw [h1]
            _ ≤ T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hT16 (by norm_num)
        rw [Real.rpow_neg hTpos.le, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
        exact (inv_le_inv₀ (by linarith only [h4]) (by norm_num)).mpr h4
      have hinvQLe : (invQ48 : ℝ) / Q48R ≤ 0.6 := by
        have hq : (3 : ℝ) / Q48R ≤ 0.1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
        linarith [(abs_le.mp hinvQErr).2]
      have hcorrAbs : |n48Val corrB| ≤ 3 := by
        have hq : ((2 ^ 28 : Nat) : ℝ) / Q48R ≤ 0.1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
        linarith [abs_sub_abs_le_abs_sub (n48Val corrB) (correction pR), abs_correction_le' hp0 hp1]
      have hinvQVal : n48Val (Nat.add B48 invQ48) = (invQ48 : ℝ) / Q48R := by
        unfold n48Val B48R; rw [nat_add_eq, Nat.cast_add]; ring
      have htermMul := n48Mul_approx (n48Mul_noUnder_of_abs (x := corrB) (y := Nat.add B48 invQ48)
        (by rw [hinvQVal, abs_of_nonneg (div_nonneg (Nat.cast_nonneg invQ48) Q48R_pos.le)]
            calc |n48Val corrB| * ((invQ48 : ℝ) / Q48R) ≤ 3 * 0.6 :=
                  mul_le_mul hcorrAbs hinvQLe (div_nonneg (Nat.cast_nonneg invQ48) Q48R_pos.le) (by norm_num)
              _ ≤ 2048 := by norm_num))
      rw [hinvQVal, ← htermB] at htermMul
      have htermErr : |n48Val termB - T ^ (-(1 / 4) : ℝ) * correction pR| ≤
          ((Nat.shiftLeft 1 30 : Nat) : ℝ) / Q48R := by
        have hsp : n48Val corrB * ((invQ48 : ℝ) / Q48R) - T ^ (-(1 / 4) : ℝ) * correction pR =
            n48Val corrB * ((invQ48 : ℝ) / Q48R - T ^ (-(1 / 4) : ℝ)) +
            (n48Val corrB - correction pR) * T ^ (-(1 / 4) : ℝ) := by ring
        have h2 : |n48Val corrB * ((invQ48 : ℝ) / Q48R) - T ^ (-(1 / 4) : ℝ) * correction pR| ≤
            9 / Q48R + ((2 ^ 28 : Nat) : ℝ) / Q48R := by
          rw [hsp]
          have hA : |n48Val corrB * ((invQ48 : ℝ) / Q48R - T ^ (-(1 / 4) : ℝ))| ≤ 9 / Q48R := by
            rw [abs_mul]; calc _ ≤ 3 * (3 / Q48R) := mul_le_mul hcorrAbs hinvQErr (abs_nonneg _) (by norm_num)
              _ = 9 / Q48R := by ring
          have hB : |(n48Val corrB - correction pR) * T ^ (-(1 / 4) : ℝ)| ≤ ((2 ^ 28 : Nat) : ℝ) / Q48R := by
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hTpos _)]
            calc _ ≤ (((2 ^ 28 : Nat) : ℝ) / Q48R) * (1 / 2) := mul_le_mul hcorrSpec hTneg14Le (Real.rpow_nonneg hTpos.le _) (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)
              _ ≤ ((2 ^ 28 : Nat) : ℝ) / Q48R := by
                  have : (0 : ℝ) ≤ ((2 ^ 28 : Nat) : ℝ) / Q48R := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
                  linarith
          exact (abs_add_le _ _).trans (add_le_add hA hB)
        have hnum : 1 / Q48R + 9 / Q48R + ((2 ^ 28 : Nat) : ℝ) / Q48R ≤ ((Nat.shiftLeft 1 30 : Nat) : ℝ) / Q48R := by
          rw [nat_shiftLeft_mul, one_mul, ← add_div, ← add_div]
          refine div_le_div_of_nonneg_right ?_ Q48R_pos.le; norm_num
        exact (abs_sub_le (n48Val termB) (n48Val corrB * ((invQ48 : ℝ) / Q48R)) (T ^ (-(1 / 4) : ℝ) * correction pR)).trans (by linarith only [htermMul, h2, hnum])
      have htermAbs : |n48Val termB| ≤ 3 := by
        have hq : (1 : ℝ) / Q48R ≤ 0.1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
        have hm : |n48Val corrB * ((invQ48 : ℝ) / Q48R)| ≤ 1.8 := by
          rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)]
          calc _ ≤ 3 * 0.6 := mul_le_mul hcorrAbs hinvQLe (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le) (by norm_num)
            _ = 1.8 := by norm_num
        linarith only [abs_sub_abs_le_abs_sub (n48Val termB) (n48Val corrB * ((invQ48 : ℝ) / Q48R)), htermMul, hm, hq]
      have hzApproxErr : |n48Val zN48 - hardyZApproximantRS₀ tR| ≤
          (mainErr48 : ℝ) / Q48R + ((Nat.shiftLeft 1 30 : Nat) : ℝ) / Q48R := by
        have hland : Nat.land cert.ν 1 = cert.ν % 2 := by simpa using nat_land_mask cert.ν 1
        unfold hardyZApproximantRS₀; rw [hfloor]
        rw [hzN48, hland]
        by_cases hev : cert.ν % 2 = 0
        · simp only [Nat.beq_eq.mpr hev, ite_true]
          have hsubV : n48Val (n48Sub msN48 termB) = n48Val msN48 - n48Val termB :=
            n48Sub_val_of_abs_3000 (by linarith only [hmsAbs2080]) (by linarith only [htermAbs])
          have hpow : (-1 : ℝ) ^ cert.ν = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
          rw [hsubV, hpow, one_mul]
          have hsp : (n48Val msN48 - n48Val termB) -
              (mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR cert.ν - T ^ (-(1 / 4) : ℝ) * correction pR) =
              (n48Val msN48 - mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR cert.ν) -
              (n48Val termB - T ^ (-(1 / 4) : ℝ) * correction pR) := by ring
          rw [hsp]; exact (abs_sub _ _).trans (add_le_add hmainErr htermErr)
        · have hb : Nat.beq (cert.ν % 2) 0 = false := Bool.eq_false_iff.mpr fun hc => hev (Nat.eq_of_beq_eq_true hc)
          simp only [hb, Bool.false_eq_true, ite_false]
          have haddV : n48Val (n48Add msN48 termB) = n48Val msN48 + n48Val termB :=
            n48Add_val_of_abs_3000 (by linarith only [hmsAbs2080]) (by linarith only [htermAbs])
          have hpow : (-1 : ℝ) ^ cert.ν = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by clear * - hev; omega))
          rw [haddV, hpow]
          have hsp : (n48Val msN48 + n48Val termB) -
              (mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR cert.ν - (-1) * T ^ (-(1 / 4) : ℝ) * correction pR) =
              (n48Val msN48 - mainSumOfPhase (riemannSiegelThetaApproximant 2 0 tR) tR cert.ν) +
              (n48Val termB - T ^ (-(1 / 4) : ℝ) * correction pR) := by ring
          rw [hsp]; exact (abs_add_le _ _).trans (add_le_add hmainErr htermErr)
      have hzDist : |Zeta.hardyZ tR - n48Val zN48| ≤
          ((Nat.add (Nat.add mainErr48 (Nat.shiftLeft 1 30)) errRS0_48 : Nat) : ℝ) / Q48R := by
        simp only [nat_add_eq, Nat.cast_add, add_div]
        rw [abs_sub_comm] at hzApproxErr
        exact (abs_sub_le (Zeta.hardyZ tR) (hardyZApproximantRS₀ tR) (n48Val zN48)).trans (by linarith only [hremLe, hzApproxErr])
      exact sign_of_n48_bound hzDist hstrict hsign

/-! ### 6b. Tree-Traversal Soundness (`checkLeafItems`, `extAndCheckTree`, `strictlySortedLt`) -/

private theorem splitBigsHi_len (sh : Nat) (bigs : List Nat) :
    (splitBigsHi sh bigs).length = bigs.length := by
  induction bigs with
  | nil => rfl
  | cons _ _ ih => simp [splitBigsHi, ih]

private theorem splitBigsHi_get (sh : Nat) : ∀ (bigs : List Nat) (r : Nat) (hr : r < bigs.length),
    (splitBigsHi sh bigs)[r]'(by rw [splitBigsHi_len]; exact hr) = Nat.shiftRight bigs[r] sh
  | [], _, hr => by simp at hr
  | _ :: _, 0, _ => rfl
  | _ :: bs, r + 1, hr => splitBigsHi_get sh bs r (by simp at hr; omega)

private theorem splitBigsLo_len (sh : Nat) : ∀ (bigs his : List Nat),
    bigs.length = his.length → (splitBigsLo sh bigs his).length = bigs.length
  | [], [], _ => rfl
  | _ :: bs, _ :: hs, h => by simp [splitBigsLo]; exact splitBigsLo_len sh bs hs (by simp at h; omega)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem splitBigsLo_get (sh : Nat) : ∀ (bigs his : List Nat) (hlen : bigs.length = his.length)
    (r : Nat) (hr : r < bigs.length),
    (splitBigsLo sh bigs his)[r]'(by rw [splitBigsLo_len sh bigs his hlen]; exact hr) =
      Nat.sub bigs[r] (Nat.shiftLeft (his[r]'(by omega)) sh)
  | [], [], _, _, hr => by simp at hr
  | _ :: _, _ :: _, _, 0, _ => rfl
  | _ :: bs, _ :: hs, hlen, r + 1, hr =>
    splitBigsLo_get sh bs hs (by simp at hlen; omega) r (by simp at hr; omega)
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h

private theorem xor_even_odd (b : Bool) (i : Nat) :
    xor (!b) (i % 2 == 1) = xor b ((i + 1) % 2 == 1) := by
  have hmod : (i + 1) % 2 = 1 - i % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> cases b <;> simp [hmod, h]

private theorem xor_add_parity (b : Bool) (n i : Nat) :
    xor (xor b (n % 2 == 1)) (i % 2 == 1) = xor b ((n + i) % 2 == 1) := by
  have hmod : (n + i) % 2 = (n % 2 + i % 2) % 2 := Nat.add_mod n i 2
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
    cases b <;> simp [hmod, hn, hi]

private theorem IdxTree.Covers.mem_bounds {kM1 lo w : Nat} {ms : List Nat} {t : IdxTree}
    (h : IdxTree.Covers kM1 lo w ms t) :
    ∀ m ∈ ms, lo ≤ m + kM1 ∧ m + kM1 < lo + w := by
  induction h with
  | empty _ _ => intro _ hm; cases hm
  | leaf lo w ms hw hB => intro m hm; have := hB m hm; omega
  | node lo wL wR msL msR l r _ _ ihL ihR =>
    intro m hm
    rcases List.mem_append.mp hm with h1 | h2
    · have := ihL m h1; omega
    · have := ihR m h2; omega

private theorem IdxTree.Covers.eq_nil_of_empty {kM1 lo w : Nat} {ms : List Nat}
    (h : IdxTree.Covers kM1 lo w ms .empty) : ms = [] := by
  cases h; rfl

private theorem checkLeafItems_sound {kM1 cIdx ν : Nat} {tp : WindowThetaPlan}
    {h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 : Nat}
    {orderSums : List (Nat × Nat)} {lo wChunk : Nat} {chunks : List Nat}
    {P : Bool → Nat → Prop} :
    ∀ (ms : List Nat) (wantNeg wantOut : Bool),
      (∀ m ∈ ms, ∀ wn : Bool,
        checkOneSampleDirect cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
          orderSums (Nat.mul (Nat.sub (Nat.add m kM1) lo) KRON_SLOT) wChunk chunks wn m = true →
        P wn m) →
      checkLeafItems kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
        orderSums lo wChunk chunks wantNeg ms = some wantOut →
      wantOut = xor wantNeg (ms.length % 2 == 1) ∧
      ∀ (i : Nat) (hi : i < ms.length), P (xor wantNeg (i % 2 == 1)) ms[i]
  := by
  intro ms
  induction ms with
  | nil =>
    intro wantNeg wantOut _ h
    simp only [checkLeafItems, Option.some.injEq] at h
    exact ⟨by cases wantNeg <;> simp [h], fun i hi => by simp at hi⟩
  | cons m rest ih =>
    intro wantNeg wantOut hOne h
    have hcons : checkLeafItems kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
        orderSums lo wChunk chunks wantNeg (m :: rest) =
      if checkOneSampleDirect cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
          orderSums (Nat.mul (Nat.sub (Nat.add m kM1) lo) KRON_SLOT) wChunk chunks wantNeg m then
        checkLeafItems kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
          orderSums lo wChunk chunks (!wantNeg) rest
      else none := rfl
    rw [hcons] at h
    cases hok : checkOneSampleDirect cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
        orderSums (Nat.mul (Nat.sub (Nat.add m kM1) lo) KRON_SLOT) wChunk chunks wantNeg m
    · rw [hok] at h; cases h
    rw [hok] at h
    have hPm := hOne m (.head _) wantNeg hok
    have ⟨hOut, hRest⟩ := ih (!wantNeg) wantOut (fun x hx => hOne x (.tail _ hx)) h
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, hOut, xor_even_odd]
    · intro i hi
      cases i with
      | zero => simpa [show xor wantNeg false = wantNeg by cases wantNeg <;> rfl] using hPm
      | succ j =>
        have hj : j < rest.length := by simp at hi; omega
        have := hRest j hj
        rw [xor_even_odd] at this; exact this

private theorem extAndCheckTree_sound {kM1 cIdx ν : Nat} {tp : WindowThetaPlan}
    {h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 : Nat}
    {orderSums : List (Nat × Nat)} {wOrig : Nat} {origBigs : List Nat}
    {P : Bool → Nat → Prop}
    (hOne : ∀ (m : Nat) (wn : Bool) (shBits wChunk : Nat) (chunks : List Nat),
      chunks.length = origBigs.length →
      Nat.land (Nat.shiftRight wChunk shBits) KRON_MASK264 =
        Nat.land (Nat.shiftRight wOrig ((m + kM1) * KRON_SLOT)) KRON_MASK264 →
      (∀ (r : Nat) (hr1 : r < chunks.length) (hr2 : r < origBigs.length),
        Nat.land (Nat.shiftRight chunks[r] shBits) KRON_MASK264 =
          Nat.land (Nat.shiftRight origBigs[r] ((m + kM1) * KRON_SLOT)) KRON_MASK264) →
      checkOneSampleDirect cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
        orderSums shBits wChunk chunks wn m = true →
      P wn m) :
    ∀ {lo w : Nat} {ms : List Nat} {t : IdxTree},
      IdxTree.Covers kM1 lo w ms t →
      ∀ {wBig : Nat} {bigs : List Nat} {wantNeg wantOut : Bool},
      bigs.length = origBigs.length →
      (∀ m ∈ ms,
        Nat.land (Nat.shiftRight wBig ((m + kM1 - lo) * KRON_SLOT)) KRON_MASK264 =
          Nat.land (Nat.shiftRight wOrig ((m + kM1) * KRON_SLOT)) KRON_MASK264 ∧
        ∀ (r : Nat) (hr1 : r < bigs.length) (hr2 : r < origBigs.length),
          Nat.land (Nat.shiftRight bigs[r] ((m + kM1 - lo) * KRON_SLOT)) KRON_MASK264 =
            Nat.land (Nat.shiftRight origBigs[r] ((m + kM1) * KRON_SLOT)) KRON_MASK264) →
      extAndCheckTree kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
        orderSums t wBig bigs wantNeg = some wantOut →
      wantOut = xor wantNeg (ms.length % 2 == 1) ∧
      ∀ (i : Nat) (hi : i < ms.length), P (xor wantNeg (i % 2 == 1)) ms[i] := by
  intro lo w ms t hCov
  induction hCov with
  | empty lo w =>
    intro wBig bigs wantNeg wantOut _ _ h
    simp only [extAndCheckTree, Option.some.injEq] at h
    exact ⟨by cases wantNeg <;> simp [h], fun i hi => by simp at hi⟩
  | leaf lo w ms hw hB =>
    intro wBig bigs wantNeg wantOut hlen hSlice h
    unfold extAndCheckTree at h
    refine checkLeafItems_sound ms wantNeg wantOut (fun m hm wn hok => ?_) h
    have hs := hSlice m hm
    have hsh : Nat.mul (Nat.sub (Nat.add m kM1) lo) KRON_SLOT = (m + kM1 - lo) * KRON_SLOT := by
      rw [nat_mul_eq, nat_sub_eq, nat_add_eq]
    rw [hsh] at hok
    exact hOne m wn ((m + kM1 - lo) * KRON_SLOT) wBig bigs hlen hs.1 hs.2 hok
  | node lo wL wR msL msR l r hl hr ihL ihR =>
    intro wBig bigs wantNeg wantOut hlen hSlice h
    set sh := wL * KRON_SLOT
    have hhiLen : (splitBigsHi sh bigs).length = origBigs.length := by rw [splitBigsHi_len, hlen]
    have hloLen : (splitBigsLo sh bigs (splitBigsHi sh bigs)).length = origBigs.length := by
      rw [splitBigsLo_len sh bigs (splitBigsHi sh bigs) (splitBigsHi_len sh bigs).symm, hlen]
    have hSliceL : ∀ m ∈ msL,
        Nat.land (Nat.shiftRight (Nat.sub wBig (Nat.shiftLeft (Nat.shiftRight wBig sh) sh)) ((m + kM1 - lo) * KRON_SLOT)) KRON_MASK264 =
          Nat.land (Nat.shiftRight wOrig ((m + kM1) * KRON_SLOT)) KRON_MASK264 ∧
        ∀ (idx : Nat) (hr1 : idx < (splitBigsLo sh bigs (splitBigsHi sh bigs)).length) (hr2 : idx < origBigs.length),
          Nat.land (Nat.shiftRight (splitBigsLo sh bigs (splitBigsHi sh bigs))[idx] ((m + kM1 - lo) * KRON_SLOT)) KRON_MASK264 =
            Nat.land (Nat.shiftRight origBigs[idx] ((m + kM1) * KRON_SLOT)) KRON_MASK264 := by
      intro m hm
      have hmb := hl.mem_bounds m hm
      have hposLe : (m + kM1 - lo) * KRON_SLOT + KRON_SLOT ≤ sh := by
        dsimp only [sh]; unfold KRON_SLOT; omega
      have hs := hSlice m (List.mem_append_left _ hm)
      refine ⟨(shift_slice_lo wBig sh ((m + kM1 - lo) * KRON_SLOT) hposLe).trans hs.1, fun idx hr1 hr2 => ?_⟩
      have hrB : idx < bigs.length := by omega
      rw [splitBigsLo_get sh bigs (splitBigsHi sh bigs) (splitBigsHi_len sh bigs).symm idx hrB,
        splitBigsHi_get sh bigs idx hrB]
      exact (shift_slice_lo bigs[idx] sh ((m + kM1 - lo) * KRON_SLOT) hposLe).trans (hs.2 idx hrB hr2)
    have hSliceR : ∀ m ∈ msR,
        Nat.land (Nat.shiftRight (Nat.shiftRight wBig sh) ((m + kM1 - (lo + wL)) * KRON_SLOT)) KRON_MASK264 =
          Nat.land (Nat.shiftRight wOrig ((m + kM1) * KRON_SLOT)) KRON_MASK264 ∧
        ∀ (idx : Nat) (hr1 : idx < (splitBigsHi sh bigs).length) (hr2 : idx < origBigs.length),
          Nat.land (Nat.shiftRight (splitBigsHi sh bigs)[idx] ((m + kM1 - (lo + wL)) * KRON_SLOT)) KRON_MASK264 =
            Nat.land (Nat.shiftRight origBigs[idx] ((m + kM1) * KRON_SLOT)) KRON_MASK264 := by
      intro m hm
      have hmb := hr.mem_bounds m hm
      have hposAdd : sh + (m + kM1 - (lo + wL)) * KRON_SLOT = (m + kM1 - lo) * KRON_SLOT := by
        dsimp only [sh]; rw [← add_mul]; congr 1; omega
      have hs := hSlice m (List.mem_append_right _ hm)
      refine ⟨(shift_slice_hi wBig sh ((m + kM1 - (lo + wL)) * KRON_SLOT)).trans (by rw [hposAdd]; exact hs.1),
        fun idx hr1 hr2 => ?_⟩
      have hrB : idx < bigs.length := by omega
      rw [splitBigsHi_get sh bigs idx hrB]
      exact (shift_slice_hi bigs[idx] sh ((m + kM1 - (lo + wL)) * KRON_SLOT)).trans (by rw [hposAdd]; exact hs.2 idx hrB hr2)
    cases l with
    | empty =>
      have hnil := hl.eq_nil_of_empty; subst hnil
      simp only [List.nil_append]
      unfold extAndCheckTree at h
      exact ihR hhiLen hSliceR h
    | leaf lLo lMs =>
      cases r with
      | empty =>
        have hnil := hr.eq_nil_of_empty; subst hnil
        simp only [List.append_nil]
        unfold extAndCheckTree at h; dsimp only at h
        exact ihL hloLen hSliceL h
      | leaf rLo rMs =>
        unfold extAndCheckTree at h; dsimp only at h
        cases hLres : extAndCheckTree kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
            orderSums (.leaf lLo lMs) (Nat.sub wBig (Nat.shiftLeft (Nat.shiftRight wBig sh) sh))
            (splitBigsLo sh bigs (splitBigsHi sh bigs)) wantNeg with
        | none => rw [hLres] at h; cases h
        | some wantMid =>
          rw [hLres] at h; dsimp only at h
          have ⟨hMid, hP1⟩ := ihL hloLen hSliceL hLres
          have ⟨hOut, hP2⟩ := ihR hhiLen hSliceR h
          refine ⟨by rw [hOut, hMid, List.length_append, xor_add_parity], fun i hi => ?_⟩
          by_cases hlt : i < msL.length
          · rw [List.getElem_append_left hlt]; exact hP1 i hlt
          · have hge : msL.length ≤ i := Nat.le_of_not_lt hlt
            have hj : i - msL.length < msR.length := by simp at hi; omega
            rw [List.getElem_append_right hge]
            have h2 := hP2 (i - msL.length) hj
            rwa [hMid, xor_add_parity, show msL.length + (i - msL.length) = i by omega] at h2
      | node rSh rL rR =>
        unfold extAndCheckTree at h; dsimp only at h
        cases hLres : extAndCheckTree kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
            orderSums (.leaf lLo lMs) (Nat.sub wBig (Nat.shiftLeft (Nat.shiftRight wBig sh) sh))
            (splitBigsLo sh bigs (splitBigsHi sh bigs)) wantNeg with
        | none => rw [hLres] at h; cases h
        | some wantMid =>
          rw [hLres] at h; dsimp only at h
          have ⟨hMid, hP1⟩ := ihL hloLen hSliceL hLres
          have ⟨hOut, hP2⟩ := ihR hhiLen hSliceR h
          refine ⟨by rw [hOut, hMid, List.length_append, xor_add_parity], fun i hi => ?_⟩
          by_cases hlt : i < msL.length
          · rw [List.getElem_append_left hlt]; exact hP1 i hlt
          · have hge : msL.length ≤ i := Nat.le_of_not_lt hlt
            have hj : i - msL.length < msR.length := by simp at hi; omega
            rw [List.getElem_append_right hge]
            have h2 := hP2 (i - msL.length) hj
            rwa [hMid, xor_add_parity, show msL.length + (i - msL.length) = i by omega] at h2
    | node lSh lL lR =>
      cases r with
      | empty =>
        have hnil := hr.eq_nil_of_empty; subst hnil
        simp only [List.append_nil]
        unfold extAndCheckTree at h; dsimp only at h
        exact ihL hloLen hSliceL h
      | leaf rLo rMs =>
        unfold extAndCheckTree at h; dsimp only at h
        cases hLres : extAndCheckTree kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
            orderSums (.node lSh lL lR) (Nat.sub wBig (Nat.shiftLeft (Nat.shiftRight wBig sh) sh))
            (splitBigsLo sh bigs (splitBigsHi sh bigs)) wantNeg with
        | none => rw [hLres] at h; cases h
        | some wantMid =>
          rw [hLres] at h; dsimp only at h
          have ⟨hMid, hP1⟩ := ihL hloLen hSliceL hLres
          have ⟨hOut, hP2⟩ := ihR hhiLen hSliceR h
          refine ⟨by rw [hOut, hMid, List.length_append, xor_add_parity], fun i hi => ?_⟩
          by_cases hlt : i < msL.length
          · rw [List.getElem_append_left hlt]; exact hP1 i hlt
          · have hge : msL.length ≤ i := Nat.le_of_not_lt hlt
            have hj : i - msL.length < msR.length := by simp at hi; omega
            rw [List.getElem_append_right hge]
            have h2 := hP2 (i - msL.length) hj
            rwa [hMid, xor_add_parity, show msL.length + (i - msL.length) = i by omega] at h2
      | node rSh rL rR =>
        unfold extAndCheckTree at h; dsimp only at h
        cases hLres : extAndCheckTree kM1 cIdx ν tp h96 halfDu96 halfAlpha96 tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2
            orderSums (.node lSh lL lR) (Nat.sub wBig (Nat.shiftLeft (Nat.shiftRight wBig sh) sh))
            (splitBigsLo sh bigs (splitBigsHi sh bigs)) wantNeg with
        | none => rw [hLres] at h; cases h
        | some wantMid =>
          rw [hLres] at h; dsimp only at h
          have ⟨hMid, hP1⟩ := ihL hloLen hSliceL hLres
          have ⟨hOut, hP2⟩ := ihR hhiLen hSliceR h
          refine ⟨by rw [hOut, hMid, List.length_append, xor_add_parity], fun i hi => ?_⟩
          by_cases hlt : i < msL.length
          · rw [List.getElem_append_left hlt]; exact hP1 i hlt
          · have hge : msL.length ≤ i := Nat.le_of_not_lt hlt
            have hj : i - msL.length < msR.length := by simp at hi; omega
            rw [List.getElem_append_right hge]
            have h2 := hP2 (i - msL.length) hj
            rwa [hMid, xor_add_parity, show msL.length + (i - msL.length) = i by omega] at h2

private theorem strictlySortedLt_sound (M : Nat) : ∀ (xs : List Nat),
    strictlySortedLt M xs = true → (∀ x ∈ xs, x < M) ∧ List.Pairwise (· < ·) xs
  | [], _ => ⟨by simp, .nil⟩
  | [x], h => by
    simp only [strictlySortedLt] at h
    exact ⟨fun y hy => by simp at hy; rw [hy]; exact Nat.blt_eq.mp h, by simp⟩
  | x :: y :: rest, h => by
    simp only [strictlySortedLt, Bool.and_eq_true] at h
    have hxy : x < y := Nat.blt_eq.mp h.1
    have ⟨hMem, hPair⟩ := strictlySortedLt_sound M (y :: rest) h.2
    refine ⟨fun z hz => by
      cases hz with
      | head => exact hxy.trans (hMem y (.head _))
      | tail _ hzt => exact hMem z hzt,
      List.pairwise_cons.mpr ⟨fun z hz => by
        cases hz with
        | head => exact hxy
        | tail _ hzt => exact hxy.trans ((List.pairwise_cons.mp hPair).1 z hzt), hPair⟩⟩

/-! ### 6c. `collectConvOrders` Helpers and Top-Level `checkOSWindow_sound` -/

private theorem collectConvOrders_len {R K pConv : Nat} {hasPartial : Bool} {pb : PackBundle}
    (hR : R ≤ 8) : (collectConvOrders R K pConv hasPartial pb).length = R := by
  unfold collectConvOrders; simp [hR]

private theorem collectConvOrders_get {R K pConv : Nat} {hasPartial : Bool} {pb : PackBundle}
    (hR : R ≤ 8) (r : Nat) (hr : r < R) :
    (collectConvOrders R K pConv hasPartial pb)[r]'(by rw [collectConvOrders_len hR]; exact hr) =
      finalizeOrder K pConv hasPartial (pb.getSt r) := by
  unfold collectConvOrders
  simp only [List.getElem_map, List.getElem_take]
  have h8 : r < 8 := by omega
  interval_cases r <;> rfl

private theorem maxL1Aux_ge_acc : ∀ (os : List ConvOrderProd) (acc : Nat), acc ≤ maxL1Aux os acc
  | [], acc => le_rfl
  | o :: rest, acc => by
    unfold maxL1Aux
    have h1 : acc ≤ (if Nat.ble acc o.l1A then o.l1A else acc) := by
      split_ifs with h
      · exact Nat.le_of_ble_eq_true h
      · exact le_rfl
    exact h1.trans (maxL1Aux_ge_acc rest _)

private theorem maxL1Aux_ge_mem : ∀ (os : List ConvOrderProd) (acc : Nat),
    ∀ o ∈ os, o.l1A ≤ maxL1Aux os acc
  | [], _, _, h => by cases h
  | o :: rest, acc, x, hx => by
    unfold maxL1Aux
    cases hx with
    | head =>
      have h1 : o.l1A ≤ (if Nat.ble acc o.l1A then o.l1A else acc) := by
        split_ifs with h
        · exact le_rfl
        · have : ¬ (acc ≤ o.l1A) := fun hc => h (Nat.ble_eq.mpr hc)
          omega
      exact h1.trans (maxL1Aux_ge_acc rest _)
    | tail _ hxt => exact maxL1Aux_ge_mem rest _ x hxt

private theorem maxConvErrAux_ge_acc : ∀ (os : List ConvOrderProd) (acc : Nat), acc ≤ maxConvErrAux os acc
  | [], acc => le_rfl
  | o :: rest, acc => by
    unfold maxConvErrAux
    have h1 : acc ≤ (if Nat.ble acc o.convErr48 then o.convErr48 else acc) := by
      split_ifs with h
      · exact Nat.le_of_ble_eq_true h
      · exact le_rfl
    exact h1.trans (maxConvErrAux_ge_acc rest _)

private theorem maxConvErrAux_ge_mem : ∀ (os : List ConvOrderProd) (acc : Nat),
    ∀ o ∈ os, o.convErr48 ≤ maxConvErrAux os acc
  | [], _, _, h => by cases h
  | o :: rest, acc, x, hx => by
    unfold maxConvErrAux
    cases hx with
    | head =>
      have h1 : o.convErr48 ≤ (if Nat.ble acc o.convErr48 then o.convErr48 else acc) := by
        split_ifs with h
        · exact le_rfl
        · have : ¬ (acc ≤ o.convErr48) := fun hc => h (Nat.ble_eq.mpr hc)
          omega
      exact h1.trans (maxConvErrAux_ge_acc rest _)
    | tail _ hxt => exact maxConvErrAux_ge_mem rest _ x hxt

private theorem extractBigs_len : ∀ (os : List ConvOrderProd), (extractBigs os).length = os.length
  | [] => rfl
  | _ :: rest => by simp [extractBigs, extractBigs_len rest]

private theorem extractBigs_get : ∀ (os : List ConvOrderProd) (r : Nat) (hr : r < os.length),
    (extractBigs os)[r]'(by rw [extractBigs_len]; exact hr) = os[r].bigProd
  | [], _, hr => by simp at hr
  | _ :: _, 0, _ => rfl
  | _ :: rest, r + 1, hr => extractBigs_get rest r (by simp at hr; omega)

private theorem extractSums_len : ∀ (os : List ConvOrderProd), (extractSums os).length = os.length
  | [] => rfl
  | _ :: rest => by simp [extractSums, extractSums_len rest]

private theorem extractSums_get : ∀ (os : List ConvOrderProd) (r : Nat) (hr : r < os.length),
    (extractSums os)[r]'(by rw [extractSums_len]; exact hr) = (os[r].sumARe, os[r].sumAIm)
  | [], _, hr => by simp at hr
  | _ :: _, 0, _ => rfl
  | _ :: rest, r + 1, hr => extractSums_get rest r (by simp at hr; omega)

/-- Soundness of `checkOSWindowFromPB`: given ANY `pb : PackBundle` satisfying the binning
    and packing invariants (from either monolithic `sieveBinPackAux` or chunked `sieveDirectFull`),
    `checkOSWindowFromPB cert pb = true` proves strict alternating signs of `Zeta.hardyZ` at EVERY
    certified grid sample in `cert.sampleIdxs`! -/
theorem checkOSWindowFromPB_sound {cert : OSWindowCert} {pb : PackBundle} (hValid : cert.Valid)
    (hPbSpec : ∀ (hR8 : cert.R ≤ 8) (hK1 : 1 ≤ cert.K) (hKLe : cert.K ≤ 65536) (hνLe : cert.ν ≤ 80000)
      (hShift : cert.tShift ≤ 80) (hduShift : cert.duShift ≤ 80) (hM1 : 1 ≤ cert.M) (hcIdx : cert.cIdx < cert.M)
      (hν1 : 1 ≤ cert.ν) (hνGe4 : 4 ≤ cert.ν)
      (hAlphaLe : Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96 ≤ 2 ^ 100)
      (hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
      (hHalfDuUb : Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1 ≤ 2 ^ 98)
      (hgapDiv : Nat.shiftLeft cert.maxGap80 16 ≤
        Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2 +
        (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2) / 1024)
      (htcLe : tCenter cert ≤ 40000000001),
      let beta96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      ∃ bins : Nat → Finset Nat,
        pb.kIdx = cert.K ∧
        (∀ k < cert.K, ∀ m ∈ bins k, 1 ≤ m ∧ m ≤ cert.ν) ∧
        (∀ k < cert.K, ∀ m ∈ bins k,
          |Real.log m - (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2)))| ≤
            ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) ∧
        (∀ k1 < cert.K, ∀ k2 < cert.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
        (∀ m, 1 ≤ m → m ≤ cert.ν → ∃ k < cert.K, m ∈ bins k) ∧
        pb.Good (tCenter cert) (duR cert / 2) ((beta96 : ℝ) / Q96R) cert.R bins)
    (hok : checkOSWindowFromPB cert pb = true) :
    (∀ m ∈ cert.sampleIdxs, m < cert.M) ∧
    List.Pairwise (· < ·) cert.sampleIdxs ∧
    ∀ (i : Nat) (hi : i < cert.sampleIdxs.length),
      if xor cert.initNeg (i % 2 == 1) then
        Zeta.hardyZ (gridPoint cert cert.sampleIdxs[i]) < 0
      else
        0 < Zeta.hardyZ (gridPoint cert cert.sampleIdxs[i]) := by
  unfold checkOSWindowFromPB at hok
  obtain ⟨hBasic, hok⟩ := if_false_eq_true hok
  have hB : cert.tShift ≤ 80 ∧ cert.duShift ≤ 80 ∧ 1 ≤ cert.R ∧ cert.R ≤ 8 ∧
      1 ≤ cert.M ∧ cert.cIdx < cert.M ∧ 1 ≤ cert.ν ∧ 1 ≤ cert.K ∧
      strictlySortedLt cert.M cert.sampleIdxs = true := by
    have hT := not_bool_not_eq_true hBasic
    simp only [Bool.and_eq_true] at hT
    exact ⟨Nat.le_of_ble_eq_true hT.1.1.1.1.1.1.1.1,
      Nat.le_of_ble_eq_true hT.1.1.1.1.1.1.1.2,
      Nat.le_of_ble_eq_true hT.1.1.1.1.1.1.2,
      Nat.le_of_ble_eq_true hT.1.1.1.1.1.2,
      Nat.le_of_ble_eq_true hT.1.1.1.1.2,
      Nat.blt_eq.mp hT.1.1.1.2,
      Nat.le_of_ble_eq_true hT.1.1.2,
      Nat.le_of_ble_eq_true hT.1.2,
      hT.2⟩
  obtain ⟨hShift, hduShift, hR1, hR8, hM1, hcIdx, hν1, hK1, hSortB⟩ := hB
  have ⟨hMemM, hPair⟩ := strictlySortedLt_sound cert.M cert.sampleIdxs hSortB
  cases hRSopt : checkWindowRSBounds cert
  · rw [hRSopt] at hok; cases hok
  rename_i p; rcases p with ⟨tNegQuarterHi48, errRS0_48⟩
  rw [hRSopt] at hok; dsimp only at hok
  have ⟨hνGe4, hRS⟩ := checkWindowRSBounds_spec hShift hM1 hRSopt
  cases hTPopt : buildWindowThetaPlan cert
  · rw [hTPopt] at hok; cases hok
  rename_i tp
  rw [hTPopt] at hok; dsimp only at hok
  have htp := buildWindowThetaPlan_spec hValid hShift hM1 hcIdx hTPopt
  -- Prove `cert.ν ≤ 80000` directly from `htp.htEndLe` (`t_m ≤ 4 * 10^{10}`) and `⌊√(t_m / 2π)⌋₊ = cert.ν`!
  have hνLe : cert.ν ≤ 80000 := by
    have hRS0 := hRS 0 (by omega)
    have ht0Le : gridPoint cert 0 ≤ 40000000000 := (gridPoint_mono cert (Nat.zero_le _)).trans htp.htEndLe
    have hTlt : gridPoint cert 0 / (2 * Real.pi) < (80001 : ℝ) ^ 2 := by
      have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hsqLt : Real.sqrt (gridPoint cert 0 / (2 * Real.pi)) < 80001 := by
      rw [Real.sqrt_lt' (by norm_num)]; exact hTlt
    have hfl : (cert.ν : ℝ) < 80001 := by
      rw [← hRS0.2.1]; exact (Nat.floor_le (Real.sqrt_nonneg _)).trans_lt hsqLt
    have hnat : cert.ν < 80001 := by exact_mod_cast hfl
    omega
  obtain ⟨hDepthGuard, hok⟩ := if_false_eq_true hok
  set tcNum := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
  set h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
  set du96 := Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)
  set halfDu96 := Nat.shiftRight du96 1
  set alpha96 := Nat.shiftRight (Nat.mul du96 h96) 96
  set halfAlpha96 := Nat.shiftRight alpha96 1
  set maxGap96 := Nat.shiftLeft cert.maxGap80 16
  have hDG : 2 ^ 77 ≤ halfDu96 ∧ halfDu96 ≤ 2 ^ 98 := by
    have hT := not_bool_not_eq_true hDepthGuard
    simp only [Bool.and_eq_true] at hT
    exact ⟨by simpa [nat_shiftLeft_mul] using Nat.le_of_ble_eq_true hT.1,
      by simpa [nat_shiftLeft_mul] using Nat.le_of_ble_eq_true hT.2⟩
  have hHalfDuPos : 0 < halfDu96 := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hDG.1
  cases hCoreOpt : buildBluesteinCore alpha96 cert.K cert.M cert.cIdx
  · rw [hCoreOpt] at hok; cases hok
  rename_i core
  rw [hCoreOpt] at hok; dsimp only at hok
  obtain ⟨_, hKLe, _, hMLe, _, hAlphaLe, hcoreK, hcoreM, hcoreC, hcoreBeta, hcoreStep,
    cRe, cIm, hpConv, hwConv, hcBound, hcErr⟩ := buildBluesteinCore_spec hCoreOpt
  obtain ⟨hTailGuard, hokExt⟩ := if_false_eq_true hok
  set hasPartial := !Nat.beq pb.slotInChunk 0
  set convProds := collectConvOrders cert.R cert.K core.pConv hasPartial pb
  set maxL1 := maxL1Aux convProds 0
  set maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
  set maxDelta96 := Nat.mul h96 maxDeltaIdx
  set maxZ48 := Nat.add (Nat.shiftRight (Nat.mul maxDelta96 halfDu96) 144) 2
  set maxGapZ48 := Nat.add (Nat.shiftRight (Nat.mul maxDelta96 maxGap96) 144) 2
  have hTG : maxL1 ≤ Nat.shiftLeft 1000 30 ∧ maxZ48 ≤ Nat.shiftRight Q48 1 ∧
      maxGap96 ≤ Nat.add halfDu96 (Nat.shiftRight halfDu96 10) := by
    have hT := not_bool_not_eq_true hTailGuard
    simp only [Bool.and_eq_true] at hT
    exact ⟨Nat.le_of_ble_eq_true hT.1.1, Nat.le_of_ble_eq_true hT.1.2, Nat.le_of_ble_eq_true hT.2⟩
  have hduEven : du96 = 2 * (du96 / 2) := by
    dsimp only [du96]; rw [nat_shiftLeft_mul, nat_sub_eq]
    have h2 : 2 ^ (96 - cert.duShift) = 2 * 2 ^ (95 - cert.duShift) := by
      rw [← pow_succ', show 95 - cert.duShift + 1 = 96 - cert.duShift by clear * - hduShift; omega]
    rw [h2, ← mul_assoc, mul_comm cert.duNum 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hhalfEqDiv : halfDu96 = du96 / 2 := by dsimp only [halfDu96]; rw [nat_shiftRight_div]; rfl
  have hgapDiv : maxGap96 ≤ du96 / 2 + (du96 / 2) / 1024 := by
    have := hTG.2.2; rw [nat_add_eq, nat_shiftRight_div, hhalfEqDiv] at this; exact this
  have hHalfDuLb : 2 ^ 77 ≤ halfDu96 := hDG.1
  have hdu96R : (du96 : ℝ) / Q96R = duR cert := by
    dsimp only [du96]; unfold duR Q96R
    rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow]
    have hpow : ((2 ^ 96 : Nat) : ℝ) = (2 : ℝ) ^ cert.duShift * (2 : ℝ) ^ (96 - cert.duShift) := by
      rw [← pow_add, show cert.duShift + (96 - cert.duShift) = 96 by clear * - hduShift; omega]; norm_cast
    rw [hpow, Nat.cast_ofNat, mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), Nat.cast_pow, Nat.cast_ofNat]
  have hh96R : (h96 : ℝ) / Q96R = hR cert := by
    dsimp only [h96]; unfold hR Q96R
    rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow]
    have hpow : ((2 ^ 96 : Nat) : ℝ) = (2 : ℝ) ^ cert.tShift * (2 : ℝ) ^ (96 - cert.tShift) := by
      rw [← pow_add, show cert.tShift + (96 - cert.tShift) = 96 by clear * - hShift; omega]; norm_cast
    rw [hpow, Nat.cast_ofNat, mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), Nat.cast_pow, Nat.cast_ofNat]
  have hhdEq : duR cert / 2 = ((du96 / 2 : Nat) : ℝ) / Q96R := by
    rw [← hdu96R]; conv_lhs => rw [hduEven]
    rw [Nat.cast_mul]; push_cast; ring
  have htcLe : tCenter cert ≤ 40000000001 :=
    ((gridPoint_mono cert (Nat.le_sub_one_of_lt hcIdx)).trans htp.htEndLe).trans (by norm_num)
  obtain ⟨bins, hpbK, hBinsB, hBinsGap0, hBinsDisj, hBinsCov, hpbGood0⟩ :=
    hPbSpec hR8 hK1 hKLe hνLe hShift hduShift hM1 hcIdx hν1 hνGe4 hAlphaLe hHalfDuLb hDG.2 hgapDiv htcLe
  have hpbGood : pb.Good (tCenter cert) (duR cert / 2) ((core.beta96 : ℝ) / Q96R) cert.R bins := by
    rw [hcoreBeta]; exact hpbGood0
  -- Check `hduAlpha : |2 * betaR - duR * hR| ≤ 2 / Q96R`
  have hduAlpha : |2 * ((core.beta96 : ℝ) / Q96R) - (2 * (duR cert / 2)) * hR cert| ≤ 2 / Q96R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul du96 h96) 96
    have hq : ((2 ^ 96 : Nat) : ℝ) = Q96R := rfl; rw [hq] at hsh
    have hA : |(alpha96 : ℝ) / Q96R - duR cert * hR cert| ≤ 1 / Q96R := by
      have heq : (alpha96 : ℝ) / Q96R - duR cert * hR cert =
          ((alpha96 : ℝ) - ((Nat.mul du96 h96 : Nat) : ℝ) / Q96R) / Q96R := by
        rw [← hdu96R, ← hh96R, nat_mul_eq, Nat.cast_mul]; ring
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hsh Q96R_pos.le
    have hB : |2 * ((core.beta96 : ℝ) / Q96R) - (alpha96 : ℝ) / Q96R| ≤ 1 / Q96R := by
      have hb : 2 * core.beta96 ≤ alpha96 ∧ alpha96 ≤ 2 * core.beta96 + 1 := by
        rw [hcoreBeta, nat_shiftRight_div, pow_one]; clear * -; omega
      have h1 : 2 * (core.beta96 : ℝ) ≤ (alpha96 : ℝ) := by exact_mod_cast hb.1
      have h2 : (alpha96 : ℝ) ≤ 2 * (core.beta96 : ℝ) + 1 := by exact_mod_cast hb.2
      have heq : 2 * ((core.beta96 : ℝ) / Q96R) - (alpha96 : ℝ) / Q96R =
          (2 * (core.beta96 : ℝ) - (alpha96 : ℝ)) / Q96R := by ring
      rw [heq, abs_div, abs_of_pos Q96R_pos]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩) Q96R_pos.le
    rw [show 2 * (duR cert / 2) = duR cert by ring]
    exact (abs_sub_le (2 * ((core.beta96 : ℝ) / Q96R)) ((alpha96 : ℝ) / Q96R) (duR cert * hR cert)).trans (by linarith only [hA, hB])
  -- Apply `buildSampleIdxTree_covers` and `extAndCheckTree_sound`!
  set maxConvErr48 := maxConvErrAux convProds 0
  set bigs := extractBigs convProds
  set sums := extractSums convProds
  set totalSlots := Nat.sub (Nat.add (Nat.mul 2 cert.K) cert.M) 1
  set idxTree := buildSampleIdxTree cert.K totalSlots cert.sampleIdxs
  set zPowHi := zPow48Hi maxGapZ48 cert.R Q48
  set taylorRad48 := Nat.add (Nat.div (Nat.mul (Nat.mul 4 (Nat.add (Nat.sqrt cert.ν) 1)) zPowHi) (factNat cert.R)) 4
  set tcInt := Nat.shiftRight tcNum cert.tShift
  set sieveErr48 := Nat.add (Nat.add (Nat.mul cert.ν (Nat.shiftLeft 1 12))
    (Nat.shiftRight (Nat.mul (Nat.mul tcInt cert.ν) (Nat.add (Nat.sqrt cert.ν) 1)) 38)) 4096
  set baseErr48 := Nat.add (Nat.add taylorRad48 (Nat.mul 6 maxConvErr48)) sieveErr48
  set kBaBc2 := Nat.mul (Nat.mul (Nat.mul 2 cert.K) KRON_BA) KRON_BC
  cases hExt : extAndCheckTree (Nat.sub cert.K 1) cert.cIdx cert.ν tp h96 halfDu96 halfAlpha96
      tNegQuarterHi48 baseErr48 errRS0_48 kBaBc2 sums idxTree core.wConv bigs cert.initNeg
  · rw [hExt] at hokExt; cases hokExt
  rename_i wantOut
  have hTotLe : totalSlots ≤ 64 * 2 ^ 16 := by
    dsimp only [totalSlots]; rw [nat_sub_eq, nat_add_eq, nat_mul_eq]; clear * - hKLe hMLe; omega
  have hMemSlot : ∀ m ∈ cert.sampleIdxs, m + (cert.K - 1) < totalSlots := fun m hm => by
    have := hMemM m hm
    dsimp only [totalSlots]; rw [nat_sub_eq, nat_add_eq, nat_mul_eq]; clear * - hK1 this; omega
  obtain ⟨W, hCov⟩ := buildSampleIdxTree_covers hK1 hTotLe hMemSlot hPair
  have hBinSum : ∀ r < cert.R,
      ∑ k ∈ range cert.K, ‖binTarget (tCenter cert) (duR cert / 2)
        (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2))) (bins k) r‖ ≤ 580 := by
    intro r hr
    have h1 : ∀ k ∈ range cert.K,
        ‖binTarget (tCenter cert) (duR cert / 2)
          (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2))) (bins k) r‖ ≤
        ∑ n ∈ bins k, (1 / Real.sqrt n) * (1.002 : ℝ) ^ 7 := by
      intro k hk
      have hkLt := Finset.mem_range.mp hk
      unfold binTarget
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hnB := hBinsB k hkLt n hn
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_dirTerm _ hnB.1]
      have hgapN := hBinsGap0 k hkLt n hn
      have hscaled : |(Real.log n - (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2)))) / (duR cert / 2)| ≤ 1.002 := by
        have hduHalfPos : 0 < du96 / 2 := by rw [← hhalfEqDiv]; exact hHalfDuPos
        have hduHalfPosR : 0 < duR cert / 2 := by rw [hhdEq]; exact div_pos (Nat.cast_pos.mpr hduHalfPos) Q96R_pos
        rw [abs_div, abs_of_pos hduHalfPosR, div_le_iff₀ hduHalfPosR]
        have h1m : (maxGap96 : ℝ) / Q96R ≤ 1.001 * (duR cert / 2) := by
          rw [hhdEq, ← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
          have h1n : (maxGap96 : ℝ) ≤ (du96 / 2 : Nat) + ((du96 / 2) / 1024 : Nat) := by exact_mod_cast hgapDiv
          have h2n : (((du96 / 2) / 1024 : Nat) : ℝ) ≤ ((du96 / 2 : Nat) : ℝ) / 1024 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1024)]
            exact_mod_cast Nat.div_mul_le_self (du96 / 2) 1024
          linarith
        have h2m : 64 * ((n - 1 : Nat) : ℝ) / Q96R ≤ 0.001 * (duR cert / 2) := by
          rw [hhdEq, ← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
          have hnR : ((n - 1 : Nat) : ℝ) ≤ 80000 := by exact_mod_cast (by clear * - hnB hνLe; omega : n - 1 ≤ 80000)
          have hduR : (2 ^ 77 : ℝ) ≤ ((du96 / 2 : Nat) : ℝ) := by exact_mod_cast (by rwa [← hhalfEqDiv])
          have hnum : (64 : ℝ) * 80000 ≤ 0.001 * (2 ^ 77 : ℝ) := by norm_num
          linarith
        linarith
      have hpow := (pow_le_pow_left₀ (abs_nonneg _) hscaled r).trans (pow_le_pow_right₀ (by norm_num) (by clear * - hr hR8; omega : r ≤ 7))
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    calc _ ≤ ∑ k ∈ range cert.K, ∑ n ∈ bins k, (1 / Real.sqrt n) * (1.002 : ℝ) ^ 7 := Finset.sum_le_sum h1
      _ = ∑ n ∈ Finset.Icc 1 cert.ν, (1 / Real.sqrt n) * (1.002 : ℝ) ^ 7 :=
          sum_bins_eq_Icc ⟨hBinsB, hBinsDisj, hBinsCov⟩ _
      _ = (∑ n ∈ Finset.Icc 1 cert.ν, (1 : ℝ) / Real.sqrt n) * (1.002 : ℝ) ^ 7 := by rw [← Finset.sum_mul]
      _ ≤ (2 * Real.sqrt cert.ν) * (1.002 : ℝ) ^ 7 :=
          mul_le_mul_of_nonneg_right (sum_inv_sqrt_le cert.ν) (by positivity)
      _ ≤ (2 * 285) * (1.002 : ℝ) ^ 7 := by
          have hsq : Real.sqrt cert.ν ≤ 285 := by
            have : (cert.ν : ℝ) ≤ 285 ^ 2 := by
              have hle : (cert.ν : ℝ) ≤ 80000 := by exact_mod_cast hνLe
              linarith
            exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 285)])
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 580 := by norm_num
  have hConvGe : 2 * cert.K * 2 ^ 18 + 1024 ≤ maxConvErr48 ∧ 9 * (maxL1 >>> 12) ≤ maxConvErr48 := by
    have hlenP : convProds.length = cert.R := collectConvOrders_len hR8
    have h0lt : 0 < convProds.length := by clear * - hlenP hR1; omega
    have hmem0 : convProds[0]'h0lt ∈ convProds := List.getElem_mem h0lt
    have hge0 := maxConvErrAux_ge_mem convProds 0 convProds[0] hmem0
    have h0eq : convProds[0] = finalizeOrder cert.K core.pConv hasPartial (pb.getSt 0) :=
      collectConvOrders_get hR8 0 (by clear * - hR1; omega)
    have h1 : 2 * cert.K * 2 ^ 18 + 1024 ≤ maxConvErr48 := by
      have hdef : (finalizeOrder cert.K core.pConv hasPartial (pb.getSt 0)).convErr48 =
          9 * ((pb.getSt 0).l1A >>> 12) + 2 * cert.K * 2 ^ 18 + 1024 := by
        unfold finalizeOrder; simp only [nat_add_eq, nat_mul_eq, nat_shiftLeft_mul, one_mul]; rfl
      rw [h0eq, hdef] at hge0; clear * - hge0; omega
    -- Also `maxL1` is attained at some order `r*` (since `convProds` is nonempty and `acc = 0`):
    have hex : ∃ o ∈ convProds, maxL1 = o.l1A := by
      have haux : ∀ (os : List ConvOrderProd) (acc : Nat),
          maxL1Aux os acc = acc ∨ ∃ o ∈ os, maxL1Aux os acc = o.l1A := by
        intro os; induction os with
        | nil => intro acc; exact .inl rfl
        | cons x xs ih =>
          intro acc; unfold maxL1Aux
          rcases ih (if Nat.ble acc x.l1A then x.l1A else acc) with heq | ⟨y, hy, heq⟩
          · by_cases hb : Nat.ble acc x.l1A = true
            · simp only [hb, ite_true] at heq ⊢; exact .inr ⟨x, .head _, heq⟩
            · simp only [hb] at heq ⊢; exact .inl heq
          · exact .inr ⟨y, .tail _ hy, heq⟩
      rcases haux convProds 0 with h0 | ⟨o, ho, heq⟩
      · exact ⟨convProds[0], hmem0, by have := maxL1Aux_ge_mem convProds 0 convProds[0] hmem0; dsimp only [maxL1]; clear * - h0 this; omega⟩
      · exact ⟨o, ho, heq⟩
    obtain ⟨oStar, hoStar, hmaxEq⟩ := hex
    obtain ⟨rStar, hrStar, hrEq⟩ := List.mem_iff_getElem.mp hoStar
    have hrLtR : rStar < cert.R := by clear * - hrStar hlenP; omega
    have hgeStar := maxConvErrAux_ge_mem convProds 0 oStar hoStar
    have hoDef : oStar = finalizeOrder cert.K core.pConv hasPartial (pb.getSt rStar) := by
      rw [← hrEq]; exact collectConvOrders_get hR8 rStar hrLtR
    have h2 : 9 * (maxL1 >>> 12) ≤ maxConvErr48 := by
      have hl1Eq : oStar.l1A = (pb.getSt rStar).l1A := by rw [hoDef]; rfl
      have hceEq : oStar.convErr48 = 9 * ((pb.getSt rStar).l1A >>> 12) + 2 * cert.K * 2 ^ 18 + 1024 := by
        rw [hoDef]; unfold finalizeOrder; simp only [nat_add_eq, nat_mul_eq, nat_shiftLeft_mul, one_mul]; rfl
      rw [hmaxEq, hl1Eq]; clear * - hgeStar hceEq; omega
    exact ⟨h1, h2⟩
  have ⟨_, hAll⟩ := extAndCheckTree_sound
    (wOrig := core.wConv) (origBigs := bigs) (ms := cert.sampleIdxs)
    (P := fun wn m => m < cert.M →
      if wn then Zeta.hardyZ (gridPoint cert m) < 0 else 0 < Zeta.hardyZ (gridPoint cert m))
    (fun m wn shBits wChunk chunks hlenCh hwSl hChSl hOneOk hmLt => by
      have hwOrig := kron_ones_extract hK1 hKLe hmLt
        (fun j hj => (hcBound j hj).1) (fun j hj => (hcBound j hj).2)
      dsimp only at hwOrig
      rw [nat_mul_eq, ← hpConv, ← hwConv,
        show m + cert.K - 1 = m + (cert.K - 1) by clear * - hK1; omega] at hwOrig
      rw [nat_sub_eq] at hwSl
      have hwChunk :
          let wRaw := Nat.land (Nat.shiftRight wChunk shBits) KRON_MASK264
          Nat.land wRaw KRON_MASK88 = ∑ k ∈ range cert.K, cRe (m + (cert.K - 1) - k) ∧
          Nat.shiftRight wRaw KRON_SUB = ∑ k ∈ range cert.K, cIm (m + (cert.K - 1) - k) := by
        dsimp only; rw [hwSl]; exact hwOrig
      have hlenC : chunks.length = cert.R := by rw [hlenCh, extractBigs_len, collectConvOrders_len hR8]
      have hlenS : sums.length = cert.R := by rw [extractSums_len, collectConvOrders_len hR8]
      refine checkOneSampleDirect_sound hmLt hShift hduShift hR1 hR8 hK1 hKLe hM1 hMLe hcIdx hν1 hνLe
        hHalfDuLb hAlphaLe htp (hRS m hmLt) ⟨hBinsB, hBinsDisj, hBinsCov⟩
        (fun k hk n hn => by
          simpa [maxGap96, show 2 * (duR cert / 2) = duR cert by ring] using hBinsGap0 k hk n hn)
        hTG.1 hTG.2.1 rfl rfl rfl rfl hConvGe hwChunk hlenC hlenS ?_ hOneOk
      intro r hr1 hr2
      have hrLtR : r < cert.R := by clear * - hr1 hlenC; omega
      have hrP : r < convProds.length := by rw [collectConvOrders_len hR8]; exact hrLtR
      have hrB : r < bigs.length := by rw [extractBigs_len]; exact hrP
      have hslotEq : Nat.land (Nat.shiftRight chunks[r] shBits) KRON_MASK264 =
          Nat.land (Nat.shiftRight (finalizeOrder cert.K core.pConv hasPartial (pb.getSt r)).bigProd
            ((m + (cert.K - 1)) * KRON_SLOT)) KRON_MASK264 := by
        have h1 := hChSl r hr1 hrB
        rw [extractBigs_get convProds r hrP, collectConvOrders_get hR8 r hrLtR] at h1
        rw [nat_sub_eq] at h1; exact h1
      have hsumEq : sums[r] = ((finalizeOrder cert.K core.pConv hasPartial (pb.getSt r)).sumARe,
          (finalizeOrder cert.K core.pConv hasPartial (pb.getSt r)).sumAIm) := by
        rw [extractSums_get convProds r hrP, collectConvOrders_get hR8 r hrLtR]
      have hstGood : (pb.getSt r).Good (tCenter cert) (duR cert / 2) ((core.beta96 : ℝ) / Q96R) r
          cert.K pb.slotInChunk bins := by
        rw [← hpbK]; exact hpbGood.2.2.2.2.2 r hrLtR
      have hfinL1 : (finalizeOrder cert.K core.pConv hasPartial (pb.getSt r)).l1A ≤ maxL1 := by
        have hmem : convProds[r]'hrP ∈ convProds := List.getElem_mem hrP
        have hle := maxL1Aux_ge_mem convProds 0 convProds[r] hmem
        rwa [collectConvOrders_get hR8 r hrLtR] at hle
      have hfinCE : (finalizeOrder cert.K core.pConv hasPartial (pb.getSt r)).convErr48 ≤ maxConvErr48 := by
        have hmem : convProds[r]'hrP ∈ convProds := List.getElem_mem hrP
        have hle := maxConvErrAux_ge_mem convProds 0 convProds[r] hmem
        rwa [collectConvOrders_get hR8 r hrLtR] at hle
      have hfinSpec := (finalizeOrder_spec hK1 hKLe hM1 hMLe hcIdx hduAlpha hpConv hcBound hcErr hstGood
        (hfinL1.trans hTG.1) (hBinSum r hrLtR)).2.2.2 m hmLt
      have hpartEq : hasPartial = (!Nat.beq pb.slotInChunk 0) := rfl
      have hbetaEq : ((core.beta96 : ℝ) / Q96R) = ((halfAlpha96 : ℝ) / Q96R) := by rw [hcoreBeta]
      rw [hslotEq, hsumEq]
      constructor
      · have h1 := hfinSpec.1
        rw [hbetaEq, show 2 * (duR cert / 2) = duR cert by ring] at h1
        have hceR : ((finalizeOrder cert.K core.pConv hasPartial (pb.getSt r)).convErr48 : ℝ) / Q48R ≤
            (maxConvErr48 : ℝ) / Q48R := div_le_div_of_nonneg_right (by exact_mod_cast hfinCE) Q48R_pos.le
        linarith
      · have h2 := hfinSpec.2
        have hl1R : ((finalizeOrder cert.K core.pConv hasPartial (pb.getSt r)).l1A : ℝ) / Q30R ≤
            (maxL1 : ℝ) / Q30R := div_le_div_of_nonneg_right (by exact_mod_cast hfinL1) Q30R_pos.le
        linarith)
    (by rw [nat_sub_eq]; exact hCov) rfl
    (fun m _ => ⟨by simp only [Nat.sub_zero], fun r _ _ => by simp only [Nat.sub_zero]⟩) hExt
  exact ⟨hMemM, hPair, fun i hi => hAll i hi (hMemM cert.sampleIdxs[i] (List.getElem_mem hi))⟩

/-- MAIN SOUNDNESS THEOREM for the pure-`Init` pure-`Nat` 1-mul Kronecker OS-FFT verifier!
    Given ONLY `cert.Valid` (a verified mathematical anchor `(u0, log u0)`) and the kernel-checked
    Boolean `checkOSWindow cert = true`, proves strict alternating signs of `Zeta.hardyZ` at EVERY
    certified grid sample in `cert.sampleIdxs`! -/
theorem checkOSWindow_sound {cert : OSWindowCert} (hValid : cert.Valid)
    (hok : checkOSWindow cert = true) :
    (∀ m ∈ cert.sampleIdxs, m < cert.M) ∧
    List.Pairwise (· < ·) cert.sampleIdxs ∧
    ∀ (i : Nat) (hi : i < cert.sampleIdxs.length),
      if xor cert.initNeg (i % 2 == 1) then
        Zeta.hardyZ (gridPoint cert cert.sampleIdxs[i]) < 0
      else
        0 < Zeta.hardyZ (gridPoint cert cert.sampleIdxs[i]) := by
  unfold checkOSWindow at hok
  obtain ⟨hBasic, hok⟩ := if_false_eq_true hok
  have hB : cert.tShift ≤ 80 ∧ cert.duShift ≤ 80 ∧ 1 ≤ cert.R ∧ cert.R ≤ 8 ∧
      1 ≤ cert.M ∧ cert.cIdx < cert.M ∧ 1 ≤ cert.ν ∧ 1 ≤ cert.K ∧
      strictlySortedLt cert.M cert.sampleIdxs = true := by
    have hT := not_bool_not_eq_true hBasic
    simp only [Bool.and_eq_true] at hT
    exact ⟨Nat.le_of_ble_eq_true hT.1.1.1.1.1.1.1.1,
      Nat.le_of_ble_eq_true hT.1.1.1.1.1.1.1.2,
      Nat.le_of_ble_eq_true hT.1.1.1.1.1.1.2,
      Nat.le_of_ble_eq_true hT.1.1.1.1.1.2,
      Nat.le_of_ble_eq_true hT.1.1.1.1.2,
      Nat.blt_eq.mp hT.1.1.1.2,
      Nat.le_of_ble_eq_true hT.1.1.2,
      Nat.le_of_ble_eq_true hT.1.2,
      hT.2⟩
  obtain ⟨hShift, hduShift, hR1, hR8, hM1, hcIdx, hν1, hK1, _⟩ := hB
  cases hRSopt : checkWindowRSBounds cert
  · rw [hRSopt] at hok; cases hok
  rename_i p; rcases p with ⟨tNegQuarterHi48, errRS0_48⟩
  rw [hRSopt] at hok; dsimp only at hok
  have ⟨hνGe4, _⟩ := checkWindowRSBounds_spec hShift hM1 hRSopt
  cases hTPopt : buildWindowThetaPlan cert
  · rw [hTPopt] at hok; cases hok
  rename_i tp
  rw [hTPopt] at hok; dsimp only at hok
  obtain ⟨hDepthGuard, hok⟩ := if_false_eq_true hok
  set tcNum := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
  set h96 := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
  set du96 := Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)
  set halfDu96 := Nat.shiftRight du96 1
  set alpha96 := Nat.shiftRight (Nat.mul du96 h96) 96
  set maxGap96 := Nat.shiftLeft cert.maxGap80 16
  set d := if Nat.blt 1 cert.sieveDepth && Nat.blt (Nat.shiftRight cert.ν 1) (4 ^ (Nat.sub cert.sieveDepth 1))
           then Nat.sub cert.sieveDepth 1 else cert.sieveDepth
  have hDG : Nat.shiftRight cert.ν 1 < 4 ^ d ∧ 0 < halfDu96 ∧ halfDu96 ≤ 2 ^ 98 := by
    have hT := not_bool_not_eq_true hDepthGuard
    simp only [Bool.and_eq_true] at hT
    exact ⟨Nat.blt_eq.mp hT.1.1, Nat.blt_eq.mp hT.1.2,
      by simpa [nat_shiftLeft_mul] using Nat.le_of_ble_eq_true hT.2⟩
  cases hCoreOpt : buildBluesteinCore alpha96 cert.K cert.M cert.cIdx
  · rw [hCoreOpt] at hok; cases hok
  rename_i core
  rw [hCoreOpt] at hok; dsimp only at hok
  obtain ⟨_, hKLe, _, _, _, hAlphaLe, _, _, _, hcoreBeta, hcoreStep, _, _, _, _, _, _⟩ :=
    buildBluesteinCore_spec hCoreOpt
  cases hPbOpt : sieveBinPackAux tcNum cert.tShift d (Nat.shiftRight cert.ν 1) cert.R
      core.beta96 (buildSmallPrimes tcNum cert.tShift) core.step2Neg du96 maxGap96
      (Nat.div (Nat.shiftLeft 1 144) halfDu96)
      cert.ν 1 0 (FreqTree4.empty d) (Nat.sub cert.K 1) halfDu96 false
      BinAcc8.zero (PackBundle.init core.beta96)
  · rw [hPbOpt] at hok; cases hok
  rename_i pb
  rw [hPbOpt] at hok; dsimp only at hok
  obtain ⟨hTailGuard, _⟩ := if_false_eq_true hok
  have hTG22 : maxGap96 ≤ Nat.add halfDu96 (Nat.shiftRight halfDu96 10) := by
    have hT := not_bool_not_eq_true hTailGuard
    simp only [Bool.and_eq_true] at hT
    exact Nat.le_of_ble_eq_true hT.2
  have hduEven : du96 = 2 * (du96 / 2) := by
    dsimp only [du96]; rw [nat_shiftLeft_mul, nat_sub_eq]
    have h2 : 2 ^ (96 - cert.duShift) = 2 * 2 ^ (95 - cert.duShift) := by
      rw [← pow_succ', show 95 - cert.duShift + 1 = 96 - cert.duShift by clear * - hduShift; omega]
    rw [h2, ← mul_assoc, mul_comm cert.duNum 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hhalfEqDiv : halfDu96 = du96 / 2 := by dsimp only [halfDu96]; rw [nat_shiftRight_div]; rfl
  have hgapDiv : maxGap96 ≤ du96 / 2 + (du96 / 2) / 1024 := by
    rw [nat_add_eq, nat_shiftRight_div, hhalfEqDiv] at hTG22; exact hTG22
  have hHalfDuLb : 2 ^ 77 ≤ halfDu96 := by
    rw [hhalfEqDiv]
    exact sieve_halfDu_lb (by clear * - hνGe4; omega : 2 ≤ cert.ν) hK1 hKLe hDG.1 hduEven hgapDiv
      (by rw [← hhalfEqDiv]; rw [nat_sub_eq] at hPbOpt; exact hPbOpt)
  have hFromPB : checkOSWindowFromPB cert pb = true := by
    unfold checkOSWindowFromPB
    have hB' : (!(Nat.ble cert.tShift BITS80 && Nat.ble cert.duShift BITS80 &&
        Nat.ble 1 cert.R && Nat.ble cert.R 8 &&
        Nat.ble 1 cert.M && Nat.blt cert.cIdx cert.M &&
        Nat.ble 1 cert.ν && Nat.ble 1 cert.K &&
        strictlySortedLt cert.M cert.sampleIdxs)) = false := Bool.eq_false_iff.mpr hBasic
    rw [hB']; simp only [Bool.false_eq_true, ite_false, hRSopt, hTPopt]
    have hG' : (!(Nat.ble (Nat.shiftLeft 1 77) halfDu96 && Nat.ble halfDu96 (Nat.shiftLeft 1 98))) = false := by
      have h1 : Nat.ble (Nat.shiftLeft 1 77) halfDu96 = true :=
        Nat.ble_eq.mpr (by simpa [nat_shiftLeft_mul] using hHalfDuLb)
      have h2 : Nat.ble halfDu96 (Nat.shiftLeft 1 98) = true :=
        Nat.ble_eq.mpr (by simpa [nat_shiftLeft_mul] using hDG.2.2)
      rw [h1, h2]; rfl
    change (if (!(Nat.ble (Nat.shiftLeft 1 77) halfDu96 && Nat.ble halfDu96 (Nat.shiftLeft 1 98))) = true
            then false else _) = true
    rw [hG']; simp only [Bool.false_eq_true, ite_false]
    change (match buildBluesteinCore alpha96 cert.K cert.M cert.cIdx with | none => false | some core => _) = true
    rw [hCoreOpt]; dsimp only
    exact hok
  refine checkOSWindowFromPB_sound hValid (fun _ _ _ hνLe _ _ _ _ _ _ _ _ _ _ htcLe => ?_) hFromPB
  have hdu96R : (du96 : ℝ) / Q96R = duR cert := by
    dsimp only [du96]; unfold duR Q96R
    rw [nat_shiftLeft_mul, nat_sub_eq, Nat.cast_mul, Nat.cast_pow]
    have hpow : ((2 ^ 96 : Nat) : ℝ) = (2 : ℝ) ^ cert.duShift * (2 : ℝ) ^ (96 - cert.duShift) := by
      rw [← pow_add, show cert.duShift + (96 - cert.duShift) = 96 by clear * - hduShift; omega]; norm_cast
    rw [hpow, Nat.cast_ofNat, mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), Nat.cast_pow, Nat.cast_ofNat]
  have hhdEq : duR cert / 2 = ((du96 / 2 : Nat) : ℝ) / Q96R := by
    rw [← hdu96R]; conv_lhs => rw [hduEven]
    rw [Nat.cast_mul]; push_cast; ring
  have hbeta99 : core.beta96 ≤ 2 ^ 99 := by
    rw [hcoreBeta, nat_shiftRight_div]; exact (Nat.div_le_div_right hAlphaLe).trans (by decide)
  have htcEq : tCenter cert = (tcNum : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ) := by
    unfold tCenter gridPoint; dsimp only [tcNum]; simp only [nat_add_eq, nat_mul_eq]
  have hstepSpec : ‖cn48Val core.step2Neg - expI (-2 * ((core.beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R := by
    rw [hcoreStep]
    have hcs := cosSinNeg48_spec (hAlphaLe.trans (by decide : 2 ^ 100 ≤ 2 ^ 140))
    have h1 := norm_cn48Val_sub_expI_of_coords (by positivity : (0 : ℝ) ≤ 224 / Q48R) hcs.1 hcs.2
    have h2 : ‖expI (-((alpha96 : ℝ) / Q96R)) - expI (-2 * ((core.beta96 : ℝ) / Q96R))‖ ≤ 1 / Q96R := by
      refine (norm_expI_sub_expI_le _ _).trans ?_
      have hb : 2 * core.beta96 ≤ alpha96 ∧ alpha96 ≤ 2 * core.beta96 + 1 := by
        rw [hcoreBeta, nat_shiftRight_div, pow_one]; clear * -; omega
      have hR1 : 2 * (core.beta96 : ℝ) ≤ (alpha96 : ℝ) := by exact_mod_cast hb.1
      have hR2 : (alpha96 : ℝ) ≤ 2 * (core.beta96 : ℝ) + 1 := by exact_mod_cast hb.2
      have hsp : -((alpha96 : ℝ) / Q96R) - -2 * ((core.beta96 : ℝ) / Q96R) =
          (2 * (core.beta96 : ℝ) - (alpha96 : ℝ)) / Q96R := by ring
      rw [hsp, abs_div, abs_of_pos Q96R_pos]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) Q96R_pos.le
    have htri := norm_sub_le_norm_sub_add_norm_sub (cn48Val (cosSinNeg48 alpha96))
      (expI (-((alpha96 : ℝ) / Q96R))) (expI (-2 * ((core.beta96 : ℝ) / Q96R)))
    have hq : (1 : ℝ) / Q96R ≤ 1 / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    have h320 : 1.42 * (224 / Q48R) + 1 / Q48R ≤ 320 / Q48R := by
      rw [← mul_div_assoc, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    linarith
  have hinitGood : (PackBundle.init core.beta96).Good (tCenter cert) (duR cert / 2)
      ((core.beta96 : ℝ) / Q96R) cert.R (fun _ => ∅) := by
    refine ⟨rfl, rfl, Nat.zero_le _, ?_, by
      simp only [PackBundle.init, cn48Val_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
        expI_zero, sub_self, norm_zero]; positivity,
      fun r _ => ?_⟩
    · have hcs := cosSinNeg48_spec (hbeta99.trans (by decide : 2 ^ 99 ≤ 2 ^ 140))
      have h1 := norm_cn48Val_sub_expI_of_coords (by positivity) hcs.1 hcs.2
      have h2 : 1.42 * (224 / Q48R) ≤ 320 / Q48R := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
      have hθ : -((core.beta96 : ℝ) / Q96R) = -((core.beta96 : ℝ) / Q96R) * (2 * ((0 : Nat) : ℝ) + 1) := by ring
      rw [hθ] at h1
      simpa [PackBundle.init] using h1.trans h2
    · have hst : (PackBundle.init core.beta96).getSt r = OrderPackState.empty := by
        match r with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl
      rw [hst]; exact orderPackState_empty_good _ _ _ _ _
  have hspec := sieveBinPackAux_spec hR8 hK1 hKLe hνLe hbeta99 hDG.1 htcEq htcLe hstepSpec
      hduEven (by rw [hdu96R]; ring) hhdEq (by rwa [← hhalfEqDiv]) (by rw [← hhalfEqDiv]; exact hDG.2.2)
      hgapDiv (by rw [← hhalfEqDiv])
      cert.ν 1 0 (FreqTree4.empty d) (Nat.sub cert.K 1) halfDu96 false BinAcc8.zero (PackBundle.init core.beta96)
      (fun _ => ∅) ∅ pb le_rfl (by clear * - hν1; omega)
      ⟨FreqTree4.empty_full d, fun m _ _ hget => by simp [freqTree4_empty_get_none d m] at hget⟩
      (fun h => by clear * - h; omega) (by rw [nat_sub_eq]; simp only [PackBundle.init]; clear * - hK1; omega)
      (by simp [PackBundle.init, hhalfEqDiv]) (fun _ => rfl)
      (by simp [PackBundle.init]) (by simp) (by simp [PackBundle.init]) (by simp)
      (by simp [PackBundle.init]) (by simp [PackBundle.init]) (fun _ h1 h2 => by clear * - h1 h2; omega)
      ⟨by simp, by simp, fun _ _ => by simp [BinAcc8.getR_zero, cn48Val_zero, binTarget, binSieveErr]⟩
      hinitGood hPbOpt
  simpa only [hcoreBeta] using hspec

/-! ### 7. Verified Critical-Line Zeros, End-to-End `Buthe.CriticalLineOn`, and Adjacent-Window Gluing -/

/-- Consecutive pairs `(m_0, m_1), (m_1, m_2), ...` of a sample index list. -/
def adjacentPairs : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: adjacentPairs (b :: rest)
  | _ => []

theorem adjacentPairs_length : ∀ (xs : List Nat), (adjacentPairs xs).length = xs.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    simp only [adjacentPairs, List.length_cons, adjacentPairs_length (b :: rest)]
    omega

private theorem adjacentPairs_mem_get : ∀ (xs : List Nat) (p : Nat × Nat),
    p ∈ adjacentPairs xs → ∃ (i : Nat) (h1 : i + 1 < xs.length),
      p = (xs[i]'(by omega), xs[i + 1]'h1)
  | [], _, h => by cases h
  | [_], _, h => by cases h
  | a :: b :: rest, p, h => by
    simp only [adjacentPairs, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := adjacentPairs_mem_get (b :: rest) p hrest
      exact ⟨i + 1, by simp at hi ⊢; omega, rfl⟩

private theorem adjacentPairs_pairwise : ∀ (xs : List Nat),
    List.Pairwise (· < ·) xs → List.Pairwise (fun p q => p.2 ≤ q.1) (adjacentPairs xs)
  | [], _ => .nil
  | [_], _ => .nil
  | a :: b :: rest, h => by
    simp only [adjacentPairs]
    have hrest := (List.pairwise_cons.mp h).2
    refine List.pairwise_cons.mpr ⟨fun q hq => ?_, adjacentPairs_pairwise (b :: rest) hrest⟩
    obtain ⟨i, hi, rfl⟩ := adjacentPairs_mem_get (b :: rest) q hq
    cases i with
    | zero => exact le_rfl
    | succ j =>
      have hmem : (b :: rest)[j + 1] ∈ rest := by
        simp only [List.getElem_cons_succ]; exact List.getElem_mem _
      exact ((List.pairwise_cons.mp hrest).1 _ hmem).le

private theorem zero_in_open_of_opposite_signs {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hopp : Zeta.hardyZ a * Zeta.hardyZ b < 0) :
    ∃ t ∈ Set.Ioo a b, riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  have hcont : ContinuousOn Zeta.hardyZ (Set.Icc a b) :=
    continuousOn_hardyZ.mono fun t ht => ha.trans ht.1
  obtain ⟨t, ht, hzero⟩ : ∃ t ∈ Set.Icc a b, Zeta.hardyZ t = 0 := by
    rcases mul_neg_iff.mp hopp with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact intermediate_value_Icc' hab hcont ⟨hn.le, hp.le⟩
    · exact intermediate_value_Icc hab hcont ⟨hn.le, hp.le⟩
  have hne := ne_of_lt hopp
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 (fun heq => left_ne_zero_of_mul hne (heq ▸ hzero)),
    lt_of_le_of_ne ht.2 (fun heq => right_ne_zero_of_mul hne (heq ▸ hzero))⟩,
    (hardyZ_eq_zero_iff_riemannZeta (ha.trans ht.1)).mp hzero⟩

/-- Lift any alternating-sign witness on `cert.sampleIdxs` into `cert.sampleIdxs.length - 1`
    pairwise-disjoint critical-line zeros of `riemannZeta`! -/
theorem zeros_of_alternating_signs {cert : OSWindowCert}
    (hPair : List.Pairwise (· < ·) cert.sampleIdxs)
    (hSigns : ∀ (i : Nat) (hi : i < cert.sampleIdxs.length),
      if xor cert.initNeg (i % 2 == 1) then
        Zeta.hardyZ (gridPoint cert cert.sampleIdxs[i]) < 0
      else
        0 < Zeta.hardyZ (gridPoint cert cert.sampleIdxs[i])) :
    List.Pairwise (fun p q => gridPoint cert p.2 ≤ gridPoint cert q.1) (adjacentPairs cert.sampleIdxs) ∧
    ∀ p ∈ adjacentPairs cert.sampleIdxs,
      ∃ t : ℝ, gridPoint cert p.1 < t ∧ t < gridPoint cert p.2 ∧
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  refine ⟨(adjacentPairs_pairwise cert.sampleIdxs hPair).imp (fun h => gridPoint_mono cert h), fun p hp => ?_⟩
  obtain ⟨i, hi1, rfl⟩ := adjacentPairs_mem_get cert.sampleIdxs p hp
  have hi : i < cert.sampleIdxs.length := by omega
  have hs1 := hSigns i hi
  have hs2 := hSigns (i + 1) hi1
  have hord : cert.sampleIdxs[i] < cert.sampleIdxs[i + 1] :=
    List.pairwise_iff_getElem.mp hPair i (i + 1) hi hi1 (by omega)
  have hle : gridPoint cert cert.sampleIdxs[i] ≤ gridPoint cert cert.sampleIdxs[i + 1] :=
    gridPoint_mono cert hord.le
  have ha0 : 0 ≤ gridPoint cert cert.sampleIdxs[i] := by unfold gridPoint; positivity
  have hopp : Zeta.hardyZ (gridPoint cert cert.sampleIdxs[i]) *
      Zeta.hardyZ (gridPoint cert cert.sampleIdxs[i + 1]) < 0 := by
    have hpar : xor cert.initNeg ((i + 1) % 2 == 1) = !(xor cert.initNeg (i % 2 == 1)) := by
      have hmod : (i + 1) % 2 = 1 - i % 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> cases cert.initNeg <;> simp [hmod, h]
    rw [hpar] at hs2
    cases h1 : xor cert.initNeg (i % 2 == 1)
    · simp only [h1, Bool.false_eq_true, ite_false, Bool.not_false, ite_true] at hs1 hs2
      exact mul_neg_of_pos_of_neg hs1 hs2
    · simp only [h1, ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at hs1 hs2
      exact mul_neg_of_neg_of_pos hs1 hs2
  obtain ⟨t, ht, hζ⟩ := zero_in_open_of_opposite_signs ha0 hle hopp
  exact ⟨t, ht.1, ht.2, hζ⟩

/-- Every adjacent sample pair in a verified `OSWindowCert` contains a strict critical-line zero
    `riemannZeta (1/2 + I * t) = 0` inside the open interval `(gridPoint cert p.1, gridPoint cert p.2)`!
    Since all `sampleIdxs.length - 1` open intervals are pairwise disjoint, this certifies
    `cert.sampleIdxs.length - 1` distinct critical-line zeros of `riemannZeta`! -/
theorem checkOSWindow_zeros {cert : OSWindowCert} (hValid : cert.Valid)
    (hok : checkOSWindow cert = true) :
    List.Pairwise (fun p q => gridPoint cert p.2 ≤ gridPoint cert q.1) (adjacentPairs cert.sampleIdxs) ∧
    ∀ p ∈ adjacentPairs cert.sampleIdxs,
      ∃ t : ℝ, gridPoint cert p.1 < t ∧ t < gridPoint cert p.2 ∧
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  obtain ⟨_, hPair, hSigns⟩ := checkOSWindow_sound hValid hok
  exact zeros_of_alternating_signs hPair hSigns

/-- END-TO-END BRIDGE TO `Buthe.CriticalLineOn lo hi` (directly compatible with `Buthe.SliceZeroEvidence.tailOnLine`)!
    Combines:
    1. Pure-`Init` OS-FFT certificate (`checkOSWindow cert = true` with `[propext]` only),
    2. Endpoint containment (`lo ≤ gridPoint cert first` and `gridPoint cert last ≤ hi`),
    3. Upper zero-count bound (`ZetaWindow.count lo hi ≤ cert.sampleIdxs.length - 1`, e.g. from `FastRS` Turing bounds),
    to prove `Buthe.CriticalLineOn lo hi` AND simplicity (`(ZetaWindow.occurrences lo hi).Nodup`)! -/
theorem criticalLineOn_of_osWindow {lo hi : ℕ} {cert : OSWindowCert}
    (hValid : cert.Valid) (hok : checkOSWindow cert = true)
    (hEnds : ∀ p ∈ adjacentPairs cert.sampleIdxs,
      (lo : ℝ) ≤ gridPoint cert p.1 ∧ gridPoint cert p.2 ≤ (hi : ℝ))
    (hCount : ZetaWindow.count (lo : ℝ) (hi : ℝ) ≤ cert.sampleIdxs.length - 1) :
    Buthe.CriticalLineOn lo hi ∧ (ZetaWindow.occurrences (lo : ℝ) (hi : ℝ)).Nodup := by
  obtain ⟨hSep, hZeros⟩ := checkOSWindow_zeros hValid hok
  let inside : Nat × Nat → ℂ → Prop := fun p z => gridPoint cert p.1 < z.im ∧ z.im < gridPoint cert p.2
  have hDisj : (adjacentPairs cert.sampleIdxs).Pairwise fun p q => ∀ z, inside p z → inside q z → False :=
    hSep.imp fun hpq z hp hq => by linarith [hp.2, hq.1]
  have hWit : ∀ p ∈ adjacentPairs cert.sampleIdxs,
      ∃ z, z ∈ ZetaWindow.occurrences (lo : ℝ) (hi : ℝ) ∧ inside p z ∧ z.re = 1 / 2 := by
    intro p hp
    obtain ⟨t, ht1, ht2, hζ⟩ := hZeros p hp
    have hend := hEnds p hp
    refine ⟨1 / 2 + Complex.I * (t : ℂ), ZetaWindow.mem_occurrences.mpr ?_, ?_, by simp⟩
    · refine ⟨by simp, by simp; norm_num, ?_, ?_, hζ⟩
      · simp; linarith
      · simp; linarith
    · simp [inside, ht1, ht2]
  have hUpper : (ZetaWindow.occurrences (lo : ℝ) (hi : ℝ)).length ≤ (adjacentPairs cert.sampleIdxs).length := by
    rw [adjacentPairs_length]; exact hCount
  have iso := isolate_of_upper_bound hDisj hWit hUpper
  refine ⟨fun z hz => ?_, iso.simple⟩
  have hmem : z ∈ ZetaWindow.occurrences (lo : ℝ) (hi : ℝ) := ZetaWindow.mem_occurrences.mpr hz
  exact (iso.covers z hmem).1

/-- Glues two adjacent certified critical-line bands `[a, b]` and `[b, c]` at exact seam `b`. -/
theorem criticalLineOn_append {a b c : ℕ}
    (h1 : Buthe.CriticalLineOn a b) (h2 : Buthe.CriticalLineOn b c) :
    Buthe.CriticalLineOn a c := by
  intro z hz
  rcases le_or_gt z.im (b : ℝ) with hle | hgt
  · exact h1 z ⟨hz.1, hz.2.1, hz.2.2.1, hle, hz.2.2.2.2⟩
  · exact h2 z ⟨hz.1, hz.2.1, hgt, hz.2.2.2⟩

end Buthe.StageTwo.Opt.OSBridge
