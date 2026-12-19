import Psi094.EM.Bracket

/-! Head length 2047. The reciprocal square root is obtained by taking
the enclosed square root of the reciprocal. Zones share the same grid
checker and differ only in their Euler–Maclaurin parameters. -/
namespace Psi094.EM.Double
open Complex Finset Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure ZetaWindow HighEndpoint
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.OSFFTSincNarrow Buthe.Opt.OSFFTSincBridge
open Psi094.Interp Psi094.Interp.Cache
set_option autoImplicit false
set_option maxHeartbeats 1200000

inductive Zone where
  | low
  | mid
  | top
deriving DecidableEq

def numBernoulli : Zone → ℕ
  | .low => 22
  | .mid => 31
  | .top => 44

def maxOrdinate : Zone → ℕ
  | .low => 5280
  | .mid => 6840
  | .top => 8212

def context (z : Zone) (a : ThetaAnchor) : TailCtx :=
  { ctx a with
    N := 2048
    M := numBernoulli z
    tMax := maxOrdinate z
    invN := F128.ofRat false 1 2048
    logN := log2F.smul 11
    invSqrtN := (F128.ofRat false 1 2048).sqrt }

theorem context_valid (z : Zone) {a : ThetaAnchor} (ha : a.Valid) :
    (context z a).Valid := by
  have hv := ctx_valid ha
  have hinv : (F128.ofRat false 1 2048).Encloses ((2048:ℝ)⁻¹) := by
    simpa [sfrac_false_div] using F128.ofRat_encloses (by decide : 0 < 2048) false (a:=1)
  refine ⟨by norm_num [context],?_,hv.hMin,?_,?_,?_,?_,hv.hAnchor,hv.hPhase,?_⟩
  · cases z <;> norm_num [context,ctx,numBernoulli,maxOrdinate]
  · cases z <;> norm_num [context,ctx,numBernoulli,maxOrdinate]
  · simpa [context] using hinv
  · have hl : Real.log 2048 = (11:ℤ)*Real.log 2 := by
      rw [show (2048:ℝ) = 2^11 by norm_num,Real.log_pow]
      norm_num
    simpa [context,hl] using F128.smul_encloses 11 log2F_encloses
  · simpa [context,Real.sqrt_inv] using F128.sqrt_encloses hinv
  · cases z <;> norm_num [context,ctx,numBernoulli,maxOrdinate,Q,BITS]

def pairOK (z : Zone) (c : OSWindowCert) (eps : Nat) (lg : F128)
    (a : ThetaAnchor) (p : Pair) : Bool :=
  match head c eps lg p.x p.left, head c eps lg p.y p.right with
  | some l, some r =>
    checkPairWithHeads (context z a) (bernTable128.take (numBernoulli z)) (lift80 p.x) (lift80 p.y) l r
  | _,_ => false

theorem one (z : Zone) {c : OSWindowCert} {eps : Nat} {lg : F128} {a : ThetaAnchor} {p : Pair}
    (hc : Ready c) (hn : c.ν = 2047)
    (hl : lg.Encloses (Real.log (c.ν:ℝ))) (ha : a.Valid)
    (hs : certified (sampleOK c eps) [p.left,p.right])
    (hok : pairOK z c eps lg a p = true) : HasRoot (row p) := by
  unfold pairOK at hok
  cases hL : head c eps lg p.x p.left with
  | none => simp [hL] at hok
  | some l =>
    cases hR : head c eps lg p.y p.right with
    | none => simp [hL,hR] at hok
    | some r =>
      simp only [hL,hR] at hok
      have h1 := head_ok hc hl (hs _ (by simp)) hL
      have h2 := head_ok hc hl (hs _ (by simp)) hR
      rw [hn] at h1 h2
      have hlen : (bernTable128.take (numBernoulli z)).length=(context z a).M := by
        rw [List.length_take,bernTable128_length]
        cases z <;> rfl
      have h := checkPairWithHeads_sound (context_valid z ha) hlen
        (bernGood128_take bernTable128_good (numBernoulli z)) h1 h2 hok
      obtain ⟨u,hre,hlo,hhi,hζ⟩ := h
      dsimp only at hlo hhi
      rw [from80] at hlo hhi
      have hz : (1/2:ℂ) + I*(u.im:ℂ) = u := by apply Complex.ext <;> simp [hre]
      exact ⟨u.im,⟨hlo,hhi⟩,by rw [hz];exact hζ⟩

theorem batch (z : Zone) {c : OSWindowCert} {eps : Nat} {lg : F128} {a : ThetaAnchor}
    {xs : List Pair} (hc : Ready c) (hn : c.ν = 2047)
    (hl : lg.Encloses (Real.log (c.ν:ℝ))) (ha : a.Valid)
    (hs : certified (sampleOK c eps) (runs xs))
    (hok : xs.all (pairOK z c eps lg a) = true) : ∀ q ∈ rows xs, HasRoot q := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  refine one z hc hn hl ha ?_ (List.all_eq_true.mp hok p hp)
  intro r hr
  exact hs _ (List.mem_flatMap.mpr ⟨p,hp,hr⟩)

#print axioms context_valid
#print axioms batch
end Psi094.EM.Double
