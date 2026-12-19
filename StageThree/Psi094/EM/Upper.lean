import Psi094.EM.Bracket

/-! Preserve the same 1023-term complex grid above height 2,000.
Only the length of the Euler–Maclaurin correction changes. -/
namespace Psi094.EM.Upper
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
  | .low => 20
  | .mid => 29
  | .top => 42

def maxOrdinate : Zone → ℕ
  | .low => 2650
  | .mid => 3410
  | .top => 4116

def context (z : Zone) (a : ThetaAnchor) : TailCtx :=
  { ctx a with M := numBernoulli z, tMax := maxOrdinate z }

theorem context_valid (z : Zone) {a : ThetaAnchor} (ha : a.Valid) :
    (context z a).Valid := by
  have hv := ctx_valid ha
  refine ⟨hv.hN,?_,hv.hMin,?_,hv.hInvN,hv.hLogN,hv.hInvSqrtN,hv.hAnchor,hv.hPhase,?_⟩
  · cases z <;> norm_num [context,ctx,numBernoulli,maxOrdinate]
  · cases z <;> norm_num [context,ctx,numBernoulli,maxOrdinate]
  · cases z <;> norm_num [context,ctx,numBernoulli,maxOrdinate,Q,BITS]

def pairOK (z : Zone) (c : OSWindowCert) (eps : Nat) (lg : F128)
    (a : ThetaAnchor) (p : Pair) : Bool :=
  match head c eps lg p.x p.left, head c eps lg p.y p.right with
  | some l, some r =>
    checkPairWithHeads (context z a) (bernTable128.take (numBernoulli z)) (lift80 p.x) (lift80 p.y) l r
  | _,_ => false

theorem one (z : Zone) {c : OSWindowCert} {eps : Nat} {lg : F128} {a : ThetaAnchor} {p : Pair}
    (hc : Ready c) (hn : c.ν = 1023)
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
    {xs : List Pair} (hc : Ready c) (hn : c.ν = 1023)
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
end Psi094.EM.Upper
