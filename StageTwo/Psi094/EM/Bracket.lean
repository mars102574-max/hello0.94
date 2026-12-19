import Psi094.EM.Point
import Psi094.EM.Context

namespace Psi094.EM
open Complex Finset Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure ZetaWindow HighEndpoint
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.OSFFTSincNarrow Buthe.Opt.OSFFTSincBridge
open Psi094.Interp Psi094.Interp.Cache
set_option autoImplicit false
set_option maxHeartbeats 700000

structure Pair where
  x : Nat
  y : Nat
  left : Run
  right : Run

def runs (xs : List Pair) := xs.flatMap (fun p => [p.left,p.right])
def row (p : Pair) := (p.x,p.y)
def rows (xs : List Pair) := xs.map row

def ok (c : OSWindowCert) (eps : Nat) (lg : F128) (a : ThetaAnchor) (p : Pair) : Bool :=
  match head c eps lg p.x p.left, head c eps lg p.y p.right with
  | some l, some r =>
    checkPairWithHeads (ctx a) (bernTable128.take 16) (lift80 p.x) (lift80 p.y) l r
  | _,_ => false

def HasRoot (p : Nat × Nat) : Prop :=
  ∃ t ∈ Set.Ioo ((p.1:ℝ)/((2^20:ℕ):ℝ)) ((p.2:ℝ)/((2^20:ℕ):ℝ)),
    riemannZeta (1/2 + I*(t:ℂ)) = 0

lemma from80 (x : Nat) : (q80 (lift80 x):ℝ) = (x:ℝ)/((2^20:ℕ):ℝ) := by
  rw [← lift_real,sfrac_false_div,q80]
  push_cast
  norm_num

theorem bracket_zero {c : OSWindowCert} {eps : Nat} {lg : F128} {a : ThetaAnchor} {p : Pair}
    (hc : Ready c) (hn : c.ν = 1023)
    (hl : lg.Encloses (Real.log (c.ν:ℝ))) (ha : a.Valid)
    (hs : certified (sampleOK c eps) [p.left,p.right])
    (hok : ok c eps lg a p = true) : HasRoot (row p) := by
  unfold ok at hok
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
      have hlen : (bernTable128.take 16).length=(ctx a).M := by
        rw [List.length_take,bernTable128_length];rfl
      have h := checkPairWithHeads_sound (ctx_valid ha) hlen
        (bernGood128_take bernTable128_good 16) h1 h2 hok
      obtain ⟨z,hre,hlo,hhi,hζ⟩ := h
      dsimp only at hlo hhi
      rw [from80] at hlo hhi
      have hz : (1/2:ℂ) + I*(z.im:ℂ) = z := by apply Complex.ext <;> simp [hre]
      exact ⟨z.im,⟨hlo,hhi⟩,by rw [hz];exact hζ⟩

theorem batch_zero {c : OSWindowCert} {eps : Nat} {lg : F128} {a : ThetaAnchor}
    {xs : List Pair} (hc : Ready c) (hn : c.ν = 1023)
    (hl : lg.Encloses (Real.log (c.ν:ℝ))) (ha : a.Valid)
    (hs : certified (sampleOK c eps) (runs xs))
    (hok : xs.all (ok c eps lg a) = true) : ∀ q ∈ rows xs, HasRoot q := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  refine bracket_zero hc hn hl ha ?_ (List.all_eq_true.mp hok p hp)
  intro r hr
  exact hs _ (List.mem_flatMap.mpr ⟨p,hp,hr⟩)

#print axioms batch_zero
end Psi094.EM
