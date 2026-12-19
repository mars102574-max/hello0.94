import Direct300.Kernel.Moments
import Direct300.Kernel.Euler

namespace Direct300.Kernel.Moments
open Native Enclosure Buthe.StageTwo.HighEndpoint
set_option autoImplicit false
set_option maxHeartbeats 1900000

def approx (p : Moments) (x : ℕ) : Option Rect :=
  let n := p.lengthN+1
  (powerTerm x n).bind fun q =>
  (times q (EMTail.projected x unit n 48 W)).bind fun last =>
  plus (p.evaluate x) last

theorem approx_ok {p : Moments} {x : ℕ} {z : Rect}
    (hp : p.Valid) (hx : 0 < x) (hc : p.covers x = true)
    (ok : p.approx x = some z) :
    Holds z (zetaApproximant (argZ x) 48 (p.lengthN+1)) := by
  have ht : Holds (EMTail.projected x unit (p.lengthN+1) 48 W)
      (EMTail.analytic (argZ x) (p.lengthN+1) 48) :=
    EMTail.checked x unit _ 48 W _ _ hx (by decide) (by decide +kernel) rfl
  simp only [approx,Option.bind_eq_some_iff] at ok
  obtain ⟨a,ha,t,htt,h⟩ := ok
  rw [BSN.zetaApproximant_eq_folded _ _ _ (Nat.succ_pos _)]
  exact plus_ok (evaluate_ok hp hc) (times_ok (powerTerm_ok (Nat.succ_pos _) ha) ht htt) h

def euler (p : Moments) (x : ℕ) : Option Bool :=
  if 0 < x && x + (2*48+2)*unit ≤ p.lengthN*unit && p.covers x then
    (p.approx x).bind fun z =>
    (project x z).bind fun v =>
    if marginOK x unit 48 (p.lengthN+1) p.lengthN z.1 z.2 v then some v.neg else none
  else none

theorem euler_ok {p : Moments} {x : ℕ} {b : Bool} (hp : p.Valid)
    (ok : p.euler x = some b) : Fine.signed (x,b) := by
  unfold euler at ok
  split at ok
  · rename_i hg
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hg
    simp only [Option.bind_eq_some_iff] at ok
    obtain ⟨z,hz,v,hv,h⟩ := ok
    split at h
    · rename_i hm
      cases h
      have he := approx_ok hp hg.1.1 hg.2 hz
      have hs := sign_of_grid x unit 48 (p.lengthN+1) p.lengthN z.1 z.2 v
        hg.1.1 (by decide) (Nat.succ_pos _) hg.1.2 he.1 he.2 (project_ok he hv) hm
      dsimp only at hs
      rw [sfrac_false_div] at hs
      exact hs
    · cases h
  · cases ok

def paired (x y : ℕ) (l r : Bool) : Bool :=
  match build x 1 (cap y) 2 with
  | none => false
  | some p => p.euler x == some l && p.euler y == some r

theorem paired_ok {x y : ℕ} {l r : Bool} (h : paired x y l r = true) :
    Fine.signed (x,l) ∧ Fine.signed (y,r) := by
  unfold paired at h
  split at h
  · contradiction
  · rename_i p hp
    have v := (build_ok hp).1
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨euler_ok v h.1,euler_ok v h.2⟩

end Direct300.Kernel.Moments
