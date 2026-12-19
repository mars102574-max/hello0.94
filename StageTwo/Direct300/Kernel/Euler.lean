import Direct300.Kernel.Dirichlet
import Buthe.StageTwo.EMTail
import Buthe.StageTwo.HighEndpoint

/-! Independent enclosure for a point where the first-order Riemann–Siegel
remainder does not certify a sign. All 48 Bernoulli terms are checked. -/
namespace Direct300.Kernel
open Native Enclosure Buthe.StageTwo.HighEndpoint
set_option autoImplicit false
set_option maxHeartbeats 1600000

def cap (x : ℕ) := x / unit + 99
def stop (x : ℕ) := cap x + 1

theorem cap_ok (x : ℕ) : x + (2*48+2)*unit ≤ cap x * unit := by
  unfold cap unit Direct300.unitD Direct300.coordinateBits
  omega

def zetaBox (x : ℕ) : Option Rect :=
  let n := stop x
  (headPart x (n.log2+2) 1 n).bind fun s =>
  (powerTerm x n).bind fun p =>
  (times p (EMTail.projected x unit n 48 W)).bind fun tailBox =>
  plus s tailBox

theorem zetaBox_ok {x : ℕ} {p : Rect} (hx : 0 < x) (ok : zetaBox x = some p) :
    Holds p (zetaApproximant (argZ x) 48 (stop x)) := by
  have hn : 1 < stop x := by unfold stop cap; exact Nat.succ_lt_succ (by positivity)
  have ht : Holds (EMTail.projected x unit (stop x) 48 W)
      (EMTail.analytic (argZ x) (stop x) 48) :=
    EMTail.checked x unit (stop x) 48 W _ _ hx (by decide) (by decide +kernel) rfl
  simp only [zetaBox,Option.bind_eq_some_iff] at ok
  obtain ⟨s,hs,a,ha,t,htt,h⟩ := ok
  rw [BSN.zetaApproximant_eq_folded _ _ _ (by omega)]
  exact plus_ok (headPart_ok (by decide) hn hs)
    (times_ok (powerTerm_ok (by omega) ha) ht htt) h

def project (x : ℕ) (z : Rect) : Option Encl :=
  (theta x unit W tab512.logPi).bind fun ph =>
  (cosSinE tab512 ph).bind fun cs =>
  (cs.1.mulR z.1 grid).bind fun c =>
  (cs.2.mulR z.2 grid).bind fun s =>
  c.subR s grid

theorem project_ok {x : ℕ} {z : Rect} {v : Encl} {y : ℂ} (hz : Holds z y)
    (ok : project x z = some v) :
    let t := sfrac false x unit
    v.Encloses (Real.cos (riemannSiegelThetaApproximant 2 0 t) * y.re -
      Real.sin (riemannSiegelThetaApproximant 2 0 t) * y.im) := by
  simp only [project,Option.bind_eq_some_iff] at ok
  obtain ⟨ph,hp,⟨c,s⟩,hcs,_,hc,_,hs,h⟩ := ok
  obtain ⟨u,w⟩ := cosSinE_encloses good (theta_encloses good.logPi hp) hcs
  exact Encl.subR_encloses (Encl.mulR_encloses u hz.1 hc) (Encl.mulR_encloses w hz.2 hs) h

def em (x : ℕ) : Option Bool :=
  if x = 0 then none else
  (zetaBox x).bind fun z =>
  (project x z).bind fun v =>
  if marginOK x unit 48 (stop x) (cap x) z.1 z.2 v then some v.neg else none

theorem em_sound {x : ℕ} {b : Bool} (ok : em x = some b) : Fine.signed (x,b) := by
  unfold em at ok
  split at ok
  · cases ok
  rename_i h
  have hx := Nat.pos_of_ne_zero h
  simp only [Option.bind_eq_some_iff] at ok
  obtain ⟨z,hz,v,hv,k⟩ := ok
  split at k
  · rename_i hm
    cases k
    have he := zetaBox_ok hx hz
    have hs := sign_of_grid x unit 48 (stop x) (cap x) z.1 z.2 v hx (by decide)
      (Nat.succ_le_succ (Nat.zero_le _)) (cap_ok x) he.1 he.2 (project_ok he hv) hm
    dsimp only at hs
    rw [sfrac_false_div] at hs
    exact hs
  · cases k

end Direct300.Kernel
