import Direct300.Kernel.ComplexBox
import Direct300.Kernel.PhaseSpan
import Direct300.Kernel.Quadrature

namespace Direct300.Kernel.High
open Native Enclosure Complex Zeta.RiemannSiegel Zeta.RiemannSiegel.HighOrder
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def half := (Box.integer 1).divN 2
theorem half_ok : half.Fits (1/2) := by simpa [half] using Box.one_ok.divN 2

def two := Box.integer 2
theorem two_ok : two.Fits 2 := by simpa [two] using Box.integer_ok 2

def unitLine (w : ℚ) := half.add ((Box.rat w).mul ((Box.integer 1).add Box.imag))

theorem line_ok (w : ℚ) : (unitLine w).Fits (line (1/2) w) := by
  have h := half_ok.add ((Box.rat_ok w).mul (Box.one_ok.add Box.imag_ok))
  rw [show line (1/2) (w:ℝ) = 1/2+((w:ℝ):ℂ)*(1+I) by unfold line;push_cast;ring]
  exact h

structure Params where
  piI : Box
  scaled : Box
  frac : Box
  invS : Box
  prefactor : Box

namespace Params
def make (x ν : ℕ) : Option Params := do
  let p ← quadrant
  let piF := Fx.smul 2 p
  let te ← tDivTwoPi x unit grid
  let T ← Fx.ofEncl grid te
  let S ← Fx.sqrt grid T
  let invS ← Fx.inv grid S
  let q ← Fx.sqrt grid S
  let qinv ← Fx.inv grid q
  let lp ← log te W
  let L ← Fx.ofEncl grid lp
  let arg := Fx.mulExact grid (Fx.mulExact grid piF T) (L.sub (Fx.ofInt grid 1))
  let cs ← Fx.cosSin grid p arg
  let amp := Fx.smul ((-1:ℤ)^ν) qinv
  let ip := (Box.real piF).mul Box.imag
  return ⟨ip, (two.mul ip).mul (Box.real T),
    Box.real (S.sub (Fx.ofInt grid ν)),Box.real invS,(Box.real amp).mul ⟨cs.1,cs.2.neg⟩⟩

structure Correct (a : Params) (t : ℝ) (ν : ℕ) : Prop where
  piI : a.piI.Fits (π * I)
  scaled : a.scaled.Fits (2 * π * I * ((t/(2*π):ℝ):ℂ))
  frac : a.frac.Fits ((Real.sqrt (t/(2*π))-ν:ℝ):ℂ)
  invS : a.invS.Fits ((Real.sqrt (t/(2*π)):ℂ)⁻¹)
  prefactor : a.prefactor.Fits (saddleFactor t ν)

theorem make_ok {x ν : ℕ} {a : Params} (hx : 0 < x) (h : make x ν = some a) :
    a.Correct (height x) ν := by
  simp only [make,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨p,hp,te,he,T,hT,S,hS,invS,hi,q,hq,qinv,hqinv,lp,hlp,L,hL,cs,hcs,rfl⟩ := h
  have hp' := quadrant_ok hp
  have hpi : (Fx.smul 2 p).Encloses grid π := by
    convert Fx.smul_encloses 2 hp' using 1
    push_cast
    ring
  have ht : te.Encloses (height x / (2*π)) := tDivTwoPi_encloses he
  have t₁ := Fx.ofEncl_encloses grid_pos ht hT
  have s₁ := Fx.sqrt_encloses t₁ hS
  have i₁ := Fx.inv_encloses s₁ hi
  have q₁ := Fx.inv_encloses (Fx.sqrt_encloses s₁ hq) hqinv
  have l₁ := Fx.ofEncl_encloses grid_pos (log_encloses ht hlp) hL
  have harg := Fx.mulExact_encloses grid_pos (Fx.mulExact_encloses grid_pos hpi t₁)
    (Fx.sub_encloses l₁ (Fx.ofInt_encloses grid_pos 1))
  rw [Int.cast_one,← leadingTheta_add_pi_div_eight] at harg
  obtain ⟨hc,hs⟩ := Fx.cosSin_encloses grid_pos hp' harg hcs
  have hrot : (Box.mk cs.1 cs.2.neg).Fits (exp (-(I*((leadingTheta (height x):ℂ)+π/8)))) := by
    rw [show -(I*((leadingTheta (height x):ℂ)+π/8)) =
      ((-(leadingTheta (height x)+π/8):ℝ):ℂ)*I by push_cast;ring]
    constructor
    · rwa [Complex.exp_ofReal_mul_I_re,Real.cos_neg]
    · rw [Complex.exp_ofReal_mul_I_im,Real.sin_neg]
      exact Fx.neg_encloses hs
  have hT₀ : 0 ≤ height x/(2*π) := by rw [height,sfrac_false_div];positivity
  have hq' := Box.real_ok (Fx.smul_encloses ((-1:ℤ)^ν) q₁)
  rw [← BSN.rpow_neg_quarter_mk _ hT₀] at hq'
  push_cast at hq'
  have h₁ := (Box.real_ok hpi).mul Box.imag_ok
  refine ⟨h₁,?_,?_,?_,hq'.mul hrot⟩
  · rw [mul_assoc (2:ℂ) (π:ℂ) I]
    exact (two_ok.mul h₁).mul (Box.real_ok t₁)
  · simpa only [Int.cast_natCast] using Box.real_ok
      (Fx.sub_encloses s₁ (Fx.ofInt_encloses grid_pos (ν:ℤ)))
  · rw [← Complex.ofReal_inv]
    exact Box.real_ok i₁

def node (a : Params) (w : ℚ) : Option Box := do
  let z := unitLine w
  let y := z.sub a.frac
  let u := y.mul a.invS
  let L := u.logSum 20
  let d := (half.neg.mul L).sub (a.scaled.mul (L.sub (u.logSum 3)))
  let numer ← ((two.mul a.piI).mul (y.mul y)).exponential
  let phase := a.piI.mul z
  let pos ← phase.exponential
  let neg ← phase.neg.exponential
  let rev ← (pos.sub neg).inv
  return (numer.mul rev).mul (d.expSum 40)

theorem node_ok {a : Params} {t : ℝ} {ν : ℕ} (ha : a.Correct t ν)
    {w : ℚ} {v : Box} (h : a.node w = some v) : v.Fits (approx t ν w) := by
  simp only [node,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨num,hn,pos,hp,neg,hm,rev,hr,rfl⟩ := h
  have z := line_ok w
  have y := z.sub ha.frac
  have u := y.mul ha.invS
  have e : (line (1/2) (w:ℝ) - ((Real.sqrt (t/(2*π))-ν:ℝ):ℂ)) *
      (Real.sqrt (t/(2*π)):ℂ)⁻¹ = displacement t ν w := by
    unfold displacement line
    push_cast
    rw [div_eq_mul_inv]
    ring
  rw [e] at u
  have d := (half_ok.neg.mul (u.logSum 20)).sub
    (ha.scaled.mul ((u.logSum 20).sub (u.logSum 3)))
  have f := ha.piI.mul z
  have recp := ((f.exponential hp).sub (f.neg.exponential hm)).inv hr
  have val := (((two_ok.mul ha.piI).mul (y.mul y)).exponential hn).mul recp
  rw [← mul_assoc (2:ℂ) (π:ℂ) I,← sq,← div_eq_mul_inv] at val
  exact val.mul (d.expSum 40)

end Params
end Direct300.Kernel.High
