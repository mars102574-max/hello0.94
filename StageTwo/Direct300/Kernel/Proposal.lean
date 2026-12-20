import Direct300.Kernel.HighSiegel

namespace Direct300.Kernel.High
set_option autoImplicit false

/-- Search hints only. Both endpoints must pass the full quadrature check. -/
structure Proposal where
  anchorX : ℕ
  radius : ℕ
  value : Box
  linear : Box
  quadratic : Box

namespace Proposal

private def sample (x n : ℕ) : Option Box := do
  let a ← Params.make x n
  let f := fun i : ℕ => a.node ((i:ℚ)/64-6)
  let z ← parallel f 4 ((768:ℕ).log2+2) 0 768
  return ((Box.integer 1).add Box.imag).mul (z.divN 64)

def make (p : Moments) (l r : ℕ) : Option Proposal := do
  if p.lengthN < 8192 || r ≤ l+1 || r > 40000000000*unit ||
      Native.cutoff l unit != some p.lengthN || Native.cutoff r unit != some p.lengthN ||
      !p.covers l || !p.covers r then failure
  let d := (r-l)/2
  let a ← sample l p.lengthN
  let b ← sample (l+d) p.lengthN
  let c ← sample (l+2*d) p.lengthN
  return ⟨l+d,d,b,(c.sub a).divN 2,((a.add c).divN 2).sub b⟩

def sign (h : Proposal) (p : Moments) (x : ℕ) : Option Bool := do
  let a ← Params.make x p.lengthN
  let u := Box.rat (((x:ℚ)-h.anchorX)/h.radius)
  let v := h.value.add (u.mul (h.linear.add (u.mul h.quadratic)))
  let z ← plus (p.evaluate x) (negative (a.prefactor.mul v))
  let s ← project x z
  return s.neg

end Proposal
end Direct300.Kernel.High
