module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K : Type}

def split {X I Y J : Type} : Deg (X ⊕ Y) (I ⊕ J) ≃+ Deg X I × Deg Y J :=
  (AddEquiv.prodCongr Finsupp.sumFinsuppAddEquivProdFinsupp
    Finsupp.sumFinsuppAddEquivProdFinsupp).trans (.prodProdProdComm ..)

def prod {L X I L' Y J : Type} [Mul K] (a : Graded K L X I) (b : Graded K L' Y J) :
    Graded K (L × L') (X ⊕ Y) (I ⊕ J) where
  label := a.label.prod b.label
  row := Sum.elim a.row b.row
  tap := Sum.elim a.tap b.tap
  score := (a.score.coprod b.score).comp split.toAddMonoidHom
  coeff l d := a.coeff l.1 (split d).1 * b.coeff l.2 (split d).2

variable [Field K] {v : AbsoluteValue K ℝ}

structure Laws (p : PlanePrice v) : Prop where
  prod {L X I L' Y J} [Finite L] [Finite X] [Finite I] [Finite L'] [Finite Y] [Finite J]
    (a : Graded K L X I) (b : Graded K L' Y J) :
    (a.prod b).pressure p = a.pressure p + b.pressure p

  finite {L X I} [Finite L] [Finite X] [Finite I] [Subsingleton (Deg X I)]
      (a : Graded K L X I) (h : a.coeff ≠ 0) :
    a.pressure p = ((p.cost a.label.center (fun l => a.coeff l 0)).unbotD 0 : ℝ)

  reindex {L X I L' Y J} [Finite L] [Finite X] [Finite I] [Finite L'] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L' Y J)
      (f : L ≃ L') (g : Deg X I ≃+ Deg Y J)
      (hl : a.label.center = b.label.center.comap f)
      (hg : a.degreeView = b.degreeView.comap g)
      (hcoeff : ∀ l d, a.coeff l d = b.coeff (f l) (g d))
      (hscore : ∀ d, a.score d = b.score (g d)) :
    a.pressure p = b.pressure p

  label {L X I} [Finite L] [Finite X] [Finite I]
      (a : Graded K L X I) (B : View Plane L) (h : B.center ≤ a.label.center) :
    ({ a with label := B }).pressure p ≤ a.pressure p

  face {L X I} [Finite L] [Finite X] [Finite I]
      (a : Graded K L X I)
      (w : Deg X I →+ ℝ) (hw : ∀ l d, a.coeff l d ≠ 0 → 0 ≤ w d) :
    ({ a with coeff := fun l d => if w d = 0 then a.coeff l d else 0 }).pressure p
      ≤ a.pressure p

  diagonal {L X I Y J} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L Y J)
      (r : Deg Y J ≃+ Deg X I)
      (u : Deg X I → K)
      (hu : a.degreeView.Pure u)
      (hr : b.degreeView = a.degreeView.comap r)
      (hl : b.label.center ≤ a.label.center)
      (hcoeff : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
      {η : ℝ}
      (hscore : ∀ e, u (r e) ≠ 0 →
        b.score e + Real.log (v (u (r e))) ≤ a.score (r e) + η) :
    b.pressure p ≤ a.pressure p + η

  kernel {L X I Y J} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L Y J)
      {R : Type} [CommSemiring R] (φ : R →+* K) (hv : ∀ x, v (φ x) ≤ 1)
      (U : L → Deg X I → Deg Y J → R)
      (hl : b.label.center ≤ a.label.center)
      (hp : (a.label.center.prod (a.degreeView.prod b.degreeView)).Pure
        (fun z => U z.1 z.2.1 z.2.2))
      (hfin : ∀ l e, (Function.support (fun d => a.coeff l d * φ (U l d e))).Finite)
      (hcoeff : ∀ l e, b.coeff l e = ∑ᶠ d, a.coeff l d * φ (U l d e))
      {η : ℝ}
      (hscore : ∀ l d e, a.coeff l d * φ (U l d e) ≠ 0 → b.score e ≤ a.score d + η) :
    b.pressure p ≤ a.pressure p + η

  kernel_copy {L X I L' Y J} [Finite L] [Finite X] [Finite I] [Finite L'] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L' Y J)
      {R : Type} [CommSemiring R] (φ : R →+* K) (hv : ∀ x, v (φ x) ≤ 1)
      (f : L → L') (B : View Plane L')
      (hf : B.comap f ≤ a.label.center)
      {Q : Type} (s : Plane) (g : L' → Q)
      (hl : b.label.center ≤ B ⊔ View.copy s g)
      (U : L → Deg X I → Deg Y J → Q → R)
      (hp : (a.label.center.prod (a.degreeView.prod (b.degreeView.prod (View.atom s Q)))).Pure
        (fun z => U z.1 z.2.1 z.2.2.1 z.2.2.2))
      (hfin : ∀ l e j, (Function.support (fun d => a.coeff l d * φ (U l d e j))).Finite)
      (hcoeff : ∀ l' e j, (if g l' = j then b.coeff l' e else 0) =
        ∑ᶠ l : {l // f l = l'}, ∑ᶠ d, a.coeff l d * φ (U l d e j))
      {η : ℝ}
      (hscore : ∀ l d e j, a.coeff l d * φ (U l d e j) ≠ 0 → b.score e ≤ a.score d + η) :
    b.pressure p ≤ a.pressure p + η

  convex {L X I} [Finite L] [Finite X] [Finite I]
      (a b c : Graded K L X I)
      (hc₁ : c.coeff = a.coeff)
      (hc₂ : c.coeff = b.coeff)
      (hl₁ : c.label = a.label)
      (hl₂ : c.label = b.label)
      {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
      (hr : ∀ x, c.row x = s • a.row x + t • b.row x)
      (ha : ∀ i, c.tap i = s • a.tap i + t • b.tap i)
      (hscore : ∀ d, c.score d ≤ s * a.score d + t * b.score d) :
    c.pressure p ≤ s * a.pressure p + t * b.pressure p

  translate {L X I} [Finite L] [Finite X] [Finite I] [Subsingleton L]
      (a : Graded K L X I) (c : Plane) :
    ({ a with row := fun x => a.row x + c, tap := fun i => a.tap i + c }).pressure p =
      a.pressure p

  wire {L X I} [Finite L] [Finite X] [Finite I] [Subsingleton L] [Nonempty L]
      [Subsingleton X] [Subsingleton I]
      (a : Graded K L X I) (x : X) (i : I)
      (hcoeff : ∀ l d, a.coeff l d = if d.1 x = d.2 i then 1 else 0)
      {b : ℝ} (hb : b < 0)
      (hscore : ∀ d : Deg X I, d.1 x = d.2 i → a.score d = b * d.1 x) :
    a.pressure p =
      (‖a.tap i - a.row x‖ * Real.log (1 / (1 - Real.exp (b / ‖a.tap i - a.row x‖))) : ℝ)

class Law : Prop where
  press {K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v) : Laws p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
