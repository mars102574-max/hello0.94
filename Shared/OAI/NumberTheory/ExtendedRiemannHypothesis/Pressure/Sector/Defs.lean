module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Cost
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Word

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor Graded

@[ext]
structure Graded (K L X I : Type) where
  label : View Plane L
  row : X → Plane
  tap : I → Plane
  score : Deg X I →+ ℝ
  coeff : L → Deg X I → K

namespace Graded

variable {K L X I : Type} (a : Graded K L X I)

def sector [CommMonoid K] (n : ℕ) (d : Deg X I)
    (x : (Fin n → L) × Word n d) : K :=
  ∏ i, a.coeff (x.1 i) (x.2 i)

variable [Finite X] [Finite I]

def degreeView : View Plane (Deg X I) :=
  let place (J : Type) [Finite J] (loc : J → Plane) : View Plane (J →₀ ℕ) :=
    (View.pi (fun j => View.atom (loc j) ℕ)).comap (fun f => f)
  (place X a.row).prod (place I a.tap)

@[simp] theorem degreeView_rel (s : Plane) (d e : Deg X I) :
    a.degreeView.rel s d e ↔
      (∀ x, s = a.row x → d.1 x = e.1 x) ∧
      (∀ i, s = a.tap i → d.2 i = e.2 i) := Iff.rfl

def sectorView (n : ℕ) (d : Deg X I) : View Plane ((Fin n → L) × Word n d) :=
  (a.label.center.pow n).prod ((a.degreeView.pow n).comap Word.val)

variable [Finite L] [Field K] {v : AbsoluteValue K ℝ}

def cost (p : PlanePrice v) (n : ℕ) (d : Deg X I) : WithBot ℝ :=
  p.cost (a.sectorView n d) (a.sector n d)

def rate (p : PlanePrice v) (n : ℕ) (d : Deg X I) : ℝ :=
  ((a.cost p n d).unbotD 0 + a.score d) / n

def pressure (p : PlanePrice v) : EReal :=
  ⨆ (n : ℕ) (_ : 0 < n) (d : Deg X I) (_ : a.sector n d ≠ 0), (a.rate p n d : EReal)

end Graded

end OAI.NumberTheory.ExtendedRiemannHypothesis
