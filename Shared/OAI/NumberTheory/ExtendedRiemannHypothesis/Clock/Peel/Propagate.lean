module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Peel.Geometry
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Integer.Run
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.API
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Certificates

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace PeelGeom

variable {p : Params} {C : Type} {u : Plane → ℝ} {inside : C → Set Plane}
  {time : C → ℝ} {ends : Finset C} {h : Plane → ℝ}
  (geo : PeelGeom p u inside time ends h)
  {w : C → Plane → ℝ}
  (wbig : ∀ i P, P ∉ inside i → p.Z * ‖P‖ ≤ w i P)

variable {E : Type} {V : View Plane E} {n : ℕ}

include geo wbig

variable (disj : ∀ i j P, P ∈ inside i → P ∈ inside j → i = j)

include disj in
private theorem component [Fintype C] {y : E → ZMod (p.q ^ n)} {ys : C → E → ZMod (p.q ^ n)}
    (hs : IsSplit (fun i x => V.Knows p.q x (w i)) y ys) (i : C) {f : Plane → ℝ}
    (hy : V.Knows p.q y f) (hf : ∀ P ∈ inside i, h P ≤ f P) :
    V.Knows p.q (ys i) h := by
  rw [← hs.sum_eq] at hy
  apply hy.recover hs.held
  intro P
  by_cases hP : P ∈ inside i
  · exact Or.inr ⟨hf P hP, fun j hj => (geo.wall P).trans
      (wbig j P fun hP' => hj (disj j i P hP' hP))⟩
  · exact Or.inl ((geo.wall P).trans (wbig i P hP))

variable [NeZero p.q]

variable (wpos : ∀ i P, 0 ≤ w i P)
include wpos

private theorem mul_pad {src dst : C} (fast : p.a ≤ time dst - time src)
    {x a : E → ZMod (p.q ^ n)} (hx : V.Knows p.q x (w src)) (ha : V.Knows p.q a u)
    (hrevealed : V.Knows p.q a (fun Q => p.V * Q 0)) :
    V.Knows p.q (a * x) ((inside dst).indicator h) := by
  rw [mul_comm]
  refine hx.mul (ha.sup hrevealed) ?_
  intro P Q
  have haQ : h Q ≤ max (u Q) (p.V * Q 0) := (geo.letter Q).trans (le_max_left _ _)
  by_cases hout : P + Q ∈ inside dst
  · rw [Set.indicator_of_mem hout]
    by_cases hin : P ∈ inside src
    · exact (geo.slow src dst fast P Q hin hout).trans (le_add_of_nonneg_left (wpos src P))
    · exact (geo.add P Q).trans (add_le_add ((geo.wall P).trans (wbig src P hin)) haQ)
  · rw [Set.indicator_of_notMem hout]
    exact add_nonneg (wpos src P) ((geo.nonneg Q).trans haQ)

variable [Fintype C] [DecidableEq C]
    {operand : Letter p.B → E → ZMod (p.q ^ n)}
    (hu : ∀ l, V.Knows p.q (operand l) u)
    (hr : ∀ j, V.Knows p.q (operand (.pad j)) (fun Q => p.V * Q 0))

include disj hu hr

private theorem run_free {x y : C → E → ZMod (p.q ^ n)} {e : Expr C (Letter p.B)}
    (run : Run (fun i x => V.Knows p.q x (w i)) operand e x y)
    (walls : ∀ i, V.Knows p.q (x i) (w i))
    (start : (∀ i, V.Knows p.q (x i) h) ∨
      e.Forces (fun dst src l => l.isPad ∧ p.a ≤ time dst - time src)) :
    ∀ i, V.Knows p.q (y i) h := by
  induction run with
  | diag z keep x =>
    intro i
    rcases start with all | force
    · exact (all i).zsmul _
    · simp only [show z = 0 from force, ite_self, zero_smul]
      exact .zero
  | @block dst src l x ys hs =>
    intro i
    rw [Pi.single_apply]
    split
    · rcases start with all | force
      · have hm : V.Knows p.q (operand l * x src) h :=
          ((hu l).weaken geo.letter).mul (all src) geo.add
        exact component geo wbig disj hs dst hm (fun _ _ => le_rfl)
      · obtain ⟨⟨j, rfl⟩, fast⟩ := force
        exact component geo wbig disj hs dst
          (mul_pad geo wbig wpos fast (walls src) (hu _) (hr j))
          (fun _ hP => by rw [Set.indicator_of_mem hP])
    · exact .zero
  | add _ _ ihf ig =>
    intro i
    exact (ihf walls (start.imp_right And.left) i).add
      (ig walls (start.imp_right And.right) i)
  | mul _ hg ihf ig =>
    apply ihf (hg.held walls (fun _ => .zero)
      (fun _ _ _ => View.Knows.add) (fun _ z _ hx => hx.zsmul z))
    rcases start with all | force
    · exact .inl (ig walls (.inl all))
    · rcases force with hf | hg
      · exact .inr hf
      · exact .inl (ig walls (.inr hg))

theorem peel_trace (horiz : ∀ P : Plane, P 0 ≤ p.Z * ‖P‖)
    {e : Expr C (Letter p.B)} {anchor r : E → ZMod (p.q ^ n)}
    (force : e.Forces (fun dst src l => l.isPad ∧ p.a ≤ time dst - time src))
    (trace : Trace (fun i x => V.Knows p.q x (w i)) operand anchor e ends r) :
    V.Knows p.q r (fun P => max (P 0) 0) := by
  obtain ⟨x, y, init, run, rfl⟩ := trace
  refine .sum fun i hi => ?_
  have confined := run.held init.held (fun _ => .zero)
    (fun _ _ _ => View.Knows.add) (fun _ z _ hx => hx.zsmul z)
  have free := run_free geo wbig disj wpos hu hr run init.held (.inr force) i
  apply (free.sup (confined i)).weaken_pos
  intro P
  refine max_le_max ?_ le_rfl
  by_cases hP : P ∈ inside i
  · exact (geo.read i hi P hP).trans (le_max_left _ _)
  · exact (horiz P).trans ((wbig i P hP).trans (le_max_right _ _))

end PeelGeom

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
