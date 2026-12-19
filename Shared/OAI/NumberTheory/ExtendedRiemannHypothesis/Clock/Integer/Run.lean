module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Expr

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

variable {C L : Type} [Fintype C] {R R' : Type} [CommRing R] [CommRing R']

structure IsSplit (hold : C → R → Prop) (x : R) (xs : C → R) : Prop where
  sum_eq : (∑ c, xs c) = x
  held : ∀ c, hold c (xs c)

theorem IsSplit.map {hold : C → R → Prop} {x : R} {xs : C → R}
    (hs : IsSplit hold x xs) (f : R →+* R')
    {hold' : C → R' → Prop} (hf : ∀ c x, hold c x → hold' c (f x)) :
    IsSplit hold' (f x) (fun c => f (xs c)) :=
  ⟨by rw [← map_sum, hs.sum_eq], fun c => hf c _ (hs.held c)⟩

variable [DecidableEq C]

inductive Run (hold : C → R → Prop) (letters : L → R) :
    Expr C L → (C → R) → (C → R) → Prop
  | diag (z : ℤ) (keep : C → Bool) (x : C → R) :
      Run hold letters (.diag z keep) x (fun c => (if keep c then z else 0) • x c)
  | block {dst src : C} {l : L} {x ys : C → R}
      (hs : IsSplit hold (letters l * x src) ys) :
      Run hold letters (.block dst src l) x (Pi.single dst (ys dst))
  | add {F G : Expr C L} {x y z : C → R}
      (hF : Run hold letters F x y) (hG : Run hold letters G x z) :
      Run hold letters (.add F G) x (y + z)
  | mul {F G : Expr C L} {x y z : C → R}
      (hF : Run hold letters F y z) (hG : Run hold letters G x y) :
      Run hold letters (.mul F G) x z

variable {hold : C → R → Prop} {letters : L → R} {e : Expr C L} {x y : C → R}

theorem Run.map (h : Run hold letters e x y) (f : R →+* R')
    {hold' : C → R' → Prop} (hf : ∀ c z, hold c z → hold' c (f z)) :
    Run hold' (fun l => f (letters l)) e (fun c => f (x c)) (fun c => f (y c)) := by
  induction h with
  | diag z keep x =>
    simp only [map_zsmul]
    exact .diag ..
  | @block dst src l x ys hs =>
    have hmap := hs.map f hf
    rw [map_mul] at hmap
    have heq : (fun c => f ((Pi.single dst (ys dst) : C → R) c)) =
        Pi.single dst (f (ys dst)) := by
      ext c
      simp only [Pi.single_apply, apply_ite f, map_zero]
    rw [heq]
    exact .block (ys := fun c => f (ys c)) hmap
  | add _ _ ih jh =>
    simp only [Pi.add_apply, map_add]
    exact Run.add ih jh
  | mul _ _ ih jh =>
    exact .mul ih jh

theorem Run.held (h : Run hold letters e x y) (hx : ∀ c, hold c (x c))
    (hz : ∀ c, hold c 0)
    (ha : ∀ c u v, hold c u → hold c v → hold c (u + v))
    (hm : ∀ c (n : ℤ) u, hold c u → hold c (n • u)) :
    ∀ c, hold c (y c) := by
  induction h with
  | diag => exact fun c => hm _ _ _ (hx c)
  | block hs =>
    intro c
    rw [Pi.single_apply]
    split
    · subst c
      exact hs.held _
    · exact hz _
  | add _ _ ih jh => exact fun c => ha _ _ _ (ih hx c) (jh hx c)
  | mul _ _ ih jh => exact ih (jh hx)

def Trace (hold : C → R → Prop) (letters : L → R) (anchor : R)
    (e : Expr C L) (ends : Finset C) (r : R) : Prop :=
  ∃ x z, IsSplit hold anchor x ∧ Run hold letters e x z ∧ r = ∑ c ∈ ends, z c

theorem Trace.map {anchor : R} {ends : Finset C} {r : R}
    (h : Trace hold letters anchor e ends r) (f : R →+* R')
    {hold' : C → R' → Prop} (hf : ∀ c z, hold c z → hold' c (f z)) :
    Trace hold' (fun l => f (letters l)) (f anchor) e ends (f r) := by
  obtain ⟨_, _, hs, hr, rfl⟩ := h
  exact ⟨_, _, hs.map f hf, hr.map f hf, map_sum f _ _⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
