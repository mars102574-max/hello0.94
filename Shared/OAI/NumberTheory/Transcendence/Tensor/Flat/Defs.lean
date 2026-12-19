module

public import OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatSpec
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical

def FTP {X : Type} (L : Layout Plane X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ v : SensorTwo.FlatTest, v.ρ L T ≤ (2 : ℝ) ^ p

def width (S : Finset Plane) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian Plane)
  else 0

structure Label where
  S : Finset Plane
  nonempty : S.Nonempty
  size : ℕ
  two : 2 ≤ size

namespace Label

variable (l : Label)

instance : NeZero l.size := ⟨(lt_of_lt_of_le (by decide) l.two).ne'⟩

abbrev Index := ↥l.S → Fin l.size

def layout : Layout Plane l.Index :=
  Layout.shared Subtype.val _

def tensor : l.Index → ℤ :=
  shared _ _ _

def cost : ℝ :=
  width l.S * Real.logb 2 l.size

end Label

structure Target where
  n : ℕ
  label : Fin n → Label

namespace Target

variable (t : Target)

abbrev Index := ∀ i, (t.label i).Index

def layout : Layout Plane t.Index :=
  Layout.pi fun i => (t.label i).layout

def Y : t.Index → ℤ :=
  tpi fun i => (t.label i).tensor

def cost : ℝ := ∑ i, (t.label i).cost

def support : Finset Plane :=
  Finset.univ.biUnion (fun i => (t.label i).S)

end Target

lemma Target.Y_entry (t : Target) (x : t.Index) : t.Y x = 0 ∨ t.Y x = 1 := by
  unfold Target.Y tpi
  by_cases h : ∃ i, (t.label i).tensor (x i) = 0
  · obtain ⟨i, hi⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  refine Or.inr (Finset.prod_eq_one fun i _ => ?_)
  have hi : (t.label i).tensor (x i) ≠ 0 := fun he => h ⟨i, he⟩
  unfold Label.tensor shared at *
  dsimp only
  split at hi
  · exact ite_eq_left ‹_›
  · exact (hi rfl).elim

lemma FTP.mono {X : Type} {L : Layout Plane X} {T : X → ℂ} {p q : ℝ}
    (h : FTP L T p) (hp : p ≤ q) : FTP L T q :=
  fun v => (h v).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)

end OAI.NumberTheory.Transcendence.Tensor.Flat
