module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FiniteRead
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Function
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {f : A →+ B} {g : B →+ C}
variable (hf : Injective f) (hg : Surjective g) (h : Exact f g)
include hf hg h

variable {ι : Type} [Finite ι] {E F : Type}
variable (V : View Plane E) (W : View Plane F)
variable (x : E → B) (y : F → A) (s : ι → Finset Plane)

private lemma pack :
    ∃ u : Shares ι (g ∘ x) → A,
      ∃ zip : Shares ι (fun ab => u ab.1 + y ab.2) → Shares ι (fun ab => x ab.1 + f (y ab.2)),
        ((V.read (g ∘ x) s).prod W).read _ s ≤
          ((V.prod W).read _ s).comap zip := by
  obtain ⟨lift, hlift⟩ := hg.hasRightInverse
  have (z : Shares ι (g ∘ x)) : ∃ a, f a = x z.base - ∑ᶠ i, lift (z.part i) := by
    apply (h _).mp
    rw [map_sub, map_finsum g (Set.toFinite _),
      finsum_congr (fun i => hlift (z.part i)), z.sum_part, comp_apply, sub_self]
  choose u hu using this
  have decode {c d : C} {a b : A} (eq : lift c + f a = lift d + f b) :
      c = d ∧ a = b := by
    have e := congrArg g eq
    simp only [map_add, hlift c, hlift d, h.apply_apply_eq_zero, add_zero] at e
    subst e
    exact ⟨rfl, hf (add_left_cancel eq)⟩
  refine ⟨u, fun z => {
    base := (z.base.1.base, z.base.2)
    part i := lift (z.base.1.part i) + f (z.part i)
    sum_part := by
      rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _),
        ← map_finsum f (Set.toFinite _), z.sum_part, map_add, hu, ← add_assoc, add_sub_cancel]
  }, ?_⟩
  rintro _ z z' ⟨⟨hv, hw⟩, h0, hz⟩
  refine ⟨⟨⟨hv, ?_, ?_⟩, hw⟩, ?_, ?_⟩
  · exact fun e => funext fun i => (decode (congrFun (h0 e) i)).1
  · exact fun i hi => (decode (hz i hi)).1
  · exact fun e => funext fun i => (decode (congrFun (h0 e) i)).2
  · exact fun i hi => (decode (hz i hi)).2

variable [FiniteRead] {K : Type} [Field K] (p : ColdPrice K)
variable [Finite A] [Finite B] [Finite C] [Nonempty ι]

private lemma baseline_add :
    p.baseline B s = p.baseline A s + p.baseline C s := by
  have card : Nat.card B = Nat.card A * Nat.card C := by
    have hA : Nat.card f.range = Nat.card A := Nat.card_range_of_injective hf
    rw [← g.ker.card_mul_index, AddSubgroup.index_ker,
      AddMonoidHom.range_eq_top.mpr hg, AddSubgroup.card_top, h.addMonoidHom_ker_eq, hA]
  rw [p.baseline_eq, p.baseline_eq, p.baseline_eq, card, Nat.cast_mul,
    Real.log_mul (Nat.cast_pos.mpr Nat.card_pos).ne' (Nat.cast_pos.mpr Nat.card_pos).ne', add_mul]

public lemma exists_carry_readCost_le [Finite E] [Nonempty E] [Finite F] [Nonempty F] :
    ∃ u : Shares ι (g ∘ x) → A,
      p.readCost V (g ∘ x) (Profile.mask s) +
          p.readCost ((V.read (g ∘ x) s).prod W) (fun ab => u ab.1 + y ab.2) (Profile.mask s) ≤
        p.readCost (V.prod W) (fun ab => x ab.1 + f (y ab.2)) (Profile.mask s) := by
  obtain ⟨u, zip, hzip⟩ := pack hf hg h V W x y s
  have hcenter := (p.center_mono hzip).trans (p.center_comap_le ..)
  refine ⟨u, ?_⟩
  rw [p.readCost_mask, p.readCost_mask, p.readCost_mask]
  unfold Price.maskCost
  rw [p.center_prod, p.center_prod, baseline_add hf hg h]
  linear_combination hcenter

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
