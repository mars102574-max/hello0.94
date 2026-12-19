module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Foundation
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.CircuitMap
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Construct.Spec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Saturation
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Spec
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Ops
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Mirror
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Width

@[expose] public section
noncomputable section

open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Primes Birth Filter

variable {K : Type} [Field K]

section

variable [NumberField K] (Q : DigitPrime K)

structure Realization (p : Params Q.q) (n : ℕ) where
  T : State
  f : Hom (Initial.start p n) T
  born : Born f (n / p.B ^ 120)
  setup : Setup p T.view n (𝓞 K × 𝓞 K)
  ctrl : setup.ctrl = Initial.ctrl ∘ f
  input : setup.Y = fun l ↦ Initial.input Q l ∘ f
  fork : Fork p n T.E (𝓞 K × 𝓞 K)
  final : fork.Final setup
  narrow : Narrow (fork.raw setup.ctrl p.k) (p.k * Real.log p.B ^ 4)
  narrow_fst : BranchNarrow fork.fst (p.k * Real.log p.B ^ 4)
  narrow_snd : BranchNarrow fork.snd (p.k * Real.log p.B ^ 4)

namespace Realization

variable {Q} {n : ℕ} {p : Params Q.q} (r : Realization Q p n)

def out : Sig n r.T.E (𝓞 K × 𝓞 K) :=
  r.fork.raw r.setup.ctrl p.k

lemma pulse : Pulse r.setup r.out :=
  ⟨_, r.final, rfl⟩

def o : Sig n r.T.E (𝓞 K) :=
  lead r.out

def star (D : Finset Plane) : View Plane r.T.E :=
  r.T.view ⊔ (Initial.extra D).comap r.f

lemma star_empty : r.star ∅ = r.T.view := by
  rw [star, Initial.extra_empty]
  change r.T.view ⊔ ⊥ = _
  rw [sup_bot_eq]

variable (D : Finset Plane)

lemma le_star : r.T.center ≤ (r.star D).center :=
  sup_le_sup le_sup_left le_rfl

def reduced : Setup p (r.star D) n (ZMod Q.q) :=
  r.setup.map (Q.res.comp (RingHom.fst _ _)) (r.le_star D)

lemma reduced_pulse : Pulse (r.reduced D) (sigMap Q.res r.o) := by
  have hp := Pulse.map (V' := r.star D)
    (Q.res.comp (RingHom.fst (𝓞 K) (𝓞 K))) (r.le_star D) r.pulse
  exact hp

lemma copy_b :
    View.copy !₂[-1, 1] (Function.swap (r.reduced D).b) = Initial.reveal.comap r.f := by
  have hb : Function.swap (r.reduced D).b =
      (Reflection.Mirror.permuted ∘ Prod.fst) ∘ r.f := by
    funext e l
    change Q.res (r.setup.Y ((r.setup.ctrl e).symm l) e).1 = _
    rw [r.ctrl, r.input]
    exact Initial.res_fst _ _ _
  rw [hb]
  rfl

variable {sa : ScaleParams} {s : Scale Q.q sa}

structure Priced (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (d : Digit s) : Prop where
  birth (D : Finset Plane) :
    H.center r.T.view + n * Initial.toll p D ≤
      J.center (r.star D) + n * (exponent / d.R)
  saturation (D : Finset Plane) {F : Profile} :
    ApertureProfile F → Saturation Q J exponent d F (r.star D) r.o

end Realization

theorem realize (hc : Construction) (hq : 10 ^ 6 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ d : Digit s,
      ∃ p : Params Q.q, Tuned Q p d ∧ ∀ n, Nonempty (Realization Q p n) := by
  obtain ⟨b, hb⟩ := hc K
  filter_upwards [exists_tuned Q sa hq b] with s hs d
  obtain ⟨p, hp, hpb⟩ := hs d
  refine ⟨p, hp, fun n ↦ ?_⟩
  have hn : Narrow (Initial.input (n := n) Q) (Real.log p.B) :=
    fun l e ↦ ⟨(Initial.width_fst Q l e).mono hp.input, (Initial.width_snd Q l e).mono hp.input⟩
  obtain ⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩ :=
    hb p hpb (Initial.start p n) Initial.ctrl (Initial.input Q)
      (Initial.holds_ctrl p n) (Initial.held_input n Q p) hn
  exact ⟨⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩⟩

end

open Reflection.Mirror

namespace Initial

variable {q : ℕ} [Fact q.Prime] (p : Params q) (n : ℕ)
variable (J : ColdPrice (ZMod q))

open scoped Classical

private lemma copies {F : Type} [Field F] (P : ColdPrice F)
    {X : Type} [Finite X] (s : Finset Plane) :
    P.center (View.copies s (id : X → X)) = (Cell.hull s).width * Real.log (Nat.card X) := by
  rw [Price.center_copies, Cell.width_hull]

private lemma base_eq (H : ColdPrice K) :
    H.center (baseView q n p.Ssites p.Kinsites) = J.center (baseView q n p.Ssites p.Kinsites) := by
  change H.center ((View.copies _ id).prod (View.copies _ id)) =
    J.center ((View.copies _ id).prod (View.copies _ id))
  rw [Price.center_prod, Price.center_prod, copies, copies, copies, copies]

private lemma cost_extra (H : ColdPrice K) (D : Finset Plane) :
    J.center ((start p n).view ⊔ extra D) = H.center (start p n).view + n * toll p D := by
  have hx : Cell.hull (p.Kinsites ∪ D) = p.Kin ⊔ Cell.hull D := by
    simp [Params.Kin, Cell.hull_eq_sup, Finset.sup_union]
  have hn : Real.log (Nat.card (Fin n → ZMod q)) = n * Real.log q := by
    simp [Nat.card_eq_fintype_card, ZMod.card, Real.log_pow]
  rw [start_extra]
  unfold start
  rw [Price.center_prod, Price.center_prod, copies, copies, hn, hx, base_eq p n J H]
  unfold toll Params.Kin
  ring

private lemma cost_reveal (D : Finset Plane) :
    J.center ((start p n).view ⊔ extra D ⊔ reveal) - J.center ((start p n).view ⊔ extra D) =
    J.center (baseView q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted) -
      J.center (baseView q n p.Ssites p.Kinsites) := by
  rw [start_extra_reveal, start_extra, Price.center_prod, Price.center_prod,
    add_sub_add_right_eq_sub]

end Initial

namespace Realization

open Initial

variable [NumberField K] {Q : DigitPrime K} {n : ℕ} {p : Params Q.q}
variable (r : Realization Q p n)
variable (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
variable (D : Finset Plane)

private lemma birth :
    H.center r.T.view + n * Initial.toll p D ≤ J.center (r.star D) + n / p.B ^ 120 := by
  obtain ⟨_, hb⟩ := r.born.nominal
  have h := (hb.interval_more (extra D) J).1
  rw [cost_extra p n J H] at h
  unfold star
  linarith only [h, (hb.interval H).2]

private lemma reveal_lb :
    J.center (baseView Q.q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted) -
      J.center (baseView Q.q n p.Ssites p.Kinsites) - n / p.B ^ 120 ≤
    J.center (r.star D ⊔ View.copy !₂[-1, 1] (Function.swap (r.reduced D).b)) -
      J.center (r.star D) := by
  rw [← cost_reveal p n J D, r.copy_b]
  obtain ⟨b, hb⟩ := r.born.nominal
  have h₁ : b ≤ J.center (r.star D ⊔ reveal.comap r.f) -
      J.center ((start p n).view ⊔ extra D ⊔ reveal) := by
    rw [star, sup_assoc, sup_assoc]
    exact (hb.interval_more (extra D ⊔ reveal) J).1
  have h₂ : J.center (r.star D) - J.center ((start p n).view ⊔ extra D) ≤ b + n / p.B ^ 120 :=
    (hb.interval_more (extra D) J).2
  linarith only [h₁, h₂]

private lemma mirror_error (p : Params Q.q) (n : ℕ) (I : ℝ) :
    n * (Real.log Q.q * I - (p.B ^ 110)⁻¹) ≤
      n * (Real.log Q.q * (I - 5 / p.T)) - n / p.B ^ 120 := by
  have hb : 1 ≤ p.B := by linarith [p.B_ge]
  have hq := Real.log_le_sub_one_of_pos (by exact_mod_cast Q.q_pos : (0 : ℝ) < Q.q)
  have h : (Real.log Q.q * 5 + 1) / p.T ≤ (p.B ^ 110)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ p.T_pos (pow_pos p.B_pos _), one_mul,
      Params.T, show 120 = 10 + 110 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right
      (le_trans (by linarith [p.q_bound]) (le_self_pow₀ hb (by decide)))
      (pow_nonneg p.B_pos.le _)
  calc
    _ ≤ n * (Real.log Q.q * I - (Real.log Q.q * 5 + 1) / p.T) := by gcongr
    _ = _ := by unfold Params.T; ring

variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s}

theorem priced (hm : MirrorBound) (hs : PulseSaturation)
    (h : Tuned Q p d) :
    ∀ᶠ n in atTop, ∀ r : Realization Q p n, r.Priced H J d := by
  filter_upwards [hm J.toPrice p.mirrorData] with n hn r
  constructor
  · intro D
    apply (r.birth H J D).trans
    rw [div_eq_mul_inv]
    have h₁ : 1 ≤ p.B := by linarith [p.B_ge]
    have h₂ : (p.B ^ 120)⁻¹ ≤ p.B⁻¹ :=
      inv_anti₀ p.B_pos (le_self_pow₀ h₁ (by decide))
    gcongr
    exact h₂.trans h.accuracy
  · intro D F hf
    have hb : (r.reduced D).MirrorBudget J :=
      (mirror_error p n _).trans ((sub_le_sub hn le_rfl).trans (r.reveal_lb J D))
    have hsat := hs h.secant h.τ d.τ_le_one (r.reduced_pulse D) hb hf
    unfold Saturation
    exact le_trans (by gcongr; exact h.accuracy) hsat

end Realization
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
