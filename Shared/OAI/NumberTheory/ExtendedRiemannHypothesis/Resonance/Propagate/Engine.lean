module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Band
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Circuit
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Derived
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Support
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Wall

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ}

def thin (p : Params q) (K : Cell) : Set Plane :=
  {P | K.support P ≤ p.B ^ 4}

def Wide (p : Params q) (K : Cell) : Prop :=
  ∀ P : Plane, p.B ^ 6000 * |P 0| ≤ K.support P

variable {p : Params q}

lemma Wide.step {K : Cell} (hK : Wide p K) {w : Window p}
    {i h : ℕ} (hi : 0 < i)
    {X Y : Plane} (hP : X + Y ∈ w.band i (h + 1))
    (hX : X ∈ thin p K) : Y ∈ w.band i h :=
  w.step_controller hi hP ((hK X).trans hX)

variable {E : Type}

structure Propagator (w : Window p) (V : View Plane E) (R : Type) [CommRing R] where
  Good : ℕ → (E → R) → Set Plane → Prop
  subset {i x U W} : Good i x U → W ⊆ U → Good i x W
  union {i x U W} : Good i x U → Good i x W → Good i x (U ∪ W)
  zero {i U} : Good i 0 U
  sub {i x y U} : Good i x U → Good i y U → Good i (x - y) U
  wall {K : Cell} {x : E → R} {i h : ℕ} :
    V.center.HoldsOn K x → i ≤ p.k →
    Good i x (w.band i h ∩ (thin p K)ᶜ)

  mul {A B K : Cell} {x y : E → R} {i h : ℕ} :
    V.center.HoldsOn A x → V.center.HoldsOn B y →
    Good 1 x (w.band 1 h) → Good i y (w.band i h) →
    0 < i → i + 1 ≤ p.k →
    (∀ X Y : Plane, X + Y ∈ w.band (i + 1) (h + 1) ∩ thin p K →
      X ∈ thin p A → Y ∈ thin p B → X ∈ w.band 1 h ∧ Y ∈ w.band i h) →
    Good (i + 1) (x * y) (w.band (i + 1) (h + 1) ∩ thin p K)
  bit {K : Cell} {z x : E → R} {i h : ℕ} :
    V.center.HoldsOn K z → Wide p K → (∀ e, z e = 0 ∨ z e = 1) →
    Good i x (w.band i h) → 0 < i → i ≤ p.k →
    Good i (z * x) (w.band i (h + 1))

namespace Propagator

variable {w : Window p} {V : View Plane E} {R : Type} [CommRing R]
  (T : Propagator w V R)
variable {i h : ℕ} {U : Set Plane}

lemma add {x y : E → R} (hx : T.Good i x U) (hy : T.Good i y U) :
    T.Good i (x + y) U := by
  simpa only [zero_sub, sub_neg_eq_add] using T.sub hx (T.sub T.zero hy)

lemma sum {ι : Type} (s : Finset ι) (x : ι → E → R)
    (h : ∀ a ∈ s, T.Good i (x a) U) : T.Good i (∑ a ∈ s, x a) U :=
  Finset.sum_induction x (fun y => T.Good i y U) (fun _ _ => T.add) T.zero h

lemma split {ι : Type} [Fintype ι] {x : ι → E → R}
    (K : ι → Cell) (hc : ∀ a, V.center.HoldsOn (K a) (x a))
    (hik : i ≤ p.k)
    (hd : ∀ P ∈ w.band i h, ∀ a b, P ∈ thin p (K a) → P ∈ thin p (K b) → a = b)
    (a : ι)
    (hx : T.Good i (∑ b, x b) (w.band i h ∩ thin p (K a))) :
    T.Good i (x a) (w.band i h) := by
  classical
  suffices hh : T.Good i (x a) (w.band i h ∩ thin p (K a)) by
    simpa only [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
      using T.union hh (T.wall (h := h) (hc a) hik)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hx
  rw [← add_sub_cancel_right (x a) (∑ b ∈ Finset.univ.erase a, x b)]
  refine T.sub hx (T.sum _ _ fun b hb => ?_)
  exact T.subset (T.wall (h := h) (hc b) hik) fun P hP =>
    ⟨hP.1, fun hbad => (Finset.mem_erase.mp hb).1 (hd P hP.1 b a hbad hP.2)⟩

lemma perm {n : ℕ} {x : Sig n E R} {π : E → Equiv.Perm (Fin n)} {K : Cell}
    (hc : V.center.HoldsOn K π) (hw : Wide p K)
    (hi : 0 < i) (hik : i ≤ p.k)
    (hx : ∀ j, T.Good i (x j) (w.band i h)) :
    ∀ j, T.Good i (scramble π x j) (w.band i (h + 1)) := by
  intro j
  rw [scramble_apply_eq_sum]
  refine T.sum _ _ fun l _ => T.bit ?_ hw ?_ (hx l) hi hik
  · exact hc.map (fun π' => if l = π'.symm j then 1 else 0)
  · intro e
    simp only [permEntry]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

end Propagator
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} {p : Params q} {E : Type} {V : View Plane E}
  {R : Type} [CommRing R] {w : Window p}

private lemma retained_step (W : Walls p)
    {i j l : p.Bin} {d h : ℕ}
    (hr : i.Retain j l (d + 1)) (hd : 0 < d) (hdk : d + 1 ≤ p.k)
    (X Y : Plane) (hp : X + Y ∈ w.band (d + 1) (h + 1) ∩ thin p (W.poly l))
    (hX : X ∈ thin p (W.poly i)) (hY : Y ∈ thin p (W.poly j)) :
    X ∈ w.band 1 h ∧ Y ∈ w.band d h := by
  obtain ⟨hpos, hs⟩ := hr.regW.sector
    ((W.wall l).sector (w.eta_le (Nat.succ_pos _) hp.1) hp.2)
  have hB : (X + Y) 0 ≤ p.B ^ 2 := by
    rw [sq]
    exact ((div_le_iff₀ (by positivity)).mp (w.div_le hp.1)).trans
      (mul_le_mul p.q_le ((Nat.cast_le.mpr hdk).trans p.k_le) (by positivity) p.B_pos.le)
  obtain ⟨hx, hy⟩ := hr.pin hd (W.wall i) (W.wall j) hX hY rfl hpos hB hs
  exact ⟨w.backstep hp.1 (by simpa using hx), w.backstep hp.1 hy⟩

namespace Propagator

variable (T : Propagator w V R) {n : ℕ} {s : Setup p V n R}
  {d h : ℕ}

private lemma gap {x u a : Sig n E R}
    (sp : Gap p V x u a) (hd : 0 < d) (hdk : d ≤ p.k) (r : Fin n)
    (hx : T.Good d (x r) (w.band d h)) :
    T.Good d (u r) (w.band d h) := by
  refine T.split (x := fun b => cond b (u r) (a r))
    (fun b => cond b p.Kup p.Kdown) ?_ hdk ?_ true ?_
  · rintro (_|_)
    · exact sp.held_down r
    · exact sp.held_up r
  · intro P hp
    have hne (hu : P ∈ thin p p.Kup) (hdn : P ∈ thin p p.Kdown) : False :=
      (p.gap_unique (w.eta_le hd hp)).elim (fun h => h.not_ge hu) (fun h => h.not_ge hdn)
    rintro (_|_) (_|_) hi hj
    exacts [rfl, (hne hj hi).elim, (hne hi hj).elim, rfl]
  · rw [Fintype.sum_bool]
    rw [← sp.add_eq] at hx
    exact T.subset hx Set.inter_subset_left

private lemma fan {z : p.Bin → Sig n E R} (W : Walls p)
    (held : ∀ i, Held V (p.Kcom ⊔ W.poly i) (z i))
    (hd : 0 < d) (hdk : d ≤ p.k) (i : p.Bin) (r : Fin n)
    (hx : T.Good d ((∑ j, z j) r) (w.band d h ∩ thin p (W.poly i))) :
    T.Good d (z i r) (w.band d h) := by
  rw [Finset.sum_apply] at hx
  exact T.split W.poly (fun j => (held j).mono le_sup_right r) hdk
    (fun _ hp i j => (W.wall i).unique (W.wall j) (w.eta_le hd hp)) i hx

theorem propagate {x : Sig n E R} (hx : Derived s d h x) (hdk : d ≤ p.k)
    (hY : ∀ r, T.Good 1 (s.Y r) (w.band 1 0)) :
    ∀ r, T.Good d (x r) (w.band d h) := by
  induction hx with
  | input => exact hY
  | mono _ le ih => exact fun r => T.subset (ih hdk r) (w.band_antitone le)
  | zero => exact fun _ => T.zero
  | sub _ _ ix iy => exact fun r => T.sub (ix hdk r) (iy hdk r)
  | perm dx hπ ih => exact T.perm hπ p.S_horizontal dx.pos hdk (ih hdk)
  | gap dx sp ih => exact fun r => T.gap sp dx.pos hdk r (ih hdk r)
  | fan dz held i ih =>
    intro r
    apply T.fan s.walls held dz.pos hdk
    exact T.subset (ih hdk r) Set.inter_subset_left
  | filtered _ dy hx hy sum held retain ix iy =>
    intro r
    apply T.fan s.walls held (Nat.succ_pos _) hdk
    rw [sum, Pi.mul_apply]
    exact T.mul (hx.mono le_sup_right r) (hy.mono le_sup_right r)
      (ix p.k_pos r) (iy (Nat.le_of_succ_le hdk) r) dy.pos hdk
      (retained_step s.walls retain dy.pos hdk)

end Propagator
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open Set OAI.NumberTheory.Transcendence.Tensor
variable {U W : Set Plane} {f : Plane → ℝ} {P : Plane}

lemma indicator_union_le (P : Plane) :
    (U ∪ W).indicator f P ≤ max (U.indicator f P) (W.indicator f P) := by
  by_cases hp : P ∈ U ∪ W
  · rw [indicator_of_mem hp]
    rcases hp with hp | hp
    · rw [indicator_of_mem hp]
      exact le_max_left ..
    · rw [indicator_of_mem hp]
      exact le_max_right ..
  · rw [indicator_of_notMem hp,
      indicator_of_notMem (show P ∉ U from fun h => hp (.inl h))]
    exact le_max_left ..

variable {q : ℕ} {p : Params q}

lemma indicator_wall {K : Cell} (hf : ∀ P ∈ U, f P ≤ p.B ^ 4) (P : Plane) :
    (U ∩ (thin p K)ᶜ).indicator f P ≤ K.support P :=
  indicator_apply_le' (fun hp => (hf _ hp.1).trans (le_of_not_ge hp.2))
    (fun _ => K.support_nonneg_apply _)

lemma via_small (p : Params q) {x y : ℝ}
    (hf : P ∈ U → f P ≤ p.B ^ 4) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : P ∈ U → x ≤ p.B ^ 4 → y ≤ p.B ^ 4 → f P ≤ x + y) :
    U.indicator f P ≤ x + y := by
  refine indicator_apply_le' (fun hp => ?_) (fun _ => add_nonneg hx hy)
  rcases le_total (p.B ^ 4) x with h1 | h1
  · exact (hf hp).trans (h1.trans (le_add_of_nonneg_right hy))
  rcases le_total (p.B ^ 4) y with h2 | h2
  · exact (hf hp).trans (h2.trans (le_add_of_nonneg_left hx))
  exact h hp h1 h2

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
