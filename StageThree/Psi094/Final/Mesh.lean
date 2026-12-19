import Psi094.Continuous.Block

/-! The analytic interpolation allowance is evaluated at the actual mesh
spacing and cutoff. The count cap is the proved bound through 37.5 billion. -/
namespace Psi094.Final
open Buthe Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedCert
open Psi094.Continuous Psi094.Weight Psi094.Tail
set_option autoImplicit false
set_option maxHeartbeats 1600000

def interpCharge (H : ℕ) (h : ℚ) : ℚ :=
  8 * 128376742783 * (h / 557551170 * (h*H)^31)

theorem halving (H : ℕ) (h : ℚ) :
    interpCharge H (h/2) = interpCharge H h / 2^32 := by
  unfold interpCharge
  ring

theorem side_precise {a c r t p : ℝ} {h : ℚ} {H : ℕ} {xs : List ZeroBox}
    (hh : 0 ≤ h) (hH : 0 < H) (ht : H ≤ 37500000000)
    (hp : |p| ≤ 4) (hv : ValidWideZeroList 0 H xs)
    (hs : Span a h c r (side H p xs)) (hl : a ≤ t) (hr : t ≤ a+(h:ℝ)) :
    |side H p xs t - c| ≤ 10/3*r + (interpCharge H h:ℝ) := by
  have hhr : (0:ℝ) ≤ h := by exact_mod_cast hh
  have hn : ((positive H).card:ℝ) = (xs.map fun v => (v.multiplicity:ℝ)).sum := by
    rw [positive, card_pos_zerosUpTo_of_validWideZeroList hv]
    simp [Function.comp_def]
  have hcap : (xs.map fun v => (v.multiplicity:ℝ)).sum ≤ 128376742783 := by
    rw [← hn]
    exact_mod_cast (Finset.card_le_card (positive_mono ht)).trans Numbers.count37500000000.2
  have he : (interpCharge H h:ℝ) = 8 * 128376742783 * unitCost h H := by
    unfold interpCharge unitCost
    push_cast
    rfl
  rw [he]
  refine cell hs (by unfold unitCost; positivity) hl hr ?_
  intro x hx hu
  exact (sum_error hx hu hhr (by exact_mod_cast hH : (0:ℝ) < H) hp t xs).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (by norm_num))
      (by unfold unitCost; positivity))

def Guarded (H : ℕ) (xs : List ZeroBox) (B a h : ℝ) : Prop :=
  ValidWideZeroList 0 H xs → H ≤ 37500000000 →
    ∀ x : ℝ, 0 < x → a ≤ Real.log x → Real.log x ≤ a+h → demand H xs x ≤ B

def MeshGrid (H : ℕ) (xs : List ZeroBox) (B a h : ℝ) (n : ℕ) : Prop :=
  ∀ k : ℕ, k < n → Guarded H xs B (a+k*h) h

def Mesh (l u H : ℕ) (xs : List ZeroBox) (B : ℚ) : Prop :=
  ∃ (a h : ℚ) (n : ℕ), 0 < n ∧ 0 ≤ h ∧ h ≤ 1/2^38 ∧
    (a:ℝ) ≤ Real.log l ∧ Real.log u ≤ (a:ℝ) + n * (h:ℝ) ∧
    MeshGrid H xs B a h n

theorem Mesh.sound {l u H : ℕ} {xs : List ZeroBox} {B : ℚ}
    (m : Mesh l u H xs B) (hv : ValidWideZeroList 0 H xs)
    (hl : 0 < l) (_hh : 0 < H) (ht : H ≤ 37500000000) :
    ∀ x : ℝ, (l:ℝ) < x → x ≤ (u:ℝ) → demand H xs x ≤ B := by
  obtain ⟨a,h,n,hn,_,_,h₁,h₂,g⟩ := m
  intro x hxl hxu
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hx := hl'.trans hxl
  obtain ⟨k,hk,ha,hb⟩ := cover hn
    (h₁.trans (Real.log_le_log hl' hxl.le)) ((Real.log_le_log hx hxu).trans h₂)
  exact g k hk hv ht x hx ha hb

structure Block where
  cost : ℚ
  plus : ℚ
  plusRadius : ℚ
  minus : ℚ
  minusRadius : ℚ

def Block.accepts (q : Block) (H : ℕ) (h B : ℚ) : Prop :=
  q.cost - q.plus + 10/3*q.plusRadius + interpCharge H h ≤ B ∧
  q.cost + q.minus + 10/3*q.minusRadius + interpCharge H h ≤ B

instance (q : Block) (H : ℕ) (h B : ℚ) : Decidable (q.accepts H h B) := by
  unfold Block.accepts
  infer_instance

theorem Block.sound {a : ℝ} {h : ℚ} {m H : ℕ} {xs : List ZeroBox} {B : ℚ} {q : Block}
    (ok : q.accepts H h B) (hH : 0 < H) (hh : 0 ≤ h)
    (hc : burn H (a+m*(h:ℝ)) ≤ q.cost)
    (hp : Shared a h q.plus q.plusRadius m (side H piC xs))
    (hm : Shared a h q.minus q.minusRadius m (side H (-piC) xs)) :
    MeshGrid H xs B a h m := by
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr ok.1
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr ok.2
  push_cast at h₁ h₂
  intro k hk hv ht x hx hl hr
  have he : a+k*(h:ℝ)+h ≤ a+m*(h:ℝ) := by
    have hk' : (k:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
    linarith only [mul_le_mul_of_nonneg_right hk' (by exact_mod_cast hh : (0:ℝ) ≤ h)]
  have cost := (static_le (by exact_mod_cast hH : (0:ℝ) < H) hx (hr.trans he)).trans hc
  have p := side_precise hh hH ht (by norm_num [piC]) hv (hp.span hk) hl hr
  have m' := side_precise hh hH ht (by norm_num [piC]) hv (hm.span hk) hl hr
  exact demand_of_sides (by linarith only [cost,h₁,(abs_le.mp p).1])
    (by linarith only [cost,h₂,(abs_le.mp m').2])

#print axioms Block.sound
end Psi094.Final
