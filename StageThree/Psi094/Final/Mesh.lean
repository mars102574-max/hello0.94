import Psi094.Continuous.Block

namespace Psi094.Final
open Buthe Buthe.Opt.Stage3ExplicitFormula
open Psi094.Continuous Psi094.Weight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- Each cell uses 32 nodes on each signed sum. Rational endpoints allow
extra cells on either side of the actual logarithmic interval. -/
def Mesh (l u H : ℕ) (xs : List ZeroBox) (B : ℚ) : Prop :=
  ∃ (a h : ℚ) (n : ℕ), 0 < n ∧ 0 ≤ h ∧ h ≤ 1/2^35 ∧
    (a:ℝ) ≤ Real.log l ∧ Real.log u ≤ (a:ℝ) + n * (h:ℝ) ∧
    Grid H xs B a h n

theorem Mesh.sound {l u H : ℕ} {xs : List ZeroBox} {B : ℚ}
    (m : Mesh l u H xs B) (hv : ValidWideZeroList 0 H xs)
    (hl : 0 < l) (hh : 0 < H) (ht : H ≤ 37500000000) :
    ∀ x : ℝ, (l:ℝ) < x → x ≤ (u:ℝ) → demand H xs x ≤ B := by
  obtain ⟨a,h,n,hn,hs,hd,h₁,h₂,g⟩ := m
  intro x hxl hxu
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hx := hl'.trans hxl
  have bound := (Rat.cast_le (K:=ℝ)).mpr hd
  push_cast at bound
  exact g.everywhere hn (by exact_mod_cast hs) bound
    (by exact_mod_cast hh) (by exact_mod_cast ht) ht hv hx
    (h₁.trans (Real.log_le_log hl' hxl.le)) ((Real.log_le_log hx hxu).trans h₂)

/-- A rational enclosure shared by m adjacent cells needs m+31 samples per side. -/
structure Block where
  cost : ℚ
  plus : ℚ
  plusRadius : ℚ
  minus : ℚ
  minusRadius : ℚ

def Block.accepts (q : Block) (B : ℚ) : Prop :=
  q.cost - q.plus + 10/3*q.plusRadius + 1/1000000 ≤ B ∧
  q.cost + q.minus + 10/3*q.minusRadius + 1/1000000 ≤ B

instance (q : Block) (B : ℚ) : Decidable (q.accepts B) := by
  unfold Block.accepts
  infer_instance

theorem Block.sound {a h : ℝ} {m H : ℕ} {xs : List ZeroBox} {B : ℚ} {q : Block}
    (ok : q.accepts B) (hH : 0 < H) (hh : 0 ≤ h)
    (hc : burn H (a+m*h) ≤ q.cost)
    (hp : Shared a h q.plus q.plusRadius m (side H piC xs))
    (hm : Shared a h q.minus q.minusRadius m (side H (-piC) xs)) :
    Grid H xs B a h m := by
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr ok.1
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr ok.2
  push_cast at h₁ h₂
  exact shared_grid (by exact_mod_cast hH) hh hc hp hm h₁ h₂

end
end Psi094.Final
