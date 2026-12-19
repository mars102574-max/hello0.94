import Psi094.Tail.Block

/-! Exact integer accounting for a partition discovered without ordinates. -/
namespace Psi094.Tail

def cost (H : ℕ) : Endpoint → List Endpoint → ℕ
  | _, [] => 0
  | u, v :: vs => pieceCost H u.t (v.hi - u.lo) + cost H v vs

def valid (H : ℕ) : Endpoint → List Endpoint → Bool
  | u, [] => Nat.beq u.t H
  | u, v :: vs =>
    Nat.ble (73 * H) (75 * u.t) && Nat.ble u.t v.t && Nat.ble v.t H &&
    v.check && valid H v vs

theorem valid_charge {H : ℕ} (hH : 10000 ≤ H) {u : Endpoint} {xs : List Endpoint}
    (hu : u.check = true) (hv : valid H u xs = true) :
    Charge H u.t H ((cost H u xs : ℝ) / denom H) := by
  induction xs generalizing u with
  | nil =>
    have he : u.t = H := Nat.eq_of_beq_eq_true hv
    intro σ x _ _ _
    simp [he, cost]
  | cons v vs ih =>
    simp only [valid, Bool.and_eq_true, Nat.ble_eq] at hv
    obtain ⟨⟨⟨⟨hw,hab⟩,hb⟩,hh⟩,hr⟩ := hv
    have h0 := whole_piece hH hw hab hb (strip_count hab hu hh).2
    rw [cost, Nat.cast_add, add_div]
    exact h0.add (ih hh hr)

def within (H : ℕ) (u : Endpoint) (xs : List Endpoint) (num den : ℕ) : Bool :=
  Nat.ble 10000 H && Nat.ble 1 den && u.check && valid H u xs &&
    Nat.ble (cost H u xs * den) (num * (5 * H^2))

theorem within_sound {H num den : ℕ} {u : Endpoint} {xs : List Endpoint}
    (hok : within H u xs num den = true) :
    Charge H u.t H ((num:ℝ) / den) := by
  simp only [within, Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨hH,hd⟩,hu⟩,hv⟩,hc⟩ := hok
  refine (valid_charge hH hu hv).mono ?_
  have hp : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hd' : (0:ℝ) < den := by exact_mod_cast (show 0 < den by omega)
  unfold denom
  rw [div_le_div_iff₀ (by positivity) hd']
  exact_mod_cast hc

#print axioms within_sound
end Psi094.Tail
