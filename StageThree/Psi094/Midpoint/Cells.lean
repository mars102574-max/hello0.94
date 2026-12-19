import Psi094.Midpoint.Abel

/-! Integer certificates of integrated zero-count bounds. Each cell pays
in units of 10⁻⁹. All proposed bounds are verified by natural arithmetic. -/
namespace Psi094.Midpoint
open Psi094.Tail
set_option autoImplicit false
set_option maxHeartbeats 600000

def check (b : ℕ) : ℕ → ℕ → List (Endpoint × ℕ) → Bool
  | a, _, [] => Nat.beq a b
  | a, n, (v,k)::vs =>
    Nat.ble 1 a && Nat.ble a v.t && v.check &&
      Nat.ble (v.hi * (v.t-a) * 1000000000) (k * (a * v.t)) &&
      Nat.ble k n && check b v.t (n-k) vs

def Gap (a b n : ℕ) : Prop := potential b ≤ potential a + n/(1000000000:ℝ)

theorem Gap.add {a b c n m : ℕ} (h : Gap a b n) (h' : Gap b c m) :
    Gap a c (n+m) := by
  unfold Gap at *
  rw [Nat.cast_add,add_div]
  linarith

theorem check_sound {a b n : ℕ} {xs : List (Endpoint × ℕ)} (h : check b a n xs = true) :
    Gap a b n := by
  induction xs generalizing a n with
  | nil =>
    have he : a = b := Nat.eq_of_beq_eq_true h
    rw [he,Gap]
    exact le_add_of_nonneg_right (by positivity)
  | cons p ps ih =>
    obtain ⟨v,k⟩ := p
    simp only [check,Bool.and_eq_true,Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨⟨ha,hv⟩,hc⟩,hcost⟩,hk⟩,hr⟩ := h
    have hy := potential_step ha hv (endpoint_count _ hc).2
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    have hb' : (0:ℝ) < v.t := by exact_mod_cast (lt_of_lt_of_le ha hv)
    have hi : (v.hi:ℝ)*((v.t:ℝ)-a)/((a:ℝ)*v.t) ≤ k/(1000000000:ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),← Nat.cast_sub hv]
      exact_mod_cast hcost
    have hf : Gap a v.t k := hy.trans (add_le_add le_rfl hi)
    simpa only [Nat.add_sub_of_le hk] using hf.add (ih hr)

#print axioms check_sound
end Psi094.Midpoint
