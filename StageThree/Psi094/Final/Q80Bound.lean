import Psi094.Final.Debit
import Direct300.Schedule

namespace Psi094.Final.Q80Bound
open Psi094.Final Buthe
set_option autoImplicit false
set_option maxHeartbeats 1200000

private def perRow : ℕ := ⌈(1 / (Direct300.unitD:ℚ) * (54/10000) * tickScale)⌉₊
def FineBox (b : ZeroBox) : Prop :=
  16384 ≤ b.lower ∧ b.upper - b.lower = 1/(Direct300.unitD:ℚ) ∧ b.multiplicity = 1

private theorem row {H : ℕ} (hH : 5766770 ≤ H) {b : ZeroBox} (h : FineBox b) :
    ticks H b ≤ perRow := by
  obtain ⟨hl,hw,hm⟩ := h
  have h1 : 1 ≤ b.lower := by linarith
  have hh : (5766770:ℚ) ≤ H := by exact_mod_cast hH
  have hs : slope H b ≤ (54/10000:ℚ) := by
    unfold Psi094.Final.slope
    rw [ite_eq_left h1]
    refine le_trans (b := 44 * (2 / (16384:ℚ) + 2 / 5766770) +
      (4 / (16384:ℚ)^2 + 200 / (5766770:ℚ)^2)) ?_ (by decide +kernel)
    gcongr
  unfold ticks perRow
  rw [hw,hm,Nat.cast_one,one_mul]
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity))

theorem widthBudget {H : ℕ} (hH : 5766770 ≤ H) {xs : List ZeroBox}
    (hn : xs.length ≤ 109451924791) (h : ∀ b ∈ xs, FineBox b) :
    (total H xs:ℚ) / tickScale < 5 / 10^16 := by
  have aux (ys : List ZeroBox) (hy : ∀ b ∈ ys, FineBox b) :
      total H ys ≤ ys.length * perRow := by
    induction ys with
    | nil => simp [total]
    | cons b ys ih =>
      have hh := row hH (hy b List.mem_cons_self)
      have ht := ih (fun a ha => hy a (List.mem_cons_of_mem b ha))
      rw [List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add hh ht
  have he := (aux xs h).trans (Nat.mul_le_mul_right perRow hn)
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr he : (total H xs:ℚ) ≤ ((109451924791 * perRow:ℕ):ℚ))
    (Nat.cast_nonneg _)) (by decide +kernel)

#print axioms widthBudget
end Psi094.Final.Q80Bound
