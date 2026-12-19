import Psi094.RS.Data

/-! A single integer multiply and a binary shift per coefficient.
The input scale and the coefficient scale are independent. -/
namespace Psi094.RS
open Poly
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 65536

theorem stable {z w : ℝ} (hz : |z| ≤ 1) (hw : |w| ≤ 1) {p : Poly}
    (hp : radius p ≤ 1) :
    |val z p - val w p| ≤ (p.length:ℝ)*|z-w| := by
  induction p with
  | nil => simp [val]
  | cons a p ih =>
    have h : radius p ≤ 1 :=
      (le_add_of_nonneg_left (abs_nonneg a)).trans (by rwa [← radius])
    have hv : |val w p| ≤ 1 := by simpa using certain w p h hw
    rw [val,val,add_sub_add_left_eq_sub,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      show z*val z p-w*val w p=z*(val z p-val w p)+(z-w)*val w p by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hz).trans (ih h))
      (mul_le_of_le_one_right (abs_nonneg _) hv)

namespace Horner
abbrev S : ℕ := 2^96
abbrev D : ℕ := 10^24

def run (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::p => a + (x * run x p) / (S:ℤ)

def decode : List ℤ → Poly
  | [] => []
  | a::p => (a:ℚ)/D :: decode p

theorem round (a : ℤ) : |(↑(a / (S:ℤ)):ℝ) - (a:ℝ)/S| ≤ 1 := by
  have hp : 0 < (S:ℤ) := by decide
  have hl : (a/(S:ℤ)) * (S:ℤ) ≤ a := Int.ediv_mul_le a hp.ne'
  have hu : a < (a/(S:ℤ)+1) * (S:ℤ) := by
    have := Int.emod_lt_of_pos a hp
    have he := Int.emod_add_mul_ediv a (S:ℤ)
    rw [add_mul,one_mul,mul_comm]
    omega
  have hc : ((S:ℤ):ℝ) = (S:ℝ) := by rw [Int.cast_natCast]
  have hl' : (↑(a/(S:ℤ)):ℝ)*S ≤ (a:ℝ) := by rw [← hc]; exact_mod_cast hl
  have hu' : (a:ℝ) < ((↑(a/(S:ℤ)):ℝ)+1)*S := by rw [← hc]; exact_mod_cast hu
  have hs : 0 < (S:ℝ) := by norm_num [S]
  have hl'' := (le_div_iff₀ hs).mpr hl'
  have hu'' := (div_lt_iff₀ hs).mpr hu'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem good {x : ℤ} (h : |(x:ℝ)/S| ≤ 1) (p : List ℤ) :
    |(run x p:ℝ) - D * val ((x:ℝ)/S) (decode p)| ≤ (p.length:ℝ) := by
  induction p with
  | nil => simp [run,decode,val]
  | cons a p ih =>
    rw [run,decode,val,Int.cast_add,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,
      List.length_cons,Nat.cast_succ]
    have hr := round (x * run x p)
    rw [Int.cast_mul] at hr
    have hi := (mul_le_of_le_one_left (abs_nonneg _) h).trans ih
    rw [← abs_mul] at hi
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add hi hr))
    congr 1
    have hd : (D:ℝ) ≠ 0 := by norm_num [D]
    rw [mul_add, mul_div_cancel₀ _ hd]
    ring

theorem accurate {x : ℤ} (hx : |(x:ℝ)/S| ≤ 1) {z : ℝ} (hz : |z| ≤ 1)
    (he : |(x:ℝ)/S-z| ≤ 4/2^48)
    {p : List ℤ} (hl : p.length ≤ 28) (hb : radius (decode p) ≤ 1) :
    |(run x p:ℝ)/D - val z (decode p)| ≤ 4/10^13 := by
  have ht : (p.length:ℝ) ≤ 28 := by exact_mod_cast hl
  have hd : 0 < (D:ℝ) := by norm_num [D]
  have hh : |(run x p:ℝ)/D - val ((x:ℝ)/S) (decode p)| ≤ 28/(D:ℝ) := by
    rw [div_sub' hd.ne',abs_div,abs_of_pos hd]
    exact div_le_div_of_nonneg_right ((good hx p).trans ht) hd.le
  have hlen : (decode p).length = p.length := by
    clear hh ht hb hl
    induction p <;> simp_all only [decode,List.length_nil,List.length_cons]
  have h' := stable hx hz hb
  rw [hlen] at h'
  have hu := h'.trans (mul_le_mul ht he (abs_nonneg _) (by norm_num))
  exact (abs_sub_le _ _ _).trans ((add_le_add hh hu).trans (by norm_num [D]))

#print axioms stable
#print axioms good
#print axioms accurate
end Horner
end Psi094.RS
