import Psi094.Bezier.Residual

namespace Psi094.Bezier
open Finset Psi094.Orbit Psi094.Orbit.Pilot Psi094.Orbit.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

def mom (gs : List ℕ) := (gs.map fun g => (freq low g)^7).sum

lemma moment_eq (gs : List ℕ) :
    mom gs = (((gs.map fun g => g^7).sum:ℕ):ℝ) / ((2:ℝ)^81)^7 := by
  induction gs with
  | nil => simp [mom]
  | cons g gs ih =>
    rw [show mom (g::gs) = freq low g ^7 + mom gs from List.sum_cons,ih,
      List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_pow,add_div,
      show freq low g = (g:ℝ)/2^81 by norm_num [freq,low], div_pow]

lemma moment_bound : mom numerators ≤ 250*2000^7 := by
  rw [moment_eq,div_le_iff₀ (by positivity),mul_assoc,← mul_pow]
  exact_mod_cast moment_raw

theorem signal_error {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (k : ℕ) (gs : List ℕ) :
    |poly x (fun j => signal low gs (84877+((k+j:ℕ):ℝ))) -
      signal low gs (84880+k+x)| ≤ rate0*mom gs := by
  induction gs with
  | nil => simp [poly,signal,mom]
  | cons g gs ih =>
    have hs (v : ℝ) : signal low (g::gs) v = tone low g v + signal low gs v := by
      simp only [signal,List.map_cons,List.sum_cons]
    have hp (f g : ℕ → ℝ) : poly x (fun j => f j+g j) = poly x f+poly x g := by
      simp only [poly,mul_add,Finset.sum_add_distrib]
    simp only [hs]
    rw [hp,add_sub_add_comm,show mom (g::gs) = freq low g ^7 + mom gs from List.sum_cons,mul_add]
    exact (abs_add_le _ _).trans (add_le_add (tone_bound hx hu k g) ih)

theorem remainder {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (k : ℕ) :
    |poly x (fun j => exactSum (84877+((k+j:ℕ):ℝ))) -
      exactSum (84880+k+x)| ≤ 230/1000000 := by
  have he (f : ℕ → ℝ) : poly x (fun j => 2*f j) = 2*poly x f := by
    simp only [poly,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  unfold exactSum
  rw [he,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hr : 0 ≤ rate0 := by norm_num [rate0,pitch0]
  exact (mul_le_mul_of_nonneg_left ((signal_error hx hu k numerators).trans
    (mul_le_mul_of_nonneg_left moment_bound hr)) (by norm_num : (0:ℝ)≤2)).trans
      (by norm_num [rate0,pitch0])

#print axioms remainder
end
end Psi094.Bezier
