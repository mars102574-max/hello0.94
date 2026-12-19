import Psi094.Profile.Kernel
import Psi094.Bezier.Static

namespace Psi094.Profile
open Buthe.StageTwo.Opt.OSBridge Psi094.Weight Psi094.Continuous
open Psi094.Bezier (base burn_tangent)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def border (k : ℕ) := (169761+(k:ℝ))/4096
def price (k : ℕ) := (cost k:ℝ)/Bezier.scale

def denom (k : ℕ) : ℕ := 524288+(180224-(169761+k))

lemma denom_pos (k : ℕ) : 0 < denom k := by unfold denom;omega

lemma ratio {k : ℕ} (hk : k < ncell) : base (border k) = (denom k:ℝ)/524288 := by
  have h : 169761+k ≤ 180224 := by unfold ncell at hk;omega
  unfold base border denom
  rw [Nat.cast_add,Nat.cast_sub h]
  push_cast
  ring

theorem price_bound {k : ℕ} (hk : k < ncell) : burn 37500000000 (border k) ≤ price k := by
  let p : ℕ := 3584913000*3141592654*Bezier.scale*524288^64
  let d : ℕ := 1000000000*37500000000*(denom k)^64
  have hp := denom_pos k
  have hd : 0 < d := by unfold d;positivity
  have hc : cost k = p/d+1 := rfl
  have h1 : (p:ℝ)/d ≤ cost k := by
    rw [hc,Nat.cast_add,Nat.cast_one]
    exact (nat_div_real_bounds p d hd).2.le
  have ht : border k ≤ 44 := by
    have hu : (k:ℝ) < 9472 := by exact_mod_cast hk
    unfold border
    linarith
  refine (burn_tangent ht).trans ?_
  rw [price,le_div_iff₀ (by norm_num [Bezier.scale]),ratio hk]
  refine le_trans (le_of_eq ?_) h1
  have he : (0:ℝ) < denom k := by exact_mod_cast hp
  unfold piC p d
  push_cast
  rw [div_pow]
  field_simp <;> ring

#print axioms price_bound
end
end Psi094.Profile
