import Psi094.Orbit.Angle

namespace Psi094.Orbit
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem tone_eq (a : Mode) (g : ℕ) (s t : ℝ) :
    tone a g (t-s) + tone a g (t+s) = 2*Real.cos (angle a g s)*tone a g t := by
  have ha : angle a g (t-s) = angle a g t - angle a g s := by unfold angle time;ring
  have hb : angle a g (t+s) = angle a g t + angle a g s := by unfold angle time;ring
  simp only [tone,ha,hb,Real.cos_sub,Real.cos_add,Real.sin_sub,Real.sin_add,amp]
  ring

theorem tone_ok {a : Mode} {g : ℕ} (hk : a.d+a.k ≤ 95) (hg : 14 ≤ freq a g)
    (hm : ∀ j : ℕ, j ≤ max (a.pivot+1) 4096 → angle a g j ≤ 2^44) :
    Model a g (tone a g) := by
  refine ⟨(fun t => amp_bound hg (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)),
    seed_ok hk (hm a.pivot (by omega)) hg,?_,?_⟩
  · simpa only [right,Nat.cast_add,Nat.cast_one,nat_add_eq] using
      seed_ok hk (hm (a.pivot+1) (by omega)) hg
  · intro n hn
    have hl : (2:ℕ)^n ≤ 4096 := Nat.pow_le_pow_right (by decide) hn
    have hu := (ph_spec hk (hm (2^n) (by omega))).1
    refine ⟨Real.cos (angle a g ((2:ℝ)^n)),?_,Real.abs_cos_le_one _,fun t => tone_eq _ _ _ _⟩
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hu

theorem low_ok {g : ℕ} (hg : 14*2^81 ≤ g) (hu : g ≤ 2000*2^81) :
    Model low g (tone low g) := by
  have ht : 14 ≤ freq low g ∧ freq low g ≤ 2000 := by
    have hl' : (14:ℝ)*2^81 ≤ g := by exact_mod_cast hg
    have hu' : (g:ℝ) ≤ 2000*2^81 := by exact_mod_cast hu
    have he : freq low g = g/(2:ℝ)^81 := by norm_num [freq,low]
    rw [he]
    exact ⟨(le_div_iff₀ (by positivity)).mpr hl',(div_le_iff₀ (by positivity)).mpr hu'⟩
  apply tone_ok (by decide) ht.1
  intro j hj
  have hj' : (j:ℝ) ≤ 88973 := by
    exact_mod_cast (show j ≤ 88973 from hj)
  have hs : 0 ≤ time low j := by unfold time;positivity
  refine (mul_le_mul_of_nonneg_right ht.2 hs).trans ?_
  norm_num [time,low]
  linarith

#print axioms tone_ok
#print axioms low_ok
end
end Psi094.Orbit
