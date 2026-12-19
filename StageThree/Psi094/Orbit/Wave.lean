import Psi094.Orbit.Input
import Psi094.Continuous.Wave

/-! Rewrite the real trigonometric sum as the pole contribution of the
certified list of simple boxes. Equality holds for every real t. -/
namespace Psi094.Orbit
open Complex Buthe Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedMain
open Psi094.Weight Psi094.EM
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

def lead (γ : ℝ) : ℂ := 1/line γ

theorem pole_eq (γ t : ℝ) :
    wave t γ (lead γ) = amp γ (Real.cos (γ*t)) (Real.sin (γ*t)) := by
  rw [wave,lead,mul_one_div,Complex.div_re,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  have hr : (line γ).re = 1/2 := by simp [line]
  have hi : (line γ).im = γ := by simp [line]
  rw [Complex.normSq_apply,hr,hi,amp]
  ring

theorem tone_wave (a : Mode) (g : ℕ) (j : ℝ) :
    tone a g j = wave (time a j) (freq a g) (lead (freq a g)) := (pole_eq _ _).symm

namespace Pilot
open Data

theorem from_rows {gs : List ℕ} {bs : List ZeroBox} (H j : ℝ) (hh : 2000 ≤ H)
    (he : bs.map stamp = gs.map tag) (hg : ∀ g ∈ gs, g ∈ numerators) :
    sweep H (time low j) bs lead = 2 * signal low gs j := by
  induction bs generalizing gs with
  | nil =>
    have h : gs = [] := List.map_eq_nil_iff.mp he.symm
    simp [h,sweep,signal]
  | cons b bs ih =>
    cases gs with
    | nil => simp at he
    | cons g gs =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at he
      obtain ⟨hm,hmul⟩ := mid_exact he.1
      obtain ⟨ha,hu⟩ := bounds (hg _ (List.mem_cons_self ..))
      have hx : boxClampedMid H b = freq low g := by
        rw [boxClampedMid,hm,min_eq_right (hu.trans hh),max_eq_right (by linarith)]
      have ht := ih (gs:=gs) he.2 (fun q hq => hg q (List.mem_cons_of_mem _ hq))
      simp only [sweep,signal,List.map_cons,List.sum_cons,hx,hmul,Nat.cast_one,one_mul,
        tone_wave,mul_add] at ht ⊢
      rw [ht]

theorem sweep_exact {H : ℝ} (hh : 2000 ≤ H) (j : ℝ) :
    sweep H (time low j) list2000 lead = exactSum j :=
  from_rows H j hh same (fun _ h => h)

#print axioms sweep_exact
end Pilot
end
end Psi094.Orbit
