import Psi094.Profile.Sweep
import Psi094.Orbit.Wave
import Psi094.Bezier.TrueSum

/-! The arithmetic uses Psi094.Profile.Data.numerators in a fixed order. The exact equality
below is needed before any conclusion about the real zeros is drawn. -/
namespace Psi094.Profile
open Complex Buthe Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedMain
open Psi094.Weight Psi094.Orbit Psi094.Midpoint Psi094.Tail
open Psi094.Orbit.Pilot (stamp tag mid_exact)
open Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

structure Input (bs : List ZeroBox) : Prop where
  valid : ValidWideZeroList 0 4096 bs
  fine : ∀ b ∈ bs, Fine (2/1048576) b
  cardinal : (positive 4096).card = 3573
  aligned : bs.map stamp = Psi094.Profile.Data.numerators.map tag

theorem from_rows {gs : List ℕ} {bs : List ZeroBox} (H j : ℝ) (hh : 4096 ≤ H)
    (he : bs.map stamp = gs.map tag) (hg : ∀ g ∈ gs, g ∈ Psi094.Profile.Data.numerators) :
    sweep H (time (mode 0) j) bs lead = 2 * signal (mode 0) gs j := by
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
      change boxMid b = freq (mode 0) g at hm
      obtain ⟨ha,hu⟩ := Psi094.Profile.bounds (hg _ (List.mem_cons_self ..))
      have hx : boxClampedMid H b = freq (mode 0) g := by
        rw [boxClampedMid,hm,min_eq_right (hu.trans hh),max_eq_right (by linarith)]
      have ht := ih (gs:=gs) he.2 (fun q hq => hg q (List.mem_cons_of_mem _ hq))
      simp only [sweep,signal,List.map_cons,List.sum_cons,hx,hmul,Nat.cast_one,one_mul,
        tone_wave,mul_add] at ht ⊢
      rw [ht]

theorem Input.sweep_exact {bs : List ZeroBox} (inp : Input bs) {H : ℝ} (hh : 4096 ≤ H) (j : ℝ) :
    sweep H (time (mode 0) j) bs lead = exactSum j :=
  from_rows H j hh inp.aligned (fun _ h => h)

#print axioms Input.sweep_exact
end
end Psi094.Profile
