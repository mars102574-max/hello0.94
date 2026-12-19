import Psi094.Arc.Sweep
import Psi094.Arc.Residual
import Psi094.Corridor.Error

/-! Uniform continuous control with an interval-specific ceiling.
The static penalty is kept separate so each range can use its own H. -/
namespace Psi094.Arc
open Finset Psi094.Orbit Psi094.Continuous
open Psi094.Profile (atCell estimate exactSum quota pitch0)
open Psi094.Profile.Data (numerators)
open Psi094.Bezier (poly control poly_bound)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def site (k : ℕ) (x : ℝ) := time (Profile.mode 0) (90112+k+x)
def Within (k : ℕ) (x : ℝ) := ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ Real.log x = site k y

theorem cover_log {t : ℝ} (hl : 22 ≤ t) (hu : t ≤ 44) :
    ∃ k : ℕ, k < ncell ∧ ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ t = site k x := by
  have he : t ≤ (22:ℝ) + ncell * pitch0 := by norm_num [ncell,pitch0];linarith
  obtain ⟨k,hk,h1,h2⟩ := cover (by decide : 0 < ncell) hl he
  refine ⟨k,hk,t*4096-90112-k,?_,?_,?_⟩
  all_goals norm_num [time,Profile.mode,pitch0,site] at h1 h2 ⊢ <;> linarith

theorem locate {x : ℝ} (hl : 4294967296 < x) (hu : x ≤ ((10^19:ℕ):ℝ)) :
    ∃ k : ℕ, k < ncell ∧ Within k x :=
  cover_log (Corridor.log_start hl.le) (Corridor.log_stop (by linarith) hu)

theorem poly_cell {w b h k : ℕ} {x : ℝ}
    (hb : b ≤ 86240) (hw : rows (mode b) 11 numerators = w)
    (hc : cell w h k = true) (hk : k < 3920) (hx : 0 ≤ x) (hu : x ≤ 1) :
    |poly x (fun j => exactSum (90109+(((b+k)+j:ℕ):ℝ)))| ≤
        quota (atCell h k) + 312/1000000 := by
  apply poly_bound hx hu
  intro i hi
  have he := certified hc hi
  have hd := control_dist (f:=fun j => estimate w (k+j))
      (g:=fun j => exactSum (90109+(((b+k)+j:ℕ):ℝ))) hi (fun j hj => by
        have ht' := sample_error (i:=k+j) hb hw (by rw [mem_range] at hj;omega)
        rw [show 90109+(↑(b+k+j:ℕ):ℝ)=90109+(b:ℝ)+(↑(k+j:ℕ):ℝ) by push_cast;ring]
        exact ht')
  have hr := abs_le.mp hd
  exact abs_le.mpr ⟨by linarith only [hr.2,he,neg_le_abs (control i (fun j => estimate w (k+j)))],
    by linarith only [hr.1,he,le_abs_self (control i (fun j => estimate w (k+j)))]⟩

def Certified (k a : ℕ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
  |exactSum (90112+k+x)| ≤ quota a + 589/1000000

theorem local_bound {b w h k : ℕ}
    (hb : b ≤ 86240) (hw : rows (mode b) 11 numerators = w)
    (hc : cell w h k = true) (hk : k < 3920) :
    Certified (b+k) (atCell h k) := by
  intro x hx hu
  set P := poly x (fun j => exactSum (90109+(((b+k)+j:ℕ):ℝ)))
  have hp := poly_cell hb hw hc hk hx hu
  have hr := remainder hx hu (b+k)
  have ht := abs_sub_le (exactSum (90112+((b+k:ℕ):ℝ)+x)) P 0
  rw [sub_zero,sub_zero,abs_sub_comm] at ht
  linarith only [hp,hr,ht]

def Envelope (cap : ℕ → ℕ) : Prop := ∀ k : ℕ, k < ncell → Certified k (cap k)

#print axioms locate
#print axioms local_bound
end
end Psi094.Arc
