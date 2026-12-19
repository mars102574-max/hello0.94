import Psi094.Profile.Control
import Psi094.Profile.Static
import Psi094.Profile.Moment
import Psi094.Continuous.Grid

/-! Continuous bounds from one retained central cell of a checked tile. -/
namespace Psi094.Profile
open Finset Psi094.Orbit Psi094.Continuous
open Psi094.Bezier (poly control poly_bound)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def site (k : ℕ) (x : ℝ) := time (mode 0) (169760+k+x)
def quota (a : ℕ) := (a:ℝ)/1000000

theorem cover_log {t : ℝ} (hl : 5305/128 ≤ t) (hu : t ≤ 5601/128) :
    ∃ k : ℕ, k < ncell ∧ ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ t = site k x := by
  have he : t ≤ (5305:ℝ)/128 + ncell * pitch0 := by norm_num [ncell,pitch0];linarith
  obtain ⟨k,hk,h1,h2⟩ := cover (by decide : 0 < ncell) hl he
  refine ⟨k,hk,t*4096-169760-k,?_,?_,?_⟩
  all_goals norm_num [time,mode,pitch0,site] at h1 h2 ⊢ <;> linarith

theorem poly_cell {w b h k : ℕ} {x : ℝ}
    (hb : b ≤ 7600) (hw : rows (mode b) 10 Data.numerators = w)
    (hc : cell w b h k = true) (hk : k < 1900) (ha : b+k < ncell)
    (hx : 0 ≤ x) (hu : x ≤ 1) :
    burn 37500000000 (site (b+k) x) +
      |poly x (fun j => exactSum (169757+(((b+k)+j:ℕ):ℝ)))| ≤
        quota (atCell h k) + 104/1000000 := by
  have ht : site (b+k) x ≤ border (b+k) := by
    norm_num [site,time,mode,border];linarith
  have hs := (burn_mono (by norm_num : (0:ℝ)<37500000000) ht).trans (price_bound ha)
  rw [add_comm,← le_sub_iff_add_le]
  apply poly_bound hx hu
  intro i hi
  have he := certified hc hi
  change _ + price (b+k) ≤ quota (atCell h k) at he
  have hd := control_dist (f:=fun j => estimate w (k+j))
      (g:=fun j => exactSum (169757+(((b+k)+j:ℕ):ℝ))) hi (fun j hj => by
        have ht' := sample_error (i:=k+j) hb hw (by rw [mem_range] at hj;omega)
        rw [show 169757+(↑(b+k+j:ℕ):ℝ)=169757+(b:ℝ)+(↑(k+j:ℕ):ℝ) by push_cast;ring]
        exact ht')
  have hr := abs_le.mp hd
  exact abs_le.mpr ⟨by linarith only [hr.2,hs,he,neg_le_abs (control i (fun j => estimate w (k+j)))],
    by linarith only [hr.1,hs,he,le_abs_self (control i (fun j => estimate w (k+j)))]⟩

def Certified (k a : ℕ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
  burn 37500000000 (site k x) + |exactSum (169760+k+x)| ≤ quota a + 381/1000000

theorem local_bound {b w h k : ℕ}
    (hb : b ≤ 7600) (hw : rows (mode b) 10 Data.numerators = w)
    (hc : cell w b h k = true) (hk : k < 1900) (ha : b+k < ncell) :
    Certified (b+k) (atCell h k) := by
  intro x hx hu
  set P := poly x (fun j => exactSum (169757+(((b+k)+j:ℕ):ℝ)))
  have hp := poly_cell hb hw hc hk ha hx hu
  have hr := remainder hx hu (b+k)
  have ht := abs_sub_le (exactSum (169760+((b+k:ℕ):ℝ)+x)) P 0
  rw [sub_zero,sub_zero,abs_sub_comm] at ht
  linarith only [hp,hr,ht]

#print axioms cover_log
#print axioms local_bound
end
end Psi094.Profile
