import Psi094.Bezier.Moment
import Psi094.Continuous.Grid

/-! A fully evaluated continuous bound. It uses the pole terms of the
1517 certified midpoints and the moving static term. -/
namespace Psi094.Bezier
open Psi094.Orbit Psi094.Orbit.Pilot Psi094.Continuous
open Psi094.Weight Psi094.EM
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

theorem cover_low {t : ℝ} (hl : 5305/128 ≤ t) (hu : t ≤ 5601/128) :
    ∃ k : ℕ, k < ncell ∧ ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
      t = time low (84880+k+x) ∧ t ≤ border k := by
  have he : t ≤ (5305:ℝ)/128 + ncell * pitch0 := by norm_num [ncell,pitch0];linarith
  obtain ⟨k,hk,h1,h2⟩ := cover (by decide : 0 < ncell) hl he
  refine ⟨k,hk,t*2048-84880-k,?_,?_,?_,?_⟩
  all_goals norm_num [time,low,pitch0,border] at h1 h2 ⊢ <;> linarith

theorem pole {t : ℝ} (hl : 5305/128 ≤ t) (hu : t ≤ 5601/128) :
    burn 37500000000 t + |sweep 37500000000 t list2000 lead| ≤ 812457/1000000 := by
  obtain ⟨k,hk,x,hx,hy,he,ht⟩ := cover_low hl hu
  have hs : sweep 37500000000 t list2000 lead = exactSum (84880+k+x) := by
    rw [he,sweep_exact (by norm_num : (2000:ℝ) ≤ 37500000000)]
  rw [hs]
  set P := poly x (fun j => exactSum (84877+((k+j:ℕ):ℝ)))
  have h := poly_cell hk hx hy ht
  have hr := remainder hx hy k
  have hu' := abs_sub_le (exactSum (84880+k+x)) P 0
  rw [sub_zero,sub_zero,abs_sub_comm] at hu'
  linarith only [h,hr,hu']

#print axioms pole
end
end Psi094.Bezier
