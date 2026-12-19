import Psi094.Rotate.Angle
import Psi094.Rotate.Metric
import Opt.F128

/-! The checked angle uses exactly the quadratic term of the convolution.
It works on both sides of the centre and also at the centre itself. -/
namespace Psi094.Rotate
open Buthe.StageTwo Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSBridge Buthe.StageTwo.Opt.OSKernel
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16384

def phase (v : ℝ) (tn ts hn dn ds b m o : ℕ) : ℝ :=
  v/2*dyad tn ts -
    (((m:ℝ)-o)*dyad hn ts*(dyad dn ds/2) + ((b:ℝ)/Q96R)*((m:ℝ)-o)^2)

lemma angle_exact {ts ds : ℕ} (hs : ts+ds ≤ 95) (hn dn b m o p : ℕ) :
    let z := middle hn ts dn ds (gap m o)
    let q := Nat.mul b (Nat.mul (gap m o) (gap m o))
    let l := if Nat.blt m o then Nat.add p z else p
    let u := if Nat.blt m o then q else Nat.add q z
    u ≤ l → (Nat.sub l u:ℝ)/Q96R = (p:ℝ)/Q96R -
      (((m:ℝ)-o)*dyad hn ts*(dyad dn ds/2) + ((b:ℝ)/Q96R)*((m:ℝ)-o)^2) := by
  intro z q l u h
  have hq : (q:ℝ)/Q96R = ((b:ℝ)/Q96R)*((m:ℝ)-o)^2 := by
    rw [show q = b * (gap m o * gap m o) from rfl,Nat.cast_mul,Nat.cast_mul,gap_real,
      ← sq, sq_abs]
    ring
  have hz : (z:ℝ)/Q96R = |(m:ℝ)-o| * dyad hn ts*(dyad dn ds/2) := by
    rw [show z = middle hn ts dn ds (gap m o) from rfl,middle_exact hs,gap_real]
  rw [nat_sub_eq,Nat.cast_sub h,sub_div]
  by_cases hm : m < o
  · have hn' : (m:ℝ)-o ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hm.le)
    rw [abs_of_nonpos hn'] at hz
    simp only [l,u,Nat.blt_eq,hm,if_true,nat_add_eq,Nat.cast_add,add_div]
    rw [hz,hq]
    ring
  · have hn' : 0 ≤ (m:ℝ)-o := sub_nonneg.mpr (by exact_mod_cast le_of_not_gt hm)
    rw [abs_of_nonneg hn'] at hz
    simp only [l,u,Nat.blt_eq,hm,if_false,nat_add_eq,Nat.cast_add,add_div]
    rw [hz,hq]
    ring

theorem correct {lc lr tn ts hn dn ds b m o cost cap : ℕ} {v : ℝ} {r s : CN48}
    (hv : |v - (lc:ℝ)/2^128| ≤ (lr:ℝ)/2^128)
    (h : check lc lr tn ts hn dn ds b m o r s cost cap = true) :
    ‖cn48Val s - expI (phase v tn ts hn dn ds b m o) * cn48Val r‖ +
    (cost:ℝ)/Q48R ≤ (cap:ℝ)/Q48R := by
  unfold check at h
  dsimp only at h
  simp only [Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hr,ht⟩,hs⟩,hu⟩,hw⟩,hf⟩ := h
  rw [nat_shiftLeft_mul,one_mul] at hr ht hw
  rw [nat_add_eq] at ht hs
  refine covered hf (rotation hw ?_)
  rw [angle_exact hs hn dn b m o (early lc tn ts) hu,phase,sub_sub_sub_cancel_right]
  exact log_time hv hr ht

lemma recenter {lg : F128} {v : ℝ} {lc lr : ℕ} (hv : lg.Encloses v)
    (h : (lg.c - Int.ofNat lc).natAbs + lg.r ≤ lr) :
    |v - (lc:ℝ)/2^128| ≤ (lr:ℝ)/2^128 := by
  have he : |(lg.c:ℝ)-lc| + (lg.r:ℝ) ≤ lr := by
    have ht : (((lg.c - Int.ofNat lc).natAbs:ℕ):ℝ) + (lg.r:ℝ) ≤ lr := by exact_mod_cast h
    simpa using ht
  have ht := abs_sub_le v ((lg.c:ℝ)/2^128) ((lc:ℝ)/2^128)
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2^128)] at ht
  unfold F128.Encloses at hv
  norm_num [Q,BITS] at hv ht ⊢
  linarith only [ht,hv,he]

#print axioms correct
#print axioms recenter
end
end Psi094.Rotate
