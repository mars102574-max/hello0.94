import Psi094.Continuous.Cell

/-! Finite local test for both signed sides. Static charges may vary by
cell or use an upper bound shared by a whole block. -/
namespace Psi094.Continuous
open Buthe Buthe.Opt.Stage3ExplicitFormula Psi094.Weight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

def burn (H v : ℝ) := Real.exp (v/2) * (piC/H)

def Pass (H : ℝ) (bs : List ZeroBox) (B a h : ℝ) : Prop :=
  ∃ u r v s : ℝ, Span a h u r (side H piC bs) ∧ Span a h v s (side H (-piC) bs) ∧
    burn H (a+h) - u + 10/3*r + 1/1000000 ≤ B ∧
    burn H (a+h) + v + 10/3*s + 1/1000000 ≤ B

lemma burn_mono {H t v : ℝ} (hh : 0 < H) (ht : t ≤ v) : burn H t ≤ burn H v := by
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith : t/2 ≤ v/2))
    (by unfold piC;positivity)

lemma static_le {H x v : ℝ} (hh : 0 < H) (hx : 0 < x) (ht : Real.log x ≤ v) :
    Real.sqrt x * (piC/H) ≤ burn H v := by
  have he : Real.exp (Real.log x / 2) = Real.sqrt x := by
    have he' : Real.exp (Real.log x / 2) ^ 2 = x := by
      rw [pow_two,← Real.exp_add,add_halves,Real.exp_log hx]
    exact (Real.sqrt_sq (Real.exp_pos _).le).symm.trans (congrArg Real.sqrt he')
  exact le_trans (show Real.sqrt x * (piC/H) ≤ burn H (Real.log x) by
    rw [burn,he]) (burn_mono hh ht)

theorem demand_of_sides {H x B : ℝ} {bs : List ZeroBox}
    (hp : Real.sqrt x * (piC/H) - side H piC bs (Real.log x) ≤ B)
    (hm : Real.sqrt x * (piC/H) + side H (-piC) bs (Real.log x) ≤ B) :
    demand H bs x ≤ B := by
  obtain ⟨hp',hm'⟩ := split_sweep H (Real.log x) bs
  rw [side,hp'] at hp
  rw [side,hm'] at hm
  rw [demand,abs_eq_max_neg]
  rcases le_total (sweep H (Real.log x) bs (frozen 0 H)) (-sweep H (Real.log x) bs (frozen 0 H)) with h|h
  · rw [max_eq_right h]
    linarith only [hp]
  · rw [max_eq_left h]
    linarith only [hm]

theorem Pass.sound {a h B x H : ℝ} {A : ℕ} {bs : List ZeroBox}
    (ok : Pass H bs B a h)
    (hh : 0 ≤ h) (hd : h ≤ 1/2^35) (hH : 0 < H) (ht : H ≤ 37500000000)
    (ha : A ≤ 37500000000) (hv : ValidWideZeroList 0 A bs)
    (hx : 0 < x) (hl : a ≤ Real.log x) (hr : Real.log x ≤ a+h) :
    demand H bs x ≤ B := by
  obtain ⟨u,r,v,s,hp,hm,h1,h2⟩ := ok
  have hu := side_cell hh hd hH ht (by norm_num [piC]) ha hv hp hl hr
  have hv' := side_cell hh hd hH ht (by norm_num [piC]) ha hv hm hl hr
  have hc := static_le hH hx hr
  exact demand_of_sides (by linarith only [hc,h1,(abs_le.mp hu).1])
    (by linarith only [hc,h2,(abs_le.mp hv').2])

#print axioms Pass.sound
end
end Psi094.Continuous
