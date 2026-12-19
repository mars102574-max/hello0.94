module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

structure Params (q : ℕ) where
  k : ℕ
  B : ℝ
  q_ge : 2 ≤ q
  k_ge : 2 ≤ k
  k_pow : ∃ a : ℕ, k = q ^ a
  k_le : (k : ℝ) ≤ B
  q_bound : 100 * (q : ℝ) ≤ B
  B_ge : 10 ^ 4 ≤ B

namespace Params

variable {q : ℕ} (p : Params q)

theorem B_pos : 0 < p.B := lt_of_lt_of_le (by positivity) p.B_ge

theorem k_pos : 0 < p.k := lt_of_lt_of_le (by decide) p.k_ge

theorem q_le : (q : ℝ) ≤ p.B := by
  linarith [p.q_bound, show 0 ≤ (q : ℝ) by positivity]

def chi : ℝ := (p.B ^ 12)⁻¹

def T : ℝ := p.B ^ 120

def U : ℝ := p.B ^ 130

def g : ℝ := (p.B ^ 200)⁻¹

def wf : ℝ := (p.B ^ 250)⁻¹

def W : ℝ := p.B ^ 5000

def eta : ℝ := (p.B ^ 2)⁻¹

def c : ℝ := (p.B ^ 60)⁻¹

def sigma : ℝ := (p.B ^ 45)⁻¹

def zeta : ℝ := (p.B ^ 40)⁻¹

def w0 : ℝ := (p.B ^ 15)⁻¹

def kappa : ℝ := p.sigma / p.T

theorem chi_pos : 0 < p.chi := inv_pos.mpr (pow_pos p.B_pos _)

theorem T_pos : 0 < p.T := pow_pos p.B_pos _

theorem U_pos : 0 < p.U := pow_pos p.B_pos _

theorem g_pos : 0 < p.g := inv_pos.mpr (pow_pos p.B_pos _)

theorem wf_pos : 0 < p.wf := inv_pos.mpr (pow_pos p.B_pos _)

theorem W_pos : 0 < p.W := pow_pos p.B_pos _

theorem eta_pos : 0 < p.eta := inv_pos.mpr (pow_pos p.B_pos _)

theorem c_pos : 0 < p.c := inv_pos.mpr (pow_pos p.B_pos _)

theorem sigma_pos : 0 < p.sigma := inv_pos.mpr (pow_pos p.B_pos _)

theorem zeta_pos : 0 < p.zeta := inv_pos.mpr (pow_pos p.B_pos _)

theorem w0_pos : 0 < p.w0 := inv_pos.mpr (pow_pos p.B_pos _)

theorem kappa_pos : 0 < p.kappa := div_pos p.sigma_pos p.T_pos

end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
