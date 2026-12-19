import Psi094.Tail.Terms

namespace Psi094.Tail
open Complex Buthe.Opt.Stage3BandlimitedFormula Buthe.Opt.Stage3BandlimitedMain
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3ContourBounds
open Buthe.Opt.OAIRHBridge OAI.NumberTheory.ExtendedRiemannHypothesis
noncomputable section
set_option maxHeartbeats 650000

/-- Bound both real parts, with the conjugate zeros included. We keep the
    kernel height H fixed when splitting a range of ordinates. -/
def Charge (H a b : ℕ) (E : ℝ) : Prop :=
  ∀ σ x : ℝ, 0 < σ → σ ≤ 2 → 0 < x →
    |total (gvZeroTermM σ H x) b - total (gvZeroTermM σ H x) a| ≤ Real.sqrt x * E ∧
    |total (gvZeroTermm σ H x) b - total (gvZeroTermm σ H x) a| ≤ Real.sqrt x * E

theorem Charge.mono {H a b : ℕ} {E F : ℝ} (h : Charge H a b E) (hle : E ≤ F) :
    Charge H a b F := by
  intro σ x h0 h2 hx
  have hh := h σ x h0 h2 hx
  have hmul := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg x)
  exact ⟨hh.1.trans hmul, hh.2.trans hmul⟩

theorem Charge.add {H a b c : ℕ} {E F : ℝ} (h : Charge H a b E) (g : Charge H b c F) :
    Charge H a c (E+F) := by
  intro σ x h0 h2 hx
  have ht (T : ℂ → ℂ) (u : |total T b - total T a| ≤ Real.sqrt x * E)
      (v : |total T c - total T b| ≤ Real.sqrt x * F) :
      |total T c - total T a| ≤ Real.sqrt x * (E+F) := by
    rw [mul_add,add_comm (Real.sqrt x * E)]
    exact (abs_sub_le _ (total T b) _).trans (add_le_add v u)
  have hh := h σ x h0 h2 hx
  have hg := g σ x h0 h2 hx
  exact ⟨ht _ hh.1 hg.1, ht _ hh.2 hg.2⟩

def denom (H : Nat) : ℝ := 5 * (H:ℝ)^2
def pieceCost (H a n : ℕ) : ℕ := 38 * (H-a+3) * n

theorem whole_piece {H a b n : ℕ}
    (hH : 10000 ≤ H) (hw : 73 * H ≤ 75 * a)
    (hab : a ≤ b) (hb : b ≤ H) (hn : (strip a b).card ≤ n) :
    Charge H a b ((pieceCost H a n : ℝ) / denom H) := by
  intro σ x hσ hσ2 hx
  have hp : (0:ℝ) < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  set B : ℝ := (19 / 5 : ℝ) * ((H:ℝ) - a + 3) / (H:ℝ)^2
  have haH : (a:ℝ) ≤ (H:ℝ) := by exact_mod_cast hab.trans hb
  have hB : 0 ≤ B := by
    have : 0 ≤ (H:ℝ)-a := sub_nonneg.mpr haH
    unfold B
    positivity
  have hterm : ∀ i ∈ strip a b,
      ‖gvZeroTermM σ H x (riemannXiZeros i)‖ ≤ Real.sqrt x * B ∧
      ‖gvZeroTermm σ H x (riemannXiZeros i)‖ ≤ Real.sqrt x * B := by
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hpos,hb'⟩ := mem_positive.mp h1
    have hlo : (a:ℝ) ≤ (riemannXiZeros i).im := le_of_not_gt fun ha =>
      h2 (mem_positive.mpr ⟨hpos,ha.le⟩)
    have hhi : (riemannXiZeros i).im ≤ (H:ℝ) := hb'.trans (by exact_mod_cast hb)
    have hline : riemannXiZeros i = (1/2:ℂ) + ((riemannXiZeros i).im : ℂ)*I := by
      apply Complex.ext <;> simp [riemannXiZeros_re_eq_half i]
    have hc := near_edge (H := H) (a := a) hσ hσ2 (by exact_mod_cast hH)
      (by exact_mod_cast hw) hlo hhi
    rw [← hline] at hc
    simp only [gvZeroTermM,gvZeroTermm,hpos,ite_true,norm_mul,factor_norm hx]
    exact ⟨mul_le_mul_of_nonneg_left hc.1 (Real.sqrt_nonneg x),
      mul_le_mul_of_nonneg_left hc.2 (Real.sqrt_nonneg x)⟩
  have hi : 2 * (strip a b).card * (Real.sqrt x * B) ≤
      Real.sqrt x * ((pieceCost H a n : ℝ) / denom H) := by
    have hs : ((strip a b).card:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
      (mul_nonneg (Real.sqrt_nonneg _) hB)).trans_eq ?_
    unfold B pieceCost denom
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (hab.trans hb)]
    push_cast
    ring
  exact ⟨(difference_bound (T := gvZeroTermM σ H x) (fun _ h0 h1 => gvZeroTermM_conj_w hp h0 h1)
    hab (fun i h => (hterm i h).1)).trans hi,
    (difference_bound (T := gvZeroTermm σ H x) (fun _ h0 h1 => gvZeroTermm_conj_w hp h0 h1)
    hab (fun i h => (hterm i h).2)).trans hi⟩

#print axioms whole_piece

end
end Psi094.Tail
