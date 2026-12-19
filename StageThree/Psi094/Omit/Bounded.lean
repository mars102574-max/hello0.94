import Psi094.Omit.Delta
import Psi094.Corridor.Band

/-! A frozen sum with two independent signed errors.  The initial
segment may be complete, while every appended interval may have gaps. -/
namespace Psi094.Omit
open Buthe Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedWeighted
open Buthe.Opt.Stage3BandlimitedMain
open Psi094.Weight (piC rate sweep_error)
open Psi094.Tail (total positive Approx)
open Psi094.Continuous (side)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

def Bounded (H b : ℕ) (xs : List ZeroBox) (d : ℝ) : Prop :=
  ∀ {σ x : ℝ}, 0 < σ → σ ≤ 2 → 1 ≤ x → Real.log x ≤ 44 →
    |total (gvZeroTermM σ H x) b / Real.sqrt x - side H piC xs (Real.log x)| ≤ d ∧
    |total (gvZeroTermm σ H x) b / Real.sqrt x - side H (-piC) xs (Real.log x)| ≤ d

variable {a b H : ℕ} {xs ys : List ZeroBox} {d e f T : ℝ}

theorem Bounded.mono (h : Bounded H a xs d) (he : d ≤ e) : Bounded H a xs e :=
  fun h₁ h₂ h₃ h₄ => ⟨(h h₁ h₂ h₃ h₄).1.trans he, (h h₁ h₂ h₃ h₄).2.trans he⟩

theorem Bounded.join (h : Bounded H a xs d) (g : Delta H a b ys e) :
    Bounded H b (xs++ys) (d+e) := by
  intro σ x hσ hs hx ht
  obtain ⟨h1,h2⟩ := h hσ hs hx ht
  obtain ⟨g1,g2⟩ := g hσ hs hx ht
  have add {A B X Y : ℝ} (u : |A-X| ≤ d) (v : |B-A-Y| ≤ e) : |B-(X+Y)| ≤ d+e := by
    rw [show B-(X+Y) = (A-X)+(B-A-Y) by ring]
    exact (abs_add_le _ _).trans (add_le_add u v)
  rw [Arc.side_append,Arc.side_append]
  exact ⟨add h1 g1, add h2 g2⟩

lemma rescale {s A B C : ℝ} (hs : 0 < s) :
    |A/s-B| ≤ C ↔ |A-s*B| ≤ s*C := by
  rw [← mul_le_mul_iff_right₀ hs, ← abs_of_pos hs, ← abs_mul,abs_of_pos hs,
      mul_sub,mul_div_cancel₀ _ hs.ne']

theorem Bounded.approx (h : Bounded H a xs d) (ht : T ≤ 44) :
    Approx H a (fun _ x => side H piC xs (Real.log x))
      (fun _ x => side H (-piC) xs (Real.log x)) T d := by
  intro σ x hσ hs hx hl
  obtain ⟨h1,h2⟩ := h hσ hs hx (hl.trans ht)
  have hp : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  exact ⟨(rescale hp).mp h1,(rescale hp).mp h2⟩

theorem full (ha : a ≤ H) (hh : 200 ≤ (H:ℝ))
    (hv : ValidWideZeroList 0 a xs)
    (hd : gvMidErrConstWeighted H xs 44 + 2*((positive a).card:ℝ)*rate H ≤ d) :
    Bounded H a xs d := by
  intro σ x hσ hs hx ht
  obtain ⟨h1,h2⟩ := Tail.of_list ha hh hv 44 σ x hσ hs hx ht
  obtain ⟨g1,g2⟩ := sweep_error (x:=x) hh hσ hs hv
  have hp : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have add {A B C : ℝ}
      (h : |A-Real.sqrt x*B| ≤ Real.sqrt x*gvMidErrConstWeighted H xs 44)
      (g : |B-C| ≤ 2*((positive a).card:ℝ)*rate H) : |A/Real.sqrt x-C| ≤ d :=
    (abs_sub_le _ B _).trans ((add_le_add ((rescale hp).mpr h) g).trans hd)
  exact ⟨add h1 g1,add h2 g2⟩

#print axioms Bounded.join
#print axioms Bounded.approx
#print axioms full
end
end Psi094.Omit

