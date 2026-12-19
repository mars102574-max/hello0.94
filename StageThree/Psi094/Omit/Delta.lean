import Psi094.Omit.Normalize
import Psi094.Omit.Rows
import Psi094.Omit.Price
import Psi094.Arc.Sides

/-! Concatenable bounds for incomplete zero lists. All multiplicities
missing from the chosen signs are charged at the larger amplitude.
The frozen-weight correction is charged once per occurrence. -/
namespace Psi094.Omit
open Complex Buthe Buthe.StageTwo Buthe.Opt.Stage3BandlimitedMain
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Psi094.Tail
open Psi094.Continuous (side)
open Psi094.Weight (piC rate)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

def cost (H a : ℝ) (count n : ℕ) (w : ℝ) : ℝ :=
  slopeCost H a * w + 2*count*rate H + 2*(↑(count-n):ℝ)*amplitude H a

def Delta (H a b : ℕ) (xs : List ZeroBox) (e : ℝ) : Prop :=
  ∀ {σ x : ℝ}, 0 < σ → σ ≤ 2 → 1 ≤ x → Real.log x ≤ 44 →
    |total (gvZeroTermM σ H x) b / Real.sqrt x - total (gvZeroTermM σ H x) a / Real.sqrt x -
      side H piC xs (Real.log x)| ≤ e ∧
    |total (gvZeroTermm σ H x) b / Real.sqrt x - total (gvZeroTermm σ H x) a / Real.sqrt x -
      side H (-piC) xs (Real.log x)| ≤ e

variable {a b c H n : ℕ} {xs ys : List ZeroBox} {e f : ℝ}

theorem Delta.mono (h : Delta H a b xs e) (hl : e ≤ f) : Delta H a b xs f := by
  intro σ x hs hs' hx ht
  exact ⟨(h hs hs' hx ht).1.trans hl,(h hs hs' hx ht).2.trans hl⟩

theorem Delta.append (h : Delta H a b xs e) (g : Delta H b c ys f) :
    Delta H a c (xs++ys) (e+f) := by
  intro σ x hs hs' hx ht
  obtain ⟨h1,h2⟩ := h hs hs' hx ht
  obtain ⟨g1,g2⟩ := g hs hs' hx ht
  have add {A B C X Y : ℝ} (h : |B-A-X| ≤ e) (g : |C-B-Y| ≤ f) :
      |C-A-(X+Y)| ≤ e+f := by
    rw [show C-A-(X+Y) = (B-A-X)+(C-B-Y) by ring]
    exact (abs_add_le _ _).trans (add_le_add h g)
  rw [Arc.side_append,Arc.side_append]
  exact ⟨add h1 g1,add h2 g2⟩

lemma sum_penalty (H l : ℝ) (xs : List ZeroBox) :
    (xs.map (penalty H l)).sum =
    slopeCost H l * (span xs / 2) + xs.length*rate H := by
  induction xs with
  | nil => simp [span]
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,ih, List.length_cons, Nat.cast_add,Nat.cast_one]
    have he : span (p::ps) = Midpoint.width p + span ps := by simp [span]
    rw [he,penalty]
    ring

theorem selected_cost {F : ℝ → ℝ} {p x : ℝ}
    (hv : Selected a b xs) (hc : (strip a b).card = n)
    (hd : ∀ v ∈ xs, ∀ i ∈ strip a b, v.contains (riemannXiZeros i) →
      |F (riemannXiZeros i).im - picked p H x v| ≤ penalty H a v)
    (hr : ∀ i ∈ strip a b, |F (riemannXiZeros i).im| ≤ amplitude H a + rate H) :
    |2 * (∑ i ∈ strip a b, F (riemannXiZeros i).im) -
       side H p xs (Real.log x)| ≤ cost H a n xs.length (span xs) := by
  obtain ⟨hl,he⟩ := compare_aux (F:=fun i => F (riemannXiZeros i).im)
    (G:=picked p H x) (D:=penalty H a) (R:=amplitude H a + rate H)
    hv.ordered hv.witness hd hr
  rw [hc] at hl he
  change |2 * _ - 2 * (xs.map (picked p H x)).sum| ≤ _
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤2)).trans_eq ?_
  rw [sum_penalty,cost,Nat.cast_sub hl]
  ring

theorem Selected.priced (hv : Selected a b xs) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ H) (hh : 200 ≤ H) (hc : ZetaWindow.count a b = n) :
    Delta H a b xs (cost H a n xs.length (span xs)) := by
  intro σ x hs hs' hx ht
  have hH : 200 ≤ (H:ℝ) := by exact_mod_cast hh
  have hpos : 0 < (H:ℝ) := by linarith
  have hx' : 0 < x := by linarith
  have hla : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hhb : (b:ℝ) ≤ H := by exact_mod_cast hb
  have hc' := (strip_eq_count hab).trans hc
  have paid (v : ZeroBox) (hp : v ∈ xs) (i : Index) (_ : i ∈ strip a b)
      (hi : v.contains (riemannXiZeros i)) :=
    located (b:=v) (γ:=(riemannXiZeros i).im) hs hs' hH hx ht hla (hv.units v hp)
      (by exact_mod_cast (hv.inside v hp).1)
      ((show (v.upper:ℝ) ≤ b by exact_mod_cast (hv.inside v hp).2).trans hhb) hi.1 hi.2
  have omitted (i : Index) (hi : i ∈ strip a b) :=
    missing hs hs' hH (show 0 < (a:ℝ) by linarith) (mem_strip.mp hi).1.le
      ((mem_strip.mp hi).2.trans hhb) x
  rw [first hab hpos hx' σ, second hab hpos hx' σ]
  exact ⟨selected_cost (F:=gvBoxTermM σ H x) hv hc' (fun v hp i hi he => (paid v hp i hi he).1)
    (fun i hi => (omitted i hi).1),
    selected_cost (F:=gvBoxTermm σ H x) hv hc' (fun v hp i hi he => (paid v hp i hi he).2)
    (fun i hi => (omitted i hi).2)⟩

#print axioms Delta.append
#print axioms Selected.priced
end
end Psi094.Omit
