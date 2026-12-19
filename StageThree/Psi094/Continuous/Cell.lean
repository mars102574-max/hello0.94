import Psi094.Continuous.Sweep

/-! Each cell is enclosed using just a centre and a radius for the 32
neighbouring nodes. Either endpoint is itself a node. -/
namespace Psi094.Continuous
open Finset Psi094.Interp
open Buthe Buthe.Opt.Stage3ExplicitFormula Psi094.Weight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

def node (a h : ℝ) (j : ℕ) : ℝ := a + (j - (15:ℝ))*h

def Span (a h c r : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ j ∈ range 32, |f (node a h j) - c| ≤ r

theorem Span.nonneg {a h c r : ℝ} {f : ℝ → ℝ} (hs : Span a h c r f) : 0 ≤ r :=
  (abs_nonneg _).trans (hs 15 (by decide))

theorem between {a h c r t x : ℝ} {f : ℝ → ℝ} (hs : Span a h c r f)
    (hx : 0 < x) (hu : x < 1) (ht : t = a+x*h) :
    |combine x h t f - c| ≤ 10/3*r := by
  have he : (∑ j ∈ range 32, weight x j) = 1 := (interp hx hu h).normalized
  have hw : c = ∑ j ∈ range 32, weight x j*c := by rw [← Finset.sum_mul,he,one_mul]
  rw [combine,hw,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (stable hx hu) hs.nonneg)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun j hj => ?_)
  have hj' : t + offset (start x h) h j = node a h j := by
    rw [ht]
    unfold node offset start
    ring
  rw [← mul_sub,abs_mul,hj']
  exact mul_le_mul_of_nonneg_left (hs j hj) (abs_nonneg _)

theorem cell {a h c r t ε : ℝ} {f : ℝ → ℝ} (hs : Span a h c r f)
    (hε : 0 ≤ ε) (hl : a ≤ t) (hr : t ≤ a + h)
    (herr : ∀ x : ℝ, 0 < x → x < 1 → |combine x h t f - f t| ≤ ε) :
    |f t - c| ≤ 10/3*r+ε := by
  have hr' : r ≤ 10/3*r+ε := by linarith [hs.nonneg]
  rcases hl.eq_or_lt with e|l
  · have ht : node a h 15 = t := by rw [← e]; norm_num [node]
    rw [← ht]
    exact (hs 15 (by decide)).trans hr'
  rcases hr.eq_or_lt with e|u
  · have ht : node a h 16 = t := by rw [e]; norm_num [node]
    rw [← ht]
    exact (hs 16 (by decide)).trans hr'
  have hp : 0 < h := by linarith
  have hx : 0 < (t-a)/h := div_pos (sub_pos.mpr l) hp
  have hu : (t-a)/h < 1 := (div_lt_one hp).mpr (by linarith)
  have ht : t = a + (t-a)/h*h := by rw [div_mul_cancel₀ _ hp.ne'];ring
  have hc := between hs hx hu ht
  have he := herr _ hx hu
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hc).1,(abs_le.mp he).2],
    by linarith [(abs_le.mp hc).2,(abs_le.mp he).1]⟩

def side (H p : ℝ) (bs : List ZeroBox) (t : ℝ) : ℝ :=
  sweep H t bs (frozen p H)

theorem side_cell {a h c r t H p : ℝ} {A : ℕ} {bs : List ZeroBox}
    (hh : 0 ≤ h) (hd : h ≤ 1/2^35) (hH : 0 < H) (ht : H ≤ 37500000000)
    (hp : |p| ≤ 4) (ha : A ≤ 37500000000) (hv : ValidWideZeroList 0 A bs)
    (hs : Span a h c r (side H p bs)) (hl : a ≤ t) (hr : t ≤ a+h) :
    |side H p bs t - c| ≤ 10/3*r+1/1000000 :=
  cell hs (by norm_num) hl hr (fun _ hx hu => sweep_cell hx hu hh hd hH ht hp ha hv t)

#print axioms side_cell
end
end Psi094.Continuous
