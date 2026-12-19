import Psi094.Midpoint.Lip
import Opt.OneShotZeroBracket
import Opt.OSFFTWithOAIRH

/-! A zero table can be certified incrementally. Rates and denominators
may differ between windows. Composition only uses their theorems. -/
namespace Psi094.Midpoint
open Buthe Buthe.StageTwo Buthe.StageTwo.ZetaWindow Buthe.StageTwo.Opt
open Buthe.Opt.OSFFTWithOAIRH Buthe.Opt.OneShotZeroBracket
open Buthe.Opt.Stage3ExplicitFormula
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

structure Segment (δ : ℝ) (lo hi : ℕ) (xs : List ZeroBox) : Prop where
  order : lo ≤ hi
  valid : ValidWideZeroList lo hi xs
  lower : ∀ b ∈ xs, (lo:ℚ) < b.lower
  upper : ∀ b ∈ xs, b.upper ≤ (hi:ℚ)
  widths : ∀ b ∈ xs, width b ≤ δ

theorem Segment.weaken {δ δ' : ℝ} {lo hi : ℕ} {xs : List ZeroBox}
    (h : Segment δ lo hi xs) (he : δ ≤ δ') : Segment δ' lo hi xs :=
  ⟨h.order,h.valid,h.lower,h.upper,fun b hb => (h.widths b hb).trans he⟩

theorem Segment.append {δ : ℝ} {lo mid hi : ℕ} {xs ys : List ZeroBox}
    (h1 : Segment δ lo mid xs) (h2 : Segment δ mid hi ys) :
    Segment δ lo hi (xs++ys) := by
  refine ⟨h1.order.trans h2.order,
    validWideZeroList_append h1.order h2.order h1.valid h2.valid h1.upper h2.lower,?_,?_,?_⟩
  · intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact h1.lower _ h
    · exact (Nat.cast_le.mpr h1.order).trans_lt (h2.lower _ h)
  · intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact (h1.upper _ h).trans (Nat.cast_le.mpr h2.order)
    · exact h2.upper _ h
  · intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact h1.widths _ h
    · exact h2.widths _ h

theorem of_rows {lo hi d k : ℕ} {rows : List (ℕ × ℕ)}
    (hd : 0 < d) (hle : lo ≤ hi)
    (hv : ValidWideZeroList lo hi (rows.map (wideBoxOfRat d)))
    (hg : ∀ p ∈ rows, lo*d < p.1 ∧ p.2 ≤ hi*d ∧ p.2 ≤ p.1+k) :
    Segment ((k:ℝ)/d) lo hi (rows.map (wideBoxOfRat d)) := by
  have hdq : (0:ℚ) < d := by exact_mod_cast hd
  refine ⟨hle,hv,?_,?_,?_⟩
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    unfold wideBoxOfRat
    exact (lt_div_iff₀ hdq).mpr (by exact_mod_cast (hg p hp).1)
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    unfold wideBoxOfRat
    exact (div_le_iff₀ hdq).mpr (by exact_mod_cast (hg p hp).2.1)
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    have hh : (p.2:ℝ) ≤ (p.1:ℝ)+k := by exact_mod_cast (hg p hp).2.2
    simp only [width,wideBoxOfRat]
    push_cast
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

def first1146 := boxesThrough 1146 (First800Rows.boxes.map simpleBox)

theorem initial : ValidZeroList 0 1146 first1146 :=
  Certified.valid_zero_list (by simpa [first1146] using certified_0_1146)

theorem complete {δ : ℝ} {A : ℕ} {bs : List ZeroBox}
    (hd : 1/(2:ℝ)^64 ≤ δ) (h : Segment δ 1146 A bs) :
    ValidWideZeroList 0 A (first1146++bs) ∧ ∀ b ∈ first1146++bs, Fine δ b := by
  have h0 : ∀ b ∈ first1146, b.upper ≤ ((1146:ℕ):ℚ) := by
    intro b hb
    have hu := (certified_0_1146.fits b hb).2
    exact_mod_cast hu
  refine ⟨validWideZeroList_append (by decide) h.order
    (ValidWideZeroList.of_validZeroList initial) h.valid h0 h.lower,?_⟩
  intro b hb
  rcases List.mem_append.mp hb with hm | hm
  · have hw : width b ≤ 1/(2:ℝ)^64 := by
      unfold width
      have hh := (Rat.cast_le (K:=ℝ)).mpr (initial.2.2.1 b hm).2.1
      push_cast at hh
      exact hh
    exact ⟨hw.trans hd,fun _ => hw⟩
  · have hl : (1146:ℝ) < b.lower := by exact_mod_cast h.lower b hm
    exact ⟨h.widths b hm,fun hle => False.elim (not_le.mpr hl hle)⟩

#print axioms Segment.append
#print axioms complete
end
end Psi094.Midpoint
