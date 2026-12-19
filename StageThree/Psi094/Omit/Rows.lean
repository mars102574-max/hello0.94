import Psi094.Omit.Selection
import Psi094.EM.Combine
import Psi094.Stream.Charge

/-! A sign change inside each interval suffices. There is no assumption
of root simplicity, and no exact cardinality or maximum width test. -/
namespace Psi094.Omit
open Complex Buthe Buthe.Opt.OneShotZeroBracket
open Psi094.Midpoint (Segment width)
open Psi094.EM (unit20 HasRoot)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000

abbrev Rows := List (ℕ × ℕ)
def boxes (rs : Rows) := rs.map (wideBoxOfRat unit20)
def span (xs : List ZeroBox) := (xs.map width).sum

variable {a b u v : ℕ} {rs : Rows}

theorem geometry (h : checkOneShotGeomAux u v rs = true) :
    rs.Pairwise (fun p q => p.2 < q.1) ∧
    ∀ p ∈ rs, u < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ v := by
  induction rs generalizing u with
  | nil => exact ⟨List.Pairwise.nil,by simp⟩
  | cons p ps ih =>
    rcases p with ⟨l,r⟩
    rw [checkOneShotGeomAux] at h
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
    obtain ⟨⟨⟨hl,hr⟩,hu⟩,ht⟩ := h
    obtain ⟨hp,hq⟩ := ih ht
    refine ⟨List.pairwise_cons.mpr ⟨fun q h => (hq q h).1,hp⟩,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨hl,hr,hu⟩
    · exact ⟨hl.trans (hr.trans (hq z hz).1), (hq z hz).2⟩

theorem from_signs (hs : checkOneShotGeomAux (a*unit20) (b*unit20) rs = true)
    (hw : ∀ p ∈ rs, HasRoot p) : Selected a b (boxes rs) := by
  obtain ⟨ho,hr⟩ := geometry hs
  have hq : 0 < (unit20:ℚ) := by norm_num [unit20]
  have bounds (p : ℕ × ℕ) (hp : p ∈ rs) :
      (a:ℚ) ≤ (wideBoxOfRat unit20 p).lower ∧ (wideBoxOfRat unit20 p).upper ≤ (b:ℚ) := by
    exact ⟨(le_div_iff₀ hq).mpr (by exact_mod_cast (hr p hp).1.le),
           (div_le_iff₀ hq).mpr (by exact_mod_cast (hr p hp).2.2)⟩
  constructor
  · apply List.pairwise_map.mpr
    exact ho.imp fun {p q} h => (div_lt_div_iff_of_pos_right hq).mpr (by exact_mod_cast h)
  · intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    rfl
  · intro p hp
    obtain ⟨q,hq',rfl⟩ := List.mem_map.mp hp
    exact bounds q hq'
  · intro p hp
    obtain ⟨q,hq',rfl⟩ := List.mem_map.mp hp
    obtain ⟨t,ht,hz⟩ := hw q hq'
    obtain ⟨hl,hu⟩ := bounds q hq'
    have h1 : ((wideBoxOfRat unit20 q).lower:ℝ) < t := by
      simp only [wideBoxOfRat,Rat.cast_div,Rat.cast_natCast]
      exact ht.1
    have h2 : t < ((wideBoxOfRat unit20 q).upper:ℝ) := by
      simp only [wideBoxOfRat,Rat.cast_div,Rat.cast_natCast]
      exact ht.2
    have hl' : (a:ℝ) ≤ (wideBoxOfRat unit20 q).lower := by exact_mod_cast hl
    have hu' : ((wideBoxOfRat unit20 q).upper:ℝ) ≤ b := by exact_mod_cast hu
    refine ⟨1/2 + I*(t:ℂ), ⟨by norm_num,by norm_num,?_,?_,hz⟩,?_,?_⟩
    · simpa using hl'.trans_lt h1
    · simpa using h2.le.trans hu'
    · simpa using h1.le
    · simpa using h2.le

theorem of_segment {δ : ℝ} {xs : List ZeroBox} (h : Segment δ a b xs)
    (hu : ∀ p ∈ xs, p.multiplicity = 1) : Selected a b xs :=
  ⟨h.valid.2.1,hu,fun p hp => ⟨(h.lower p hp).le,h.upper p hp⟩,
    fun p hp => (h.valid.2.2.1 p hp).2.2.1.exists⟩

theorem span_eq (h : ∀ p ∈ rs, p.1 ≤ p.2) :
    span (boxes rs) = (Stream.total rs:ℝ) / unit20 := by
  induction rs with
  | nil => simp [span,boxes,Stream.total]
  | cons p ps ih =>
    have hl := h p List.mem_cons_self
    have hh := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    change width (wideBoxOfRat unit20 p) + span (boxes ps) =
      (↑(p.2-p.1+Stream.total ps):ℝ)/unit20
    rw [hh,Nat.cast_add,Nat.cast_sub hl,add_div,sub_div]
    simp [width,wideBoxOfRat]

#print axioms from_signs
#print axioms of_segment
#print axioms span_eq
end
end Psi094.Omit

