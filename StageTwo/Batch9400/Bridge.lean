import Psi094.Shard.Sheet
import Psi094.RS.TightWindow
import Psi094.RS.Window
import Psi094.Q40.Grid

namespace Batch9400
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.OSFFTSincNarrow Psi094.Direct Psi094.Shard
set_option maxHeartbeats 3200000
set_option autoImplicit false

structure Sample where
  x : ℕ
  neg : Bool
  start : ℕ
  points : List CN48

abbrev Mark := ℕ × Bool
def signed (p : Mark) : Prop :=
  if p.2 then Zeta.hardyZ ((p.1:ℝ) / ((2^20:ℕ):ℝ)) < 0
  else 0 < Zeta.hardyZ ((p.1:ℝ) / ((2^20:ℕ):ℝ))

def marks (xs : List Sample) : List Mark := xs.map (fun p => (p.x,p.neg))
def scans (xs : List Sample) := xs.map (fun p => (p.start,p.points))

def test (sharp : Bool) (wa : SincWindowAnchor) (p : Sample) : Bool :=
  if sharp then Psi094.RS.TightWindow.endpoint wa p.x p.start p.points p.neg
  else Psi094.RS.Window.endpoint wa p.x p.start p.points p.neg

theorem signs {sharp : Bool} {wa : SincWindowAnchor} {xs : List Sample}
    (hw : wa.Valid) (hd : wa.den = 2^20)
    (ht : xs.all (test sharp wa) = true)
    (hg : ∀ st ∈ scans xs, Poly.Grid wa st.1 st.2) :
    ∀ p ∈ marks xs, signed p := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  have g : Poly.Grid wa x.start x.points :=
    hg (x.start,x.points) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have v := List.all_eq_true.mp ht x hx
  cases sharp
  · have h := Psi094.RS.Window.endpoint_sound hw g (neg:=x.neg) (x:=x.x) v
    rw [hd] at h
    exact h
  · have h := Psi094.RS.TightWindow.endpoint_sound hw g (neg:=x.neg) (x:=x.x) v
    rw [hd] at h
    exact h

theorem append {a b : List Mark} (x : ∀ p ∈ a, signed p) (y : ∀ p ∈ b, signed p) :
    ∀ p ∈ a ++ b, signed p :=
  fun p hp => (List.mem_append.mp hp).elim (x p) (y p)

def hasPair (xs : List Mark) (p : ℕ × ℕ) : Bool :=
  Nat.blt 0 p.1 && Nat.blt p.1 p.2 &&
    ((xs.contains (p.1,true) && xs.contains (p.2,false)) ||
     (xs.contains (p.1,false) && xs.contains (p.2,true)))

theorem roots {xs : List Mark} {rs : Data} (hx : ∀ z ∈ xs, signed z)
    (hc : rs.all (hasPair xs) = true) : ∀ p ∈ rs, Psi094.EM.HasRoot p := by
  intro p hp
  have h := List.all_eq_true.mp hc p hp
  simp only [hasPair, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq,
    List.contains_iff_mem] at h
  let a := (p.1:ℝ)/((2^20:ℕ):ℝ)
  let b := (p.2:ℝ)/((2^20:ℕ):ℝ)
  have apos : 0 < a := div_pos (by exact_mod_cast h.1.1) (by positivity)
  have le : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast h.1.2.le) (by positivity)
  have hs : Zeta.hardyZ a * Zeta.hardyZ b < 0 := by
    rcases h.2 with hl|hr
    · exact mul_neg_of_neg_of_pos (hx _ hl.1) (hx _ hl.2)
    · exact mul_neg_of_pos_of_neg (hx _ hr.1) (hx _ hr.2)
  have c : ContinuousOn Zeta.hardyZ (Set.Icc a b) :=
    continuousOn_hardyZ.mono fun x h => apos.le.trans h.1
  obtain ⟨t,ht,hz⟩ : ∃ t ∈ Set.Icc a b, Zeta.hardyZ t = 0 := by
    rcases mul_neg_iff.mp hs with ⟨hp,hn⟩ | ⟨hn,hp⟩
    · exact intermediate_value_Icc' le c ⟨hn.le,hp.le⟩
    · exact intermediate_value_Icc le c ⟨hn.le,hp.le⟩
  have ne := ne_of_lt hs
  have ht' : t ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne ht.1 (fun he => left_ne_zero_of_mul ne (he ▸ hz)),
     lt_of_le_of_ne ht.2 (fun he => right_ne_zero_of_mul ne (he ▸ hz))⟩
  exact ⟨t,ht',(hardyZ_eq_zero_iff_riemannZeta (apos.le.trans ht.1)).mp hz⟩

#print axioms signs
#print axioms roots
end Batch9400
