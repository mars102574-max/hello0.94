import Direct300.Kernel.HighSiegel

namespace Direct300.Kernel
open Psi094.Shard
open Buthe Buthe.Opt.OSFFTSincNarrow
set_option autoImplicit false
set_option maxHeartbeats 1000000

structure Hit where
  x : ℕ
  neg : Bool
  euler : Bool
  deriving Repr, Inhabited

def Hit.check (h : Hit) : Bool :=
  (if h.euler then em h.x else rs h.x) == some h.neg

theorem Hit.sound {h : Hit} (ok : h.check = true) : Fine.signed (h.x,h.neg) := by
  rw [Hit.check,beq_iff_eq] at ok
  split at ok
  · exact em_sound ok
  · exact rs_sound ok

structure Bracket where
  left : Hit
  right : Hit
  deriving Repr, Inhabited

def Bracket.row (p : Bracket) : ℕ × ℕ := (p.left.x,p.right.x)
def Bracket.valid (p : Bracket) : Bool :=
  0 < p.left.x && p.left.x < p.right.x && p.left.neg != p.right.neg

def Bracket.signs (p : Bracket) : Bool :=
  (p.left.euler && p.right.euler &&
    (High.paired p.left.x p.right.x p.left.neg p.right.neg ||
      Moments.paired p.left.x p.right.x p.left.neg p.right.neg)) ||
    (p.left.check && p.right.check)

theorem Bracket.signs_ok {p : Bracket} (ok : p.signs = true) :
    Fine.signed (p.left.x,p.left.neg) ∧ Fine.signed (p.right.x,p.right.neg) := by
  rcases Bool.or_eq_true_iff.mp ok with shared|direct
  · rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp shared).2 with high|regular
    · exact High.paired_ok high
    · exact Moments.paired_ok regular
  · have h := Bool.and_eq_true_iff.mp direct
    exact ⟨Hit.sound h.1,Hit.sound h.2⟩

def Bracket.check (p : Bracket) : Bool :=
  (p.right.x == p.left.x + 1) && p.valid && p.signs

theorem Bracket.root {p : Bracket} (v : p.valid = true)
    (l : Fine.signed (p.left.x,p.left.neg))
    (r : Fine.signed (p.right.x,p.right.neg)) : Fine.HasRoot p.row := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at v
  rcases v with ⟨⟨hp,ho⟩,hne⟩
  let a := (p.left.x:ℝ)/(unit:ℝ)
  let b := (p.right.x:ℝ)/(unit:ℝ)
  have apos : 0 < a := div_pos (by exact_mod_cast hp) (by positivity)
  have le : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast ho.le) (by positivity)
  have hs : Zeta.hardyZ a * Zeta.hardyZ b < 0 := by
    cases hl : p.left.neg <;> cases hr : p.right.neg <;>
      simp only [Fine.signed,hl,hr,Bool.false_eq_true,↓reduceIte] at l r hne
    · exact False.elim (hne rfl)
    · exact mul_neg_of_pos_of_neg l r
    · exact mul_neg_of_neg_of_pos l r
    · exact False.elim (hne rfl)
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

theorem Bracket.sound {p : Bracket} (ok : p.check = true) : Fine.HasRoot p.row := by
  simp only [check,Bool.and_eq_true] at ok
  have h := signs_ok ok.2
  exact root ok.1.2 h.1 h.2

def data (ps : List Bracket) := ps.map Bracket.row
def validRows (a b : ℕ) (ps : List Bracket) : Bool :=
  a ≤ b && inside (a*unit) (b*unit) (data ps) && ps.all Bracket.check

theorem rows_sound {a b : ℕ} {ps : List Bracket} (ok : validRows a b ps = true) :
    Fine.Sheet a b (data ps).length (span (data ps)) (data ps) := by
  simp only [validRows,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.1,ok.1.2,?_,rfl,rfl⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact Bracket.sound (List.all_eq_true.mp ok.2 q hq)

end Direct300.Kernel
