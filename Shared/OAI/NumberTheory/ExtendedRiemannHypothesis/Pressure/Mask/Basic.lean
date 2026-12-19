module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.FinSup

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

structure Mask where
  Y : Type
  I : Type
  J : Y → Type
  [fintypeY : Fintype Y]
  [finiteI : Finite I]
  [finiteJ : ∀ y, Finite (J y)]
  [nonemptyI : Nonempty I]
  row : Y → Pair
  head : I → Pair
  side : ∀ y, J y → Pair
  head_lt : ∀ i y, (head i).b < (row y).b
  side_lt : ∀ y j, (side y j).b < (row y).b

attribute [instance] Mask.fintypeY Mask.finiteI Mask.finiteJ Mask.nonemptyI

namespace Mask

variable (M : Mask)

def sideFacet (y : M.Y) : Option (M.J y) → Pair :=
  fun i => i.elim (M.row y) (M.side y)

@[simp] lemma sideFacet_none (y : M.Y) :
    M.sideFacet y none = M.row y := rfl

@[simp] lemma sideFacet_some (y : M.Y) (j : M.J y) :
    M.sideFacet y (some j) = M.side y j := rfl

def headProfile : PL := finSup fun i => (M.head i).pl

def sideProfile (y : M.Y) : PL := finSup fun j => (M.sideFacet y j).pl

def clause : Option M.Y → PL :=
  fun i => i.elim M.headProfile M.sideProfile

@[simp] lemma clause_none : M.clause none = M.headProfile := rfl

@[simp] lemma clause_some (y : M.Y) :
    M.clause (some y) = M.sideProfile y := rfl

def profile : PL := finInf M.clause

lemma profile_le_head : M.profile ≤ M.headProfile :=
  finInf_le M.clause none

lemma profile_le_side (y : M.Y) : M.profile ≤ M.sideProfile y :=
  finInf_le M.clause (some y)

lemma head_le (i : M.I) : (M.head i).pl ≤ M.headProfile :=
  le_finSup (fun i => (M.head i).pl) i

lemma side_le (y : M.Y) (j : M.J y) :
    (M.side y j).pl ≤ M.sideProfile y :=
  le_finSup (fun j => (M.sideFacet y j).pl) (some j)

lemma row_le (y : M.Y) : (M.row y).pl ≤ M.sideProfile y :=
  le_finSup (fun j => (M.sideFacet y j).pl) none

lemma headProfile_lt (y : M.Y) :
    M.headProfile 0 < (M.row y).b := by
  rw [headProfile, PL.finSup_apply, finSup_lt_iff]
  intro i
  simpa using M.head_lt i y

@[simp] lemma sideProfile_zero (y : M.Y) :
    M.sideProfile y 0 = (M.row y).b := by
  apply le_antisymm
  · rw [sideProfile, PL.finSup_apply]
    apply finSup_le
    rintro (_ | j)
    · simp
    · simpa using (M.side_lt y j).le
  · simpa using M.row_le y 0

@[simp] lemma profile_zero :
    M.profile 0 = M.headProfile 0 := by
  apply le_antisymm (M.profile_le_head 0)
  rw [profile, PL.finInf_apply]
  apply le_finInf
  rintro (_ | y)
  · exact le_rfl
  · simpa using (M.headProfile_lt y).le

def dummyProfile : PL :=
  M.headProfile - M.profile + ∑ y, (M.sideProfile y - (M.row y).pl)

abbrev Tap := M.I ⊕ (Σ y : M.Y, M.J y)

def tapLoc : M.Tap → Pair :=
  Sum.elim M.head fun p => M.side p.1 p.2

abbrev shift (c : ℝ) : Mask :=
  { M with
    row y := M.row y + ⟨0, c⟩
    head i := M.head i + ⟨0, c⟩
    side y j := M.side y j + ⟨0, c⟩
    head_lt i y := by simpa using M.head_lt i y
    side_lt y j := by simpa using M.side_lt y j }

abbrev scale (r : ℝ) (hr : 0 < r) : Mask :=
  { M with
    row y := r • M.row y
    head i := r • M.head i
    side y j := r • M.side y j
    head_lt i y := by simpa using mul_lt_mul_of_pos_left (M.head_lt i y) hr
    side_lt y j := by simpa using mul_lt_mul_of_pos_left (M.side_lt y j) hr }

end Mask
end OAI.NumberTheory.ExtendedRiemannHypothesis
