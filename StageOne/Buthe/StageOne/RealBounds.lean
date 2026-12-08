import Buthe.StageOne.Chebyshev

namespace Buthe.StageOne
open Buthe.StageTwo

/-- Rational upper bounds of an exact real. Inclusion is reversed in the real order. -/
structure UpperValue where
  boundedBy : Rat → Prop

instance : LE UpperValue := ⟨fun a b => ∀ q, b.boundedBy q → a.boundedBy q⟩

/-- The closed upper cut of the nonnegative square root. -/
def sqrt (x : EnclosedReal) : UpperValue :=
  ⟨fun q => 0 ≤ q ∧ ∀ i, rat (x.ball i).lower ≤ q*q⟩

/-- Multiplication of an upper cut by a strictly positive rational. -/
def mulPositive (c : Rat) (_ : 0 < c) (x : UpperValue) : UpperValue :=
  ⟨fun r => x.boundedBy (r/c)⟩

/-- Upper bounds of the absolute difference of two nonnegative reals.
    Every lower approximation of either operand is compared with every upper
    approximation of the other, so this includes equality and exact endpoints. -/
def absDiff (x y : EnclosedReal) : UpperValue :=
  ⟨fun q => 0 ≤ q ∧ ∀ i j,
    rat (x.ball i).lower - rat (y.ball j).upper ≤ q ∧
    rat (y.ball i).lower - rat (x.ball j).upper ≤ q⟩

def BelowNat (n : Nat) (x : EnclosedReal) := ∀ i, (n:Rat) ≤ rat (x.ball i).upper
def AtMostNat (x : EnclosedReal) (n : Nat) := ∀ i, rat (x.ball i).lower ≤ (n:Rat)
def AboveNat (x : EnclosedReal) (n : Nat) := ∃ i, (n:Rat) < rat (x.ball i).lower

private noncomputable def greatest (P : Nat → Prop) : Nat → Nat := by
  classical
  exact fun cap => Nat.rec 0 (fun k prev => if P (k+1) then k+1 else prev) cap

private theorem greatest_ok {P : Nat → Prop} (zero : P 0) (cap : Nat) :
    P (greatest P cap) ∧ greatest P cap ≤ cap ∧ ∀ n, n ≤ cap → P n → n ≤ greatest P cap := by
  induction cap with
  | zero => exact ⟨zero,Nat.le_refl _, fun n hn _ => hn⟩
  | succ k ih =>
    classical
    change (P (if P (k+1) then k+1 else greatest P k)) ∧ _
    by_cases h : P (k+1)
    · change P _ ∧ (if P (k+1) then k+1 else greatest P k) ≤ _ ∧
        ∀ n, n ≤ k+1 → P n → n ≤ (if P (k+1) then k+1 else greatest P k)
      simp only [h,ite_true]
      exact ⟨True.intro,Nat.le_refl _,fun n hn _ => hn⟩
    · change P _ ∧ (if P (k+1) then k+1 else greatest P k) ≤ _ ∧
        ∀ n, n ≤ k+1 → P n → n ≤ (if P (k+1) then k+1 else greatest P k)
      simp only [h,ite_false]
      refine ⟨ih.1,Nat.le_succ_of_le ih.2.1,fun n hn pn => ih.2.2 n ?_ pn⟩
      by_cases e : n = k+1
      · exact False.elim (h (e ▸ pn))
      · omega

noncomputable def floor (x : EnclosedReal) : Nat :=
  greatest (fun n => BelowNat n x) (rat (x.ball 0).upper).floor.toNat

theorem floor_spec (x : EnclosedReal) :
    BelowNat (floor x) x ∧ ∀ n, BelowNat n x → n ≤ floor x := by
  have z : BelowNat 0 x := fun i => rat_nonneg _
  have h := greatest_ok (P := fun n => BelowNat n x) z (rat (x.ball 0).upper).floor.toNat
  refine ⟨h.1,fun n hn => h.2.2 n ?_ hn⟩
  have e := (Rat.le_floor_iff (x := (n:Int))).mpr (show ((n:Int):Rat) ≤ _ from hn 0)
  omega

/-- Standard Chebyshev function on nonnegative reals, right-continuous at integers. -/
noncomputable def psi (x : EnclosedReal) := psiNat (floor x)

theorem upper_floor_succ (x : EnclosedReal) : AtMostNat x (floor x+1) := by
  classical
  have no : ¬ BelowNat (floor x+1) x := by
    intro h
    have := (floor_spec x).2 _ h
    omega
  obtain ⟨i,hi⟩ := Classical.not_forall.mp no
  intro j
  exact Rat.le_trans (rat_le (x.cross_le j i)) (Rat.le_of_lt (Rat.not_le.mp hi))

theorem integer_between {x : EnclosedReal} {a n : Nat} (ha : AboveNat x a) (hn : AtMostNat x n) :
    a ≤ floor x ∧ floor x ≤ n := by
  obtain ⟨k,hk⟩ := ha
  constructor
  · apply (floor_spec x).2
    intro i
    exact Rat.le_trans (Rat.le_of_lt hk) (rat_le (x.cross_le k i))
  · apply Nat.le_of_not_gt
    intro h
    have ord : n+1 ≤ floor x := by omega
    have sep : (1:Rat) ≤ (floor x:Rat) - n := by
      have hh := Rat.natCast_le_natCast.mpr ord
      simp only [Rat.natCast_add,Rat.natCast_ofNat] at hh
      grind only
    obtain ⟨i,hi⟩ := x.tight 2 (by decide)
    have q := rat_le hi
    rw [rat_add] at q
    have u := (floor_spec x).1 i
    have l := hn i
    have half : rat ⟨1,2,by decide⟩ = (1:Rat)/2 := rfl
    rw [half] at q
    grind only

/-- If a rational is below every upper approximation of x, it is at most any
    rational above every lower approximation. This uses arbitrary precision. -/
theorem compare_bounds (x : EnclosedReal) {a b : Rat}
    (ha : ∀ i, a ≤ rat (x.ball i).upper) (hb : ∀ i, rat (x.ball i).lower ≤ b) : a ≤ b := by
  apply Classical.byContradiction
  intro bad
  have pos := Rat.not_le.mp bad
  let d := a-b
  have dp : 0 < d := (Rat.lt_iff_sub_pos b a).mp pos
  let k := 2*d.den
  have kp : 0 < k := Nat.mul_pos (by decide) d.den_pos
  obtain ⟨i,small⟩ := x.tight k kp
  have width := rat_le small
  rw [rat_add] at width
  have l := hb i
  have u := ha i
  have eps := rat_spec (⟨1,k,kp⟩ : PosRat)
  change rat ⟨1,k,kp⟩ * (k:Rat) = 1 at eps
  have numpos : 0 < d.num := by
    have h := (Rat.lt_iff 0 d).mp dp
    change 0*(d.den:Int) < d.num*1 at h
    omega
  have one : (1:Rat) ≤ (d.num : Rat) := Rat.intCast_le_intCast.mpr (show (1:Int) ≤ d.num by omega)
  have denpos := Rat.natCast_pos.mpr d.den_pos
  have eq : d * (d.den:Rat) = (d.num:Rat) := by
    calc _ = ((d.num:Rat)/d.den)*d.den := by rw [←Rat.mkRat_eq_div, ←Rat.divInt_ofNat, Rat.num_divInt_den]
         _ = _ := Rat.div_mul_cancel (Rat.ne_of_gt denpos)
  have near : d ≤ rat ⟨1,k,kp⟩ := by dsimp [d]; grind only
  have mul := Rat.mul_le_mul_of_nonneg_right near (Rat.le_of_lt denpos)
  change rat ⟨1,k,kp⟩ * (↑(2*d.den):Rat) = 1 at eps
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at eps
  rw [eq] at mul
  grind only

end Buthe.StageOne
