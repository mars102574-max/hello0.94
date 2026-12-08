import Buthe.StageOne.LogEnclosure
import Buthe.StageOne.PrimePowers

namespace Buthe.StageOne
open Buthe.StageTwo PsiSlice

def natural (n : Nat) : PosRat := ⟨n,1,by decide⟩
@[simp] theorem rat_natural (n : Nat) : rat (natural n) = (n:Rat) := by
  have h := rat_spec (natural n)
  change rat (natural n) * 1 = (n:Rat) at h
  simpa only [Rat.mul_one] using h

private def logTwo : EnclosedReal := LogSeries.value ⟨1,3,by decide⟩ (PosRat.le_refl _)

/-- Natural log on positive integers by its convergent real series:
    k log 2 + 2 atanh((p-2^k)/(p+2^k)), k=floor(log₂ p). -/
def naturalLog (p : Nat) : EnclosedReal :=
  if hp : 0 < p then
    let b := 2^p.log2
    let z : PosRat := ⟨p-b,p+b,Nat.add_pos_left hp _⟩
    have small : z ≤ (⟨1,3,by decide⟩ : PosRat) := by
      have l := Nat.log2_self_le (Nat.ne_of_gt hp)
      have r := Nat.lt_log2_self (n := p)
      rw [Nat.pow_succ] at r
      change (p-2^p.log2)*3 ≤ 1*(p+2^p.log2)
      omega
    (EnclosedReal.scale (natural p.log2) logTwo).add (LogSeries.value z small)
  else ExpSeries.embed PosRat.zero

theorem encloses_add {x y : EnclosedReal} {a b : Interval} (hx : Encloses a x) (hy : Encloses b y) :
    Encloses (a.add b) (x.add y) := by
  intro i
  obtain ⟨al,au⟩ := hx i
  obtain ⟨bl,bu⟩ := hy i
  change (↑(a.lo+b.lo) : Rat) ≤ rat ((x.ball i).upper.add (y.ball i).upper) * scaleQ ∧
    rat ((x.ball i).lower.add (y.ball i).lower)*scaleQ ≤ ↑(a.hi+b.hi)
  simp only [Rat.intCast_add,rat_add,Rat.add_mul]
  constructor <;> grind only

theorem encloses_nat_scale {x : EnclosedReal} {a : Interval} (hx : Encloses a x) (k : Nat) :
    Encloses (a.scale k 1) (EnclosedReal.scale (natural k) x) := by
  intro i
  obtain ⟨hl,hu⟩ := hx i
  have l := Rat.mul_le_mul_of_nonneg_right hl (Rat.natCast_nonneg (a := k))
  have u := Rat.mul_le_mul_of_nonneg_right hu (Rat.natCast_nonneg (a := k))
  change ((a.lo * (k:Int) / 1:Int):Rat) ≤ rat ((natural k).mul (x.ball i).upper)*scaleQ ∧
    rat ((natural k).mul (x.ball i).lower)*scaleQ ≤ ((-((-a.hi * (k:Int))/1):Int):Rat)
  simp only [Int.ediv_one, Int.neg_mul,Int.neg_neg,Rat.intCast_mul,Rat.intCast_natCast,rat_mul,rat_natural]
  constructor <;> grind only

theorem logNat_encloses {p : Nat} (hp : 0 < p) : Encloses (logNat p) (naturalLog p) := by
  rw [naturalLog,dite_eq_left hp]
  apply encloses_add
  · exact encloses_nat_scale (reduced_enclosure 1 3 (by decide) (by decide)) _
  · have l := Nat.log2_self_le (Nat.ne_of_gt hp)
    have r := Nat.lt_log2_self (n := p)
    rw [Nat.pow_succ] at r
    exact reduced_enclosure _ _ (Nat.add_pos_left hp _) (by omega)

/-- The summand is specified by prime powers, independently of the frozen executable. -/
def PrimePowerOf (n p : Nat) := IsPrime p ∧ ∃ k : Nat, n = p^(k+1)

noncomputable def vonMangoldt (n : Nat) : EnclosedReal := by
  classical
  exact if h : ∃ p, PrimePowerOf n p then naturalLog h.choose else ExpSeries.embed PosRat.zero

private theorem mangoldt_add (n : Nat) {iv : Interval} {s : EnclosedReal} (h : Encloses iv s) :
    Encloses (if PsiSlice.primePowerBase n == 0 then iv else iv.add (logNat (PsiSlice.primePowerBase n)))
      (s.add (vonMangoldt n)) := by
  classical
  by_cases existsBase : ∃ p, PrimePowerOf n p
  · rw [vonMangoldt,dite_eq_left existsBase]
    have spec := existsBase.choose_spec
    have hp := spec.1.1
    have e := (primePowerBase_iff (n := n) (p := existsBase.choose) (by omega)).mpr spec
    rw [e,ite_eq_right (by simp; omega)]
    exact encloses_add h (logNat_encloses (by omega))
  · rw [vonMangoldt,dite_eq_right existsBase]
    have z : PsiSlice.primePowerBase n = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      exact existsBase ⟨_,(primePowerBase_iff pos).mp rfl⟩
    rw [z]
    simp only [beq_self_eq_true,ite_true]
    intro i
    obtain ⟨hl,hu⟩ := h i
    change _ ≤ rat ((s.ball i).upper.add PosRat.zero)*scaleQ ∧ rat ((s.ball i).lower.add PosRat.zero)*scaleQ ≤ _
    simpa only [rat_add,show rat PosRat.zero = 0 from (by decide +kernel),Rat.add_zero] using And.intro hl hu

/-- Sum of the von Mangoldt function at all positive integers through n. -/
noncomputable def psiNat : Nat → EnclosedReal
  | 0 => ExpSeries.embed PosRat.zero
  | n+1 => (psiNat n).add (vonMangoldt (n+1))

theorem prefix_encloses_psi (n : Nat) : Encloses (prefixSum n) (psiNat n) := by
  induction n with
  | zero =>
    intro i
    change ((0:Rat) ≤ rat PosRat.zero*scaleQ ∧ rat PosRat.zero*scaleQ ≤ 0)
    decide +kernel
  | succ n ih => exact mangoldt_add _ ih

end Buthe.StageOne
