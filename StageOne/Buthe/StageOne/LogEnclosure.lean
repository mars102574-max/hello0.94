import Buthe.StageOne.RationalBounds
import Buthe.StageTwo.WeightedCauchy
import Buthe.StageTwo.Exponential

namespace Buthe.StageOne
open Buthe.StageTwo PsiSlice

/-- A closed Q48 enclosure of a real named by nested rational intervals.
    Separated endpoints at any precision would contradict one of the inequalities. -/
def Encloses (iv : Interval) (x : EnclosedReal) : Prop :=
  ∀ i, (iv.lo : Rat) ≤ rat (x.ball i).upper * scaleQ ∧
    rat (x.ball i).lower * scaleQ ≤ (iv.hi : Rat)

private theorem scale_pos : 0 < scaleQ := by decide +kernel
theorem nonnegScale : 0 ≤ scaleQ := Rat.le_of_lt scale_pos

local macro "leafPolynomial" : term => return Lean.mkIdent <| .str (.str (.num `_private.Psi_Slice_Test_01 0) "PsiSlice") "logPoly"

private def poly (w : Rat) : Nat → Rat
  | 0 => 1/11
  | j+1 => poly w j*w + 1/((9-2*(j:Int):Int):Rat)

private theorem poly_sound (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) (j : Nat) (hj : j ≤ 5) :
    ContainsQ (leafPolynomial a b j) (poly ((a:Rat)/b) j) := by
  induction j with
  | zero => exact contains_ratio 1 11 (by decide)
  | succ j ih =>
    have h := contains_add (contains_scale (ih (by omega)) a b ha hb)
      (contains_ratio 1 (9-2*(j:Int)) (by omega))
    change ContainsQ (((leafPolynomial a b j).scale a b).add (Interval.ratio 1 (9-2*(j:Int)))) (_ * ((a:Rat)/b) + _)
    simpa only [Rat.div_def,Rat.mul_assoc,Rat.intCast_one] using h

private theorem eval_six (z : PosRat) :
    rat (LogSeries.approx z 6) = rat z * poly (rat z * rat z) 5 := by
  simp only [LogSeries.approx,Geometric.partialSum,LogSeries.term,rat_add,rat_mul,rat_pow,
    LogSeries.reciprocalOdd,poly]
  simp only [rat,PosRat.zero]
  grind (exp := 30) only

private theorem finite_poly (u v : Nat) (hv : 0 < v) :
    let z : PosRat := ⟨u,v,hv⟩
    ContainsQ ((leafPolynomial ((u:Int)*u) ((v:Int)*v) 5).scale (2*(u:Int)) (v:Int))
      (2 * rat (LogSeries.approx z 6)) := by
  intro z
  have vp : 0 < (v:Int) := by omega
  have q := poly_sound ((u:Int)*u) ((v:Int)*v)
    (Int.mul_nonneg (by omega) (by omega)) (Int.mul_pos vp vp) 5 (by decide)
  have h := contains_scale q (2*(u:Int)) v (by omega) vp
  have val : rat z = (u:Rat)/v := rfl
  rw [eval_six, val]
  have sq : (((u:Int)*u:Int):Rat) / (((v:Int)*v:Int):Rat) = ((u:Rat)/v)*((u:Rat)/v) := by
    simp only [Rat.intCast_mul, Rat.intCast_natCast,Rat.div_def,Rat.inv_mul_rev]
    grind
  rw [sq] at h
  apply Eq.mp (congrArg (ContainsQ _) _ ) h
  simp only [Rat.intCast_mul,Rat.intCast_natCast, Rat.div_def]
  grind only

theorem reduced_enclosure (u v : Nat) (hv : 0 < v) (small : 3*u ≤ v) :
    let z : PosRat := ⟨u,v,hv⟩
    let h : z ≤ (⟨1,3,by decide⟩ : PosRat) := by
      change u*3 ≤ 1*v
      omega
    Encloses (logReduced u v) (LogSeries.value z h) := by
  intro z h
  let limit := (LogSeries.majorant z h).limit
  let lower := LogSeries.approx z 6
  let err : PosRat := ⟨3,2*(13*3^13),by decide⟩
  have start := finite_poly u v hv
  have budget := (contains_ratio 3 (13*3^13) (by decide)).2
  intro i
  have left := rat_le (limit.cross_le 6 i)
  have right := rat_le (LogSeries.halfLog_upper z h i)
  change rat lower ≤ rat (limit.ball i).upper at left
  change rat (limit.ball i).lower ≤ rat (lower.add err) at right
  rw [rat_add] at right
  let p := (leafPolynomial ((u:Int)*u) ((v:Int)*v) 5).scale (2*(u:Int)) (v:Int)
  change ContainsQ p (2 * rat lower) at start
  obtain ⟨ls,us⟩ := start
  change (p.lo : Rat) ≤ rat ((limit.ball i).upper.add (limit.ball i).upper)*scaleQ ∧
    rat ((limit.ball i).lower.add (limit.ball i).lower)*scaleQ ≤
      ((p.hi + (Interval.ratio 3 (13*3^13)).hi : Int):Rat)
  rw [rat_add,rat_add,Rat.intCast_add]
  have lm := Rat.mul_le_mul_of_nonneg_right left nonnegScale
  have um := Rat.mul_le_mul_of_nonneg_right right nonnegScale
  have er : 2*rat err = (3:Rat)/((13*3^13:Int):Rat) := by decide +kernel
  have es := congrArg (· * scaleQ) er
  rw [Rat.add_mul] at um
  constructor <;> grind only

end Buthe.StageOne
