import StageOneIntegerRoot
import Buthe.StageOne.RealBounds

namespace Buthe.StageOne
open Buthe.StageTwo PsiSlice

private def OneBound (m d : Rat) := d ≤ 0 ∨ 2500*d*d ≤ 2209*m

private theorem square_mono {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : a*a ≤ b*b := by
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab ha)
    (Rat.mul_le_mul_of_nonneg_left hab (Rat.le_trans ha hab))

private theorem one_mono {m a b : Rat} (ab : a ≤ b) (bd : OneBound m b) : OneBound m a := by
  by_cases az : a ≤ 0
  · exact Or.inl az
  · have pos := Rat.le_of_lt (Rat.not_le.mp az)
    rcases bd with bz | sq
    · exact Or.inl (Rat.le_trans ab bz)
    · have h := square_mono pos ab
      exact Or.inr (by grind only)

private theorem leaf_bound {n : Nat} {d : Int} (h : within n d = true) :
    OneBound (n:Rat) ((d:Rat) / scaleQ) := by
  rw [within, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  have s : scaleQ = 281474976710656 := by decide +kernel
  have clear := Rat.div_mul_cancel (a := (d:Rat)) (Rat.ne_of_gt (show 0 < scaleQ by decide +kernel))
  rcases h with neg | sq
  · have id := Rat.intCast_nonpos.mpr neg
    apply Or.inl
    apply Rat.le_of_mul_le_mul_right (c := scaleQ) _ (by decide +kernel)
    simpa only [Rat.zero_mul,clear] using id
  · apply Or.inr
    have large := Rat.intCast_le_intCast.mpr sq
    simp only [Rat.intCast_mul,Rat.intCast_natCast] at large
    change 2500*(d:Rat)*d ≤ 2209*(n:Rat)*scaleQ*scaleQ at large
    rw [s] at large clear ⊢
    let v : Rat := (d:Rat)/281474976710656
    change v*281474976710656 = (d:Rat) at clear
    rw [←clear] at large
    change 2500*v*v ≤ 2209*(n:Rat)
    grind only

/-- Shrink the right endpoint of a cell. If 0 ≤ v ≤ y ≤ r, then
    r(y-v)² ≤ y(r-v)², by factoring the difference as (r-y)(ry-v²). -/
private theorem right_shrink {r y v : Rat} (yr : y ≤ r) (yp : 0 ≤ y) (vp : 0 ≤ v)
    (rp : 0 < r) (endpt : OneBound r (r-v)) : OneBound y (y-v) := by
  by_cases small : y-v ≤ 0
  · exact Or.inl small
  · have vy : v ≤ y := by grind only
    rcases endpt with smallR | sq
    · exact Or.inl (by grind only)
    · have first := square_mono vp vy
      have second := Rat.mul_le_mul_of_nonneg_right yr yp
      have nonneg : 0 ≤ r*y-v*v := by grind only
      have xy : 0 ≤ r-y := by grind only
      have id := Rat.mul_nonneg xy nonneg
      have times := Rat.mul_le_mul_of_nonneg_left sq yp
      apply Or.inr
      apply Rat.le_of_mul_le_mul_right (c := r) _ rp
      grind only

private theorem radius {m d t : Rat} (h : OneBound m d) (mt : m ≤ t*t) (tp : 0 ≤ t) :
    d ≤ (47/50:Rat)*t := by
  have coeff : (0:Rat) < 47/50 := by decide +kernel
  have rt := Rat.mul_nonneg (Rat.le_of_lt coeff) tp
  rcases h with neg | sq
  · exact Rat.le_trans neg rt
  · apply Classical.byContradiction
    intro neg
    have gt := Rat.not_le.mp neg
    have dg : 0 < d := by grind only
    have strict := Rat.mul_lt_mul_of_pos_right gt dg
    have mul := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt gt) rt
    have id : (47/50:Rat)*(47/50)*2500 = 2209 := by decide +kernel
    have r2 : 2500*((47/50:Rat)*t)*((47/50)*t) = 2209*t*t := by
      calc _ = ((47/50:Rat)*(47/50)*2500)*t*t := by grind only
           _ = _ := by rw [id]
    grind only

/-- Büthe's low range for the exact real Chebyshev function. Real order,
    distance and the nonnegative square root are expressed as closed rational cuts. -/
theorem psi_bound_11_10000000 (x : EnclosedReal) (hx : AboveNat x 11) (hi : AtMostNat x 10000000) :
    absDiff (psi x) x ≤ mulPositive (47/50) (by decide +kernel) (sqrt x) := by
  let n := floor x
  let r := if n == 10000000 then n else n+1
  obtain ⟨nl,nh⟩ := integer_between hx hi
  have nlow : 11 ≤ n := nl
  have nhigh : n ≤ 10000000 := nh
  have upper : AtMostNat x r := by
    dsimp only [r]
    split
    · next eq => simpa only [beq_iff_eq.mp eq] using hi
    · exact upper_floor_succ x
  have nr : n ≤ r := by unfold r; split <;> omega
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (Hello094.StageOneResult.integerEndpoints.2 n (by omega) nhigh)
  have leftQ := leaf_bound left
  have rightQ := leaf_bound right
  let iv := prefixSum n
  change OneBound (n:Rat) (↑(iv.hi-(n:Int)*unit)/scaleQ) at leftQ
  change OneBound (r:Rat) (↑((r:Int)*unit-iv.lo)/scaleQ) at rightQ
  simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast] at leftQ rightQ
  have Spos : (0:Rat) < scaleQ := by decide +kernel
  have snz := Rat.ne_of_gt Spos
  intro q hq
  let t : Rat := q/(47/50)
  obtain ⟨tp,tsq⟩ := hq
  change 0 ≤ t at tp
  change ∀ i, rat (x.ball i).lower ≤ t*t at tsq
  have exactR : (47/50:Rat)*t = q := by
    rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by decide +kernel)
  have qp : 0 ≤ q := exactR ▸ Rat.mul_nonneg (show (0:Rat) ≤ 47/50 by decide +kernel) tp
  refine ⟨qp,fun i j => ?_⟩
  let a := rat ((psi x).ball i).lower
  let v := rat ((psi x).ball j).upper
  let y := rat (x.ball i).lower
  have au := (prefix_encloses_psi n i).2
  have vl := (prefix_encloses_psi n j).1
  change a*scaleQ ≤ (iv.hi:Rat) at au
  change (iv.lo:Rat) ≤ v*scaleQ at vl
  have la : a-(n:Rat) ≤ ((iv.hi:Rat)-(n:Rat)*scaleQ)/scaleQ := by
    apply Rat.le_of_mul_le_mul_right (c := scaleQ) _ Spos
    rw [Rat.div_mul_cancel snz]; grind only
  have lv : (r:Rat)-v ≤ ((r:Rat)*scaleQ-(iv.lo:Rat))/scaleQ := by
    apply Rat.le_of_mul_le_mul_right (c := scaleQ) _ Spos
    rw [Rat.div_mul_cancel snz]; grind only
  have floorLeft := (floor_spec x).1 j
  have nsq := compare_bounds x (floor_spec x).1 tsq
  have leftOK := radius (one_mono la leftQ) nsq tp
  have rightOK := radius (right_shrink (upper i) (rat_nonneg _) (rat_nonneg _) rp (one_mono lv rightQ)) (tsq i) tp
  change a-rat (x.ball j).upper ≤ q ∧ y-v ≤ q
  change (n:Rat) ≤ _ at floorLeft
  change y-v ≤ _ at rightOK
  rw [exactR] at leftOK rightOK
  exact ⟨by grind only,rightOK⟩

end Buthe.StageOne
