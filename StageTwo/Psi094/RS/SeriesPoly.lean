import Psi094.RS.Taylor
import Psi094.RS.Data

/-! The same polynomial operations describe the proposed equation
and the exact reals at every argument. -/
namespace Psi094.RS
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 65536

namespace Poly
def seriesAt (j : ℕ) (z : Poly) : ℕ → ℕ → Poly
  | _,0 => []
  | k,m+1 => plus [coeff j k] (mul z (seriesAt j z (k+1) m))

theorem val_seriesAt (t : ℝ) (j : ℕ) (z : Poly) (k m : ℕ) :
    val t (seriesAt j z k m) =
      ∑ i ∈ range m, (coeff j (k+i):ℝ) * (val t z)^i := by
  induction m generalizing k with
  | zero => simp [seriesAt,val]
  | succ m ih =>
    rw [seriesAt,val_plus,val_num,val_mul,ih,Finset.sum_range_succ',Finset.mul_sum]
    simp only [Nat.add_zero,pow_zero,mul_one]
    rw [add_comm]
    apply congrArg (· + (coeff j k:ℝ))
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [show k+1+i=k+(i+1) by omega,pow_succ]
    ring
end Poly

namespace Test
open Poly
def r : ℚ := 1570796326794896619/1000000000000000000
def ta : Poly := [1/2,-1/4]
def tb : Poly := [0,r]
def tw : Poly := mul ta tb
def tv : Poly := [r/2,-r/2]
def tg : ℚ := -r/2

def ser (j : ℕ) (p : Poly) := seriesAt j p 0 26
theorem value_ser (x : ℝ) (j : ℕ) (p : Poly) : val x (ser j p) = series j 26 (val x p) := by
  simp only [ser,val_seriesAt,Nat.zero_add,series]

def D (j : ℕ) := scale (r^j) (ser j tb)
def F (j : ℕ) := ser j tw

def A0 := mul ta (F 0)
def A1 := plus (scale (-1/4) (F 0)) (mul (mul ta tv) (F 1))
def A2 := plus (mul (plus (scale (-1/2) tv) (scale tg ta)) (F 1))
    (mul (mul ta (mul tv tv)) (F 2))
def A3 := plus (plus (scale ((-3/4)*tg) (F 1))
    (mul (plus (scale (-3/4) (mul tv tv)) (scale (3*tg) (mul ta tv))) (F 2)))
    (mul (mul ta (mul (mul tv tv) tv)) (F 3))

def E0 := sub A0 (mul (D 0) p0)
def E1 := sub A1 (plus (mul (D 0) p1) (mul (D 1) p0))
def E2 := sub A2 (plus (plus (mul (D 0) p2) (scale 2 (mul (D 1) p1))) (mul (D 2) p0))
def E3 := sub A3 (plus (plus (plus (mul (D 0) p3) (scale 3 (mul (D 1) p2)))
    (scale 3 (mul (D 2) p1))) (mul (D 3) p0))

#print axioms value_ser
end Test
end Psi094.RS

