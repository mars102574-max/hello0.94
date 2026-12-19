import Psi094.RS.Horner

/-! Check that the executable coefficients encode the same
polynomials as the analytic estimates. -/
namespace Psi094.RS.Horner
open Poly
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000
set_option Elab.async false

def c0 : List ℤ := [
  500000000000000000000000,
  -250000000000000000000000,
  154212568767021228373869,
  -25702094794503538062312,
  1082718417783445013898,
  4575850203514076083901,
  -1948005631576230224931,
  540291147126251934957,
  -74054821675426247020,
  -9604996867864426179,
  7855490602513995727,
  -2477872562244699957,
  414925743004594204,
  -19094244050932236,
  -13707271687911575,
  5241544438319630,
  -1013904672005476,
  99391498167353,
  10062292667462,
  -6328712281800,
  1403679055297,
  -173289296178,
  1376560978,
  4768238347,
  -1251271707,
  177158755,
  -9515785,
  -2275470]

theorem eq0 : decode c0 = p0 := by decide +kernel

theorem bound0 {x : ℤ} (hx : |(x:ℝ)/S| ≤ 1) {z : ℝ} (hz : |z| ≤ 1)
    (he : |(x:ℝ)/S-z| ≤ 4/2^48) :
    |(run x c0:ℝ)/D - val z p0| ≤ 4/10^13 := by
  have hh := accurate hx hz he (p:=c0) (by decide) (eq0.symm ▸ size0)
  rwa [eq0] at hh
#print axioms bound0

def c3 : List ℤ := [
  -154212568767021228373872,
  25985242026802680333552,
  274551012210844565034060,
  -233760675789147626991720,
  113461140896512906340970,
  -24882420082943218998720,
  -4840918421403670794216,
  5655953233810076923440,
  -2453093836622252957430,
  547701980766064349280,
  -32765722791399716976,
  -29936681366398879800,
  14309416316612589900,
  -3406719697938399360,
  405517312522800240,
  49264984899893952,
  -36795133206385200,
  9601164738231480,
  -1382848583500440,
  12719423436720,
  50667300675222,
  -15195443609808,
  2444790819000,
  -148446246000,
  -39934498500]

theorem eq3 : decode c3 = p3 := by decide +kernel

theorem bound3 {x : ℤ} (hx : |(x:ℝ)/S| ≤ 1) {z : ℝ} (hz : |z| ≤ 1)
    (he : |(x:ℝ)/S-z| ≤ 4/2^48) :
    |(run x c3:ℝ)/D - val z p3| ≤ 4/10^13 := by
  have hh := accurate hx hz he (p:=c3) (by decide) (eq3.symm ▸ size3)
  rwa [eq3] at hh
#print axioms bound3

theorem center : |val 1 p3| ≤ 1/10^13 := by
  have he : ∀ p : Poly, val 1 p = (p.sum:ℝ) := by
    intro p
    induction p with
    | nil => simp [val]
    | cons a p ih => simp [val,ih]
  rw [he]
  have h : |p3.sum| ≤ 1/10^13 := by decide +kernel
  have hh : (↑|p3.sum|:ℝ) ≤ (↑(1/10^13:ℚ):ℝ) := Rat.cast_le.mpr h
  rw [Rat.cast_abs] at hh
  exact hh.trans (by norm_num [show (10:ℚ)^13 = 10000000000000 by decide])

theorem edge {z : ℝ} (hz : |z| ≤ 1) (he : 1-z ≤ 4/2^48) : |val z p3| ≤ 5/10^13 := by
  have hi := stable (z:=1) (by norm_num) hz size3
  rw [show p3.length = 25 by decide,abs_of_nonneg (sub_nonneg.mpr (abs_le.mp hz).2)] at hi
  have h := abs_sub_le (val z p3) (val 1 p3) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at h
  push_cast at hi
  linarith only [hi,he,h,center]

#print axioms edge
end Psi094.RS.Horner
