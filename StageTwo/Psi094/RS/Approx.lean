import Psi094.RS.Numeric
import Psi094.RS.Radii

/-! Evaluate the entire correction at a dyadic approximation to the
fractional part. This step introduces no powers with real exponent. -/
namespace Psi094.RS.Horner
open Real Zeta.RiemannSiegel
set_option autoImplicit false
set_option maxHeartbeats 2600000

def top (ν m : ℕ) := root ν m + 2^49

noncomputable section

def upper (ν m : ℕ) := (top ν m:ℝ)/S

def total (ν m : ℕ) := scale ν m * y0 m + scale ν m ^ 3 * y1 m

def exact (ν : ℕ) (p : ℝ) := fac (ν+p) * correction p +
    fac (ν+p)^3 * correctionLinear p

variable {ν m : ℕ} {p : ℝ}

theorem radius (hν : 4 ≤ ν) (h0 : 0 ≤ p)
    (h : |(m:ℝ)/S-p| ≤ 1/2^48) :
    fac (ν+p) ≤ upper ν m ∧ upper ν m ≤ 1 := by
  obtain ⟨_,hu,he⟩ := scale_good hν h0 h
  rw [upper,top,Nat.cast_add,add_div,← scale]
  have hc : 4/10^15 ≤ (↑(2^49:ℕ):ℝ)/S ∧ (↑(2^49:ℕ):ℝ)/S ≤ 1/2 := by norm_num [S]
  exact ⟨by linarith only [hc.1,(abs_le.mp he).1],by linarith only [hu,hc.2]⟩

theorem total_good (hν : 4 ≤ ν) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (h : |(m:ℝ)/S-p| ≤ 1/2^48) : |total ν m - exact ν p| ≤ 4/10^13 := by
  obtain ⟨hs,hu,he⟩ := scale_good hν h0 h
  have hn : (4:ℝ) ≤ ν := by exact_mod_cast hν
  have hf := fac_bounds (show 4 ≤ (ν:ℝ)+p by linarith)
  have q : Near (1/2) 4000 (scale ν m) (fac (ν+p)) :=
    ⟨by rwa [abs_of_nonneg hs],by rw [abs_of_nonneg hf.1];exact hf.2,he.trans (by norm_num)⟩
  obtain ⟨h0',h1'⟩ := evaluate h0 h1 h
  have a := zero_size h0 h1
  have b := linear h0 h1
  have z : Near 3 500000 (y0 m) (correction p) := by
    have ha := (abs_sub_abs_le_abs_sub ..).trans h0'
    exact ⟨by linarith only [a,ha],by linarith only [a],h0'.trans (by norm_num)⟩
  have d : Near 1 400000 (y1 m) (correctionLinear p) := by
    have hb := (abs_sub_abs_le_abs_sub ..).trans h1'
    exact ⟨by linarith only [b,hb],by linarith only [b],h1'.trans (by norm_num)⟩
  exact ((q.mul z).add (q.cube.mul d)).gap.trans (by norm_num)

theorem fac_pow {T : ℝ} (ht : 0 < T) :
    fac (Real.sqrt T) = T^(-(1/4) : ℝ) := by
  rw [fac,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul ht.le,
    one_div,Real.rpow_neg ht.le]
  norm_num

theorem fac_sq {u : ℝ} (hu : 0 < u) : fac u ^ 2 = 1/u := by
  rw [fac,div_pow,one_pow,Real.sq_sqrt hu.le]

theorem as_full {T : ℝ} (ht : 0 < T) (hp : p = Real.sqrt T - ν) :
    exact ν p = T^(-(1/4):ℝ) * (correction p + correctionLinear p / Real.sqrt T) := by
  rw [exact,show (ν:ℝ)+p=Real.sqrt T by rw [hp];ring,pow_succ,fac_sq (Real.sqrt_pos.mpr ht),
    fac_pow ht]
  ring

#print axioms total_good
#print axioms radius
#print axioms as_full
end
end Psi094.RS.Horner

