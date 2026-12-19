import Psi094.RS.Approx

/-! One common integer denominator for the main sum at Q96 and the
full correction. All final comparisons are strict. -/
namespace Psi094.RS.Horner
set_option autoImplicit false
set_option maxHeartbeats 2600000

def base : ℕ := S^5*D*den
def unit : ℕ := S^4*D*den

def patch (ν m : ℕ) : ℤ :=
  let r := (root ν m:ℤ)
  (r * zero m * den * (S:ℤ)^2 - r^3 * num * oddJet m) * (S:ℤ)^2

def signed (ν : ℕ) (x : ℤ) : ℤ := if ν%2 = 0 then x else -x

def budget (ν m : ℕ) : ℕ := 63*10^41*(top ν m)^5 + 4*10^29*S^5

def reduced (ν m : ℕ) (a : ℤ) := a*unit - signed ν (patch ν m)
def margin (ν m e : ℕ) := e*unit + budget ν m

def accepts (ν m : ℕ) (a : ℤ) (e : ℕ) (neg : Bool) : Bool :=
  let x := reduced ν m a
  decide ((margin ν m e:ℤ) < (if neg then -x else x))

theorem pos : 0 < (base:ℝ) := by exact_mod_cast (by decide : 0 < base)

theorem unit_eq : (unit:ℝ)/(base:ℝ) = 1/(S:ℝ) := by
  norm_num [unit,base,S,D,den]

theorem patch_eq (ν m : ℕ) : (patch ν m:ℝ)/base = total ν m := by
  simp only [patch,total,scale,y0,y1,kr,base,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    Int.cast_sub,Nat.cast_mul,Nat.cast_pow]
  have hs : (S:ℝ) ≠ 0 := by norm_num [S]
  have hd : (D:ℝ) ≠ 0 := by norm_num [D]
  have hk : (den:ℝ) ≠ 0 := by norm_num [den]
  field_simp
  ring

theorem signed_eq (ν : ℕ) (x : ℤ) : (signed ν x:ℝ) = (-1:ℝ)^ν * x := by
  by_cases h : ν%2 = 0
  · simp [signed,h,(Nat.even_iff.mpr h).neg_one_pow]
  · have ho : Odd ν := Nat.odd_iff.mpr (by omega)
    simp [signed,h,ho.neg_one_pow]

theorem reduced_eq (ν m : ℕ) (a : ℤ) :
    (reduced ν m a:ℝ)/base = (a:ℝ)/S - (-1:ℝ)^ν * total ν m := by
  rw [reduced,Int.cast_sub,Int.cast_mul,Int.cast_natCast,signed_eq,sub_div,mul_div_assoc,
    mul_div_assoc,unit_eq,patch_eq]
  ring

theorem budget_eq (ν m : ℕ) :
    (budget ν m:ℝ)/base = 63/10 * upper ν m^5 + 4/10^13 := by
  unfold budget base upper
  push_cast
  norm_num [S,D,den]
  ring

theorem margin_eq (ν m e : ℕ) :
    (margin ν m e:ℝ)/base = (e:ℝ)/S + (63/10 * upper ν m^5 + 4/10^13) := by
  rw [margin,Nat.cast_add,Nat.cast_mul,add_div,mul_div_assoc,unit_eq,budget_eq]
  ring

theorem strict {ν m e : ℕ} {a : ℤ} {neg : Bool} {z : ℝ}
    (h : |z-(reduced ν m a:ℝ)/base| ≤ (margin ν m e:ℝ)/base)
    (hc : accepts ν m a e neg = true) : if neg then z < 0 else 0 < z := by
  have he := abs_le.mp h
  cases neg
  · simp only [accepts,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] at hc
    have hl : (margin ν m e:ℝ) < (reduced ν m a:ℝ) := by exact_mod_cast hc
    have hh := div_lt_div_of_pos_right hl pos
    simp only [Bool.false_eq_true,↓reduceIte]
    linarith only [hh,he.1]
  · simp only [accepts,↓reduceIte,decide_eq_true_eq] at hc
    have hl : (margin ν m e:ℝ) < -(reduced ν m a:ℝ) := by exact_mod_cast hc
    have hh := div_lt_div_of_pos_right hl pos
    rw [neg_div] at hh
    simp only [↓reduceIte]
    linarith only [hh,he.2]

#print axioms reduced_eq
#print axioms margin_eq
#print axioms strict
end Psi094.RS.Horner
