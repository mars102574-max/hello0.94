import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Small rational polynomials. The checker uses only coefficient lists,
constructive arithmetic and a sum of absolute values. No numerical
evaluator is trusted. Coefficients start at the constant term. -/
namespace Psi094.RS
abbrev Poly := List ℚ
namespace Poly
set_option autoImplicit false
set_option maxHeartbeats 900000

def plus : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p,b::q => (a+b)::plus p q

def scale (c : ℚ) : Poly → Poly
  | [] => []
  | a::p => (c*a)::scale c p

def mul : Poly → Poly → Poly
  | [],_ => []
  | a::p,q => plus (scale a q) (0::mul p q)

def sub (p q : Poly) := plus p (scale (-1) q)

def compose : Poly → Poly → Poly
  | [],_ => []
  | a::p,q => plus [a] (mul q (compose p q))

def radius : Poly → ℚ
  | [] => 0
  | a::p => |a| + radius p

noncomputable def val (z : ℝ) : Poly → ℝ
  | [] => 0
  | a::p => a + z*val z p

variable (z : ℝ) (c : ℚ) (p q : Poly)

@[simp] theorem val_num : val z [c] = (c:ℝ) := by simp [val]
@[simp] theorem val_x : val z [0,1] = z := by simp [val]

@[simp] theorem val_plus : val z (plus p q) = val z p + val z q := by
  induction p generalizing q with
  | nil => simp [val,plus]
  | cons a p ih =>
    cases q with
    | nil => simp [val,plus]
    | cons b q => rw [plus,val,ih,Rat.cast_add,val,val];ring

@[simp] theorem val_scale : val z (scale c p) = c * val z p := by
  induction p with
  | nil => simp [scale,val]
  | cons a p ih => rw [scale,val,ih,val,Rat.cast_mul];ring

@[simp] theorem val_sub : val z (sub p q) = val z p - val z q := by
  simp [sub,sub_eq_add_neg]

@[simp] theorem val_mul : val z (mul p q) = val z p * val z q := by
  induction p with
  | nil => simp [mul,val]
  | cons a p ih => rw [mul,val_plus,val_scale,val,val,ih,Rat.cast_zero];ring

@[simp] theorem val_compose : val z (compose p q) = val (val z q) p := by
  induction p with
  | nil => simp [compose,val]
  | cons a p ih => rw [compose,val_plus,val_num,val_mul,ih,val]

theorem bound (h : |z| ≤ 1) : |val z p| ≤ (radius p:ℝ) := by
  induction p with
  | nil => simp [val,radius]
  | cons a p ih =>
    rw [val,radius,Rat.cast_add,Rat.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans ((one_mul _).le.trans ih)

theorem certain {r : ℚ} (hp : radius p ≤ r) (hz : |z| ≤ 1) :
    |val z p| ≤ (r:ℝ) := (bound z p hz).trans (by exact_mod_cast hp)

def quadrant (p : Poly) (s : ℚ) := radius (compose p [s,1/4])
def four (p : Poly) (r : ℚ) : Prop :=
  quadrant p (-3/4) ≤ r ∧ quadrant p (-1/4) ≤ r ∧
    quadrant p (1/4) ≤ r ∧ quadrant p (3/4) ≤ r

theorem quadrant_bound {r s : ℚ} (hp : quadrant p s ≤ r) (ha : |4*(z-s)| ≤ 1) :
    |val z p| ≤ (r:ℝ) := by
  have ht := certain (4*(z-s)) _ hp ha
  rw [val_compose,show val (4*(z-s)) [s,1/4] = z by simp [val];ring] at ht
  exact ht

theorem four_bound {r : ℚ} (h : four p r) (hz : |z| ≤ 1) : |val z p| ≤ (r:ℝ) := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  rw [abs_le] at hz
  by_cases h : z ≤ -1/2
  · apply quadrant_bound z p h1;rw [abs_le];push_cast;constructor <;> linarith
  by_cases h' : z ≤ 0
  · apply quadrant_bound z p h2;rw [abs_le];push_cast;constructor <;> linarith
  by_cases h'' : z ≤ 1/2
  · apply quadrant_bound z p h3;rw [abs_le];push_cast;constructor <;> linarith
  apply quadrant_bound z p h4;rw [abs_le];push_cast;constructor <;> linarith

#print axioms certain
#print axioms four_bound
end Poly
end Psi094.RS
