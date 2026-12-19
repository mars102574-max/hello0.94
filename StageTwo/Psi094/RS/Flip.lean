import Psi094.RS.Digits

/-! Branch selection in integer arithmetic, including an input
rounded onto or across the midpoint. Only the odd jet changes sign. -/
namespace Psi094.RS.Horner
open Poly
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 65536

def xCoord (m : ℕ) : ℤ :=
  let u := min m S
  if 2*u ≤ S then 4*(u:ℤ)-S else 3*(S:ℤ)-4*u

def zero (m : ℕ) : ℤ := run (xCoord m) c0

def oddJet (m : ℕ) : ℤ :=
  let y := run (xCoord m) c3
  if 2*min m S ≤ S then y else -y

noncomputable section

def chart (p : ℝ) := 1-|4*p-2|
def flip (p v : ℝ) := if 2*p ≤ 1 then v else -v
def input (m : ℕ) := (↑(min m S):ℝ) / S

theorem chart_bound {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : |chart p| ≤ 1 := by
  have h : |4*p-2| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  unfold chart
  exact abs_le.mpr ⟨by linarith,by linarith [abs_nonneg (4*p-2)]⟩

theorem clip {m : ℕ} {p : ℝ} (h1 : p ≤ 1) (h : |(m:ℝ)/S-p| ≤ 1/2^48) :
    |input m-p| ≤ 1/2^48 := by
  unfold input
  rcases le_total m S with h'|h'
  · rwa [min_eq_left h']
  have h'' : (1:ℝ) ≤ (m:ℝ)/S := (le_div_iff₀ (by norm_num [S])).mpr
    (by rw [one_mul];exact_mod_cast h')
  rw [min_eq_right h',div_self (by norm_num [S]),abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith only [h'',(abs_le.mp h).2]

theorem bounds (m : ℕ) : |chart (input m)| ≤ 1 := by
  apply chart_bound
  · unfold input; positivity
  unfold input
  rw [div_le_iff₀ (by norm_num [S]),one_mul]
  exact_mod_cast min_le_right m S

theorem choose (m : ℕ) : 2 * input m ≤ 1 ↔ 2*min m S ≤ S := by
  unfold input
  rw [← mul_div_assoc,div_le_iff₀ (by norm_num [S]),one_mul]
  exact_mod_cast (Iff.rfl : 2*min m S ≤ S ↔ 2*min m S ≤ S)

theorem exact_x (m : ℕ) : (xCoord m:ℝ)/S = chart (input m) := by
  unfold chart xCoord
  dsimp only
  by_cases h : 2*min m S ≤ S
  · simp only [h, ↓reduceIte]
    rw [abs_of_nonpos (by linarith only [(choose m).mpr h])]
    push_cast
    unfold input
    norm_num [S]
    ring
  · simp only [h, ↓reduceIte]
    rw [abs_of_pos (by linarith only [mt (choose m).mp h])]
    push_cast
    unfold input
    norm_num [S]
    ring

theorem exact_y (m : ℕ) : (oddJet m:ℝ)/D = flip (input m) ((run (xCoord m) c3:ℝ)/D) := by
  by_cases h : 2*min m S ≤ S
  · simp [oddJet,flip,h,(choose m).mpr h]
  · simp [oddJet,flip,h,mt (choose m).mp h,neg_div]

theorem close {p v : ℝ} (h : |v-p| ≤ 1/2^48) :
    |chart v - chart p| ≤ 4/2^48 := by
  rw [chart,chart,sub_sub_sub_cancel_left]
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  rw [show 4*p-2-(4*v-2) = 4*(p-v) by ring,abs_mul,abs_sub_comm]
  norm_num
  linarith

theorem estimates {m : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (h : |(m:ℝ)/S-p| ≤ 1/2^48) :
    |(zero m:ℝ)/D-val (chart p) p0| ≤ 4/10^13 ∧
    |(oddJet m:ℝ)/D-flip p (val (chart p) p3)| ≤ 14/10^13 := by
  have hx := bounds m
  rw [← exact_x] at hx
  have hv := clip h1 h
  have he := close hv
  rw [← exact_x] at he
  have hz := chart_bound h0 h1
  refine ⟨bound0 hx hz he,?_⟩
  rw [exact_y]
  have hb := abs_le.mp (bound3 hx hz he)
  have ht := abs_le.mp hv
  unfold flip
  split <;> rename_i hl <;> split <;> rename_i hu
  · exact (abs_le.mpr hb).trans (by norm_num)
  · have hs := abs_le.mp (edge hz (by
      rw [chart,abs_of_pos (by linarith only [hu])]
      linarith only [hl,ht.1]))
    rw [abs_le];constructor <;> linarith only [hb.1,hb.2,hs.1,hs.2]
  · have hs := abs_le.mp (edge hz (by
      rw [chart,abs_of_nonpos (by linarith only [hu])]
      linarith only [hl,ht.2]))
    rw [abs_le];constructor <;> linarith only [hb.1,hb.2,hs.1,hs.2]
  · rw [abs_le];constructor <;> linarith only [hb.1,hb.2]

#print axioms exact_x
#print axioms estimates
end
end Psi094.RS.Horner
