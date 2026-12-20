import Direct300.Kernel.Precise
import Buthe.StageTwo.BandPacket

namespace Direct300.Kernel.Centered
open Native Buthe.StageTwo.SharedBand
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 16384

abbrev Coeff := Buthe.StageTwo.SharedBand.Rect

def add (a b : Coeff) : Coeff := (a.1.add b.1,a.2.add b.2)
def mulReal (a : Coeff) (x : Fx) : Coeff :=
  (Fx.mulExact grid a.1 x,Fx.mulExact grid a.2 x)
def divide (a : Coeff) (k : ℕ) : Coeff := (a.1.divNat k,a.2.divNat k)

variable {a b : Coeff} {z w : ℂ} {v : Fx} {x : ℝ}

private theorem add_ok (ha : a.Contains grid z) (hb : b.Contains grid w) :
    (add a b).Contains grid (z+w) :=
  ⟨Fx.add_encloses ha.1 hb.1,Fx.add_encloses ha.2 hb.2⟩

private theorem mulReal_ok (ha : a.Contains grid z) (hx : v.Encloses grid x) :
    (mulReal a v).Contains grid (z*x) := by
  constructor
  · simpa [mulReal,Complex.mul_re] using Fx.mulExact_encloses grid_pos ha.1 hx
  · simpa [mulReal,Complex.mul_im] using Fx.mulExact_encloses grid_pos ha.2 hx

private theorem divide_ok {k : ℕ} (ha : a.Contains grid z) (hk : 0 < k) :
    (divide a k).Contains grid (z/k) := by
  rw [← Complex.ofReal_natCast,div_eq_mul_inv,← Complex.ofReal_inv]
  constructor
  · simpa only [divide,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,div_eq_mul_inv] using Fx.divNat_encloses grid_pos hk ha.1
  · simpa only [divide,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,div_eq_mul_inv] using Fx.divNat_encloses grid_pos hk ha.2

/-- Keep the value and slope at the midpoint separate from the quadratic remainder. -/
structure Expansion where
  value : Coeff
  slope : Coeff
  tail : Coeff

def Expansion.step (p : Expansion) (c : Coeff) (m t : Fx) (k : ℕ) : Expansion :=
  ⟨add c (divide (mulReal p.value m) k),
    divide (add p.value (mulReal p.slope m)) k,
    divide (add p.slope (mulReal p.tail t)) k⟩

def Expansion.Fits (p : Expansion) (m t : ℝ) (z : ℂ) : Prop :=
  ∃ u v r : ℂ, p.value.Contains grid u ∧ p.slope.Contains grid v ∧
    p.tail.Contains grid r ∧ z = u + (v + r * ((t-m:ℝ):ℂ)) * ((t-m:ℝ):ℂ)

private theorem Expansion.Fits.step {p : Expansion} {m : ℝ} {mid : Fx} {k : ℕ}
    (h : p.Fits m x z) (hc : a.Contains grid w)
    (hm : mid.Encloses grid m) (hx : v.Encloses grid x) (hk : 0 < k) :
    (p.step a mid v k).Fits m x (w + z * x / k) := by
  obtain ⟨u,d,r,hu,hd,hr,rfl⟩ := h
  refine ⟨_,_,_,add_ok hc (divide_ok (mulReal_ok hu hm) hk),
    divide_ok (add_ok hu (mulReal_ok hd hm)) hk,divide_ok (add_ok hd (mulReal_ok hr hx)) hk,?_⟩
  push_cast
  ring_nf

def horner (m t : Fx) : ℕ → List Coeff → Expansion
  | _, [] => let zero := (Fx.zero,Fx.zero); ⟨zero,zero,zero⟩
  | k, c::cs => (horner m t (k+1) cs).step c m t (k+1)

noncomputable def poly (f : ℕ → ℂ) (t : ℝ) : ℕ → ℕ → ℂ
  | _, 0 => 0
  | k, n+1 => f k + poly f t (k+1) n * t / ((k+1:ℕ):ℂ)

private theorem poly_sum (f : ℕ → ℂ) (t : ℝ) (k n : ℕ) :
    poly f t k n * (t:ℂ)^k / k.factorial =
      ∑ j ∈ Finset.range n, f (k+j) * (t:ℂ)^(k+j) / (k+j).factorial := by
  induction n generalizing k with
  | zero => simp [poly]
  | succ n ih =>
    rw [poly, Finset.sum_range_succ']
    have next : (∑ j ∈ Finset.range n, f (k+(j+1)) * (t:ℂ)^(k+(j+1)) /
        (k+(j+1)).factorial) = poly f t (k+1) n * (t:ℂ)^(k+1) / (k+1).factorial := by
      rw [ih (k+1)]
      exact Finset.sum_congr rfl fun j _ => by rw [show k+(j+1) = k+1+j by omega]
    rw [next,Nat.add_zero,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring_nf

private theorem horner_ok {mid : Fx} {m : ℝ}
    (hm : mid.Encloses grid m) (hx : v.Encloses grid x)
    (cs : List Coeff) (f : ℕ → ℂ) (k : ℕ)
    (hc : ∀ j < cs.length, (cs[j]!).Contains grid (f (k+j))) :
    (horner mid v k cs).Fits m x (poly f x k cs.length) := by
  induction cs generalizing k with
  | nil =>
    have hz : Buthe.StageTwo.SharedBand.Rect.Contains grid (Fx.zero,Fx.zero) 0 :=
      ⟨Fx.zero_encloses,Fx.zero_encloses⟩
    exact ⟨0,0,0,hz,hz,hz,by simp [poly]⟩
  | cons c cs ih =>
    have first := hc 0 (by simp)
    simp only [Nat.add_zero,List.getElem!_cons_zero] at first
    have tail := ih (k+1) (fun j hj => by
      simpa only [Nat.add_assoc,Nat.add_comm 1 j,List.getElem!_cons_succ] using
        hc (j+1) (by simpa using hj))
    rw [List.length_cons,poly,horner]
    exact Expansion.Fits.step tail first hm hx (Nat.succ_pos k)

def evaluate (t : Fx) (cs : List Coeff) : Coeff :=
  let m := { t with r := 0 }
  let d := t.sub m
  let p := horner m t 0 cs
  add p.value (mulReal (add p.slope (mulReal p.tail d)) d)

theorem evaluate_ok (hx : v.Encloses grid x) (cs : List Coeff) (f : ℕ → ℂ)
    (hc : ∀ j < cs.length, (cs[j]!).Contains grid (f (0+j))) :
    (evaluate v cs).Contains grid
      (∑ j ∈ Finset.range cs.length, f (0+j) * (x:ℂ)^(0+j) / (0+j).factorial) := by
  let m := { v with r := 0 }
  have hm : m.Encloses grid ((v.c:ℝ)/grid) := ⟨by simp only [m,sub_self,abs_zero,Nat.cast_zero,zero_div,le_refl],hx.2⟩
  have hd := Fx.sub_encloses hx hm
  obtain ⟨_,_,_,ha,hb,hr,he⟩ := horner_ok hm hx cs f 0 hc
  rw [← poly_sum,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one,he]
  exact add_ok ha (mulReal_ok (add_ok hb (mulReal_ok hr hd)) hd)

end Direct300.Kernel.Centered
