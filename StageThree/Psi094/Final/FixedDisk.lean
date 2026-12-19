import Psi094.Final.FourierDisk

namespace Psi094.Final.Eval.Fourier
set_option autoImplicit false
set_option maxHeartbeats 1400000

structure FixedDisk where
  x : ℤ
  y : ℤ
  r : ℤ
  ok : Bool

namespace FixedDisk

def decode (v : FixedDisk) : Disk :=
  ⟨(v.x:ℚ)/D,(v.y:ℚ)/D,(v.r:ℚ)/D,v.ok⟩

def encode (v : Disk) : FixedDisk :=
  ⟨⌊v.x*D⌋,⌊v.y*D⌋,⌈v.r*D⌉+2,v.ok⟩

def nil : FixedDisk := ⟨0,0,0,true⟩
def one : FixedDisk := ⟨D,0,0,true⟩

def add (a b : FixedDisk) : FixedDisk :=
  ⟨a.x+b.x,a.y+b.y,a.r+b.r,a.ok && b.ok⟩

def spin (a b : FixedDisk) : FixedDisk :=
  let e := (|a.x| + |a.y|)*b.r + a.r*D
  ⟨(a.x*b.x-a.y*b.y)/D, (a.x*b.y+a.y*b.x)/D, -((-e)/D)+2, a.ok && b.ok⟩

theorem decode_encode (v : Disk) : (encode v).decode = v.rounded := by
  simp [encode,decode,Disk.rounded,down,up,add_div]

theorem decode_add (a b : FixedDisk) : (a.add b).decode = a.decode.add b.decode := by
  simp [add,decode,Disk.add,add_div]

private theorem trunc_eq (z : ℤ) (q : ℚ) (h : q*D = (z:ℚ)/D) :
    ((z / (D:ℤ) : ℤ):ℚ) / D = down q := by
  rw [down,h,Rat.floor_intCast_div_natCast]

private theorem ceil_eq (z : ℤ) (q : ℚ) (h : q*D = (z:ℚ)/D) :
    ((-((-z) / (D:ℤ))+2 : ℤ):ℚ) / D = up q + 2/D := by
  rw [up,h,← neg_neg ((z:ℚ)/D),Int.ceil_neg,← neg_div,← Int.cast_neg,Rat.floor_intCast_div_natCast]
  simp [add_div]

theorem decode_spin (a b : FixedDisk) : (a.spin b).decode = a.decode.spin b.decode := by
  have hd : (D:ℚ) ≠ 0 := by norm_num [D]
  simp only [spin,decode,Disk.spin,Disk.rounded,Disk.product,Disk.mag,Disk.mk.injEq]
  refine ⟨trunc_eq _ _ ?_,trunc_eq _ _ ?_,ceil_eq _ _ ?_,trivial⟩
  · push_cast;field_simp
  · push_cast;field_simp
  · push_cast
    rw [abs_div,abs_div,abs_of_nonneg (Nat.cast_nonneg D : (0:ℚ) ≤ D)]
    field_simp

def Covers (v : FixedDisk) (z : ℂ) := v.decode.Covers z

theorem encode_ok {v : Disk} {z : ℂ} (h : v.Covers z) : (encode v).Covers z := by
  rw [Covers,decode_encode]
  exact h.rounded

theorem nil_ok : nil.Covers 0 := by
  rw [Covers,show nil.decode = zero by simp [nil,decode,zero]]
  exact Disk.zero_ok

theorem one_ok : one.Covers 1 := by
  rw [Covers,show one.decode = Disk.mk 1 0 0 true by simp [one,decode,D]]
  simp only [Disk.Covers,Disk.val,Rat.cast_one,Rat.cast_zero,show (⟨1,0⟩:ℂ) = 1 from rfl,
    sub_self,norm_zero,le_refl]

theorem Covers.add {a b : FixedDisk} {x y : ℂ} (ha : a.Covers x) (hb : b.Covers y) :
    (a.add b).Covers (x+y) := by
  rw [Covers,decode_add]
  exact Disk.Covers.add ha hb

theorem Covers.spin {a b : FixedDisk} {x y : ℂ} (ha : a.Covers x) (hb : b.Covers y)
    (hy : ‖y‖ = 1) : (a.spin b).Covers (x*y) := by
  rw [Covers,decode_spin]
  exact Disk.Covers.spin ha hb hy

end FixedDisk
end Psi094.Final.Eval.Fourier
