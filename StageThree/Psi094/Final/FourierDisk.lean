import Psi094.Final.Stream

namespace Psi094.Final.Eval.Fourier
open Buthe.StageTwo.Opt.OSBridge
set_option autoImplicit false
set_option maxHeartbeats 1600000

structure Disk where
  x : ℚ
  y : ℚ
  r : ℚ
  ok : Bool := true

def zero : Disk := ⟨0,0,0,true⟩

namespace Disk
noncomputable def val (a : Disk) : ℂ := ⟨a.x,a.y⟩
def Covers (a : Disk) (z : ℂ) := ‖a.val - z‖ ≤ (a.r:ℝ)

def mag (a : Disk) := |a.x| + |a.y|
def add (a b : Disk) : Disk := ⟨a.x+b.x,a.y+b.y,a.r+b.r,a.ok && b.ok⟩
def timesQ (a : Disk) (q : ℚ) : Disk := ⟨q*a.x,q*a.y,|q| *a.r,a.ok⟩
def widen (a : Disk) (e : ℚ) : Disk := {a with r := a.r+e}
def rounded (a : Disk) : Disk := ⟨down a.x, down a.y, up a.r + 2/D, a.ok⟩
def product (a b : Disk) : Disk :=
  ⟨a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x,a.mag*b.r+a.r,a.ok && b.ok⟩
def spin (a b : Disk) : Disk := (a.product b).rounded

variable {a b : Disk} {u v : ℂ}

private theorem plain : (⟨0,0⟩:ℂ) = 0 := rfl

theorem triangle (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (a-b) (b-c)

theorem zero_ok : zero.Covers 0 := by simp [Covers,val,zero,Disk.plain]

theorem norm_val (a : Disk) : ‖a.val‖ ≤ (a.mag:ℝ) := by
  unfold mag
  push_cast
  exact Complex.norm_le_abs_re_add_abs_im _

theorem Covers.real (h : a.Covers u) : (Ball.mk a.x a.r).Covers u.re := by
  exact (Complex.abs_re_le_norm (a.val-u)).trans h

theorem Covers.add (ha : a.Covers u) (hb : b.Covers v) : (a.add b).Covers (u+v) := by
  have e : (a.add b).val = a.val+b.val := by apply Complex.ext <;> simp [val,Disk.add]
  unfold Covers
  rw [e,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add ha hb).trans ?_)
  simp [Disk.add]

theorem Covers.timesQ (ha : a.Covers u) (q : ℚ) :
    (a.timesQ q).Covers (((q:ℝ):ℂ)*u) := by
  have e : (a.timesQ q).val = ((q:ℝ):ℂ)*a.val := by apply Complex.ext <;> simp [val,Disk.timesQ]
  unfold Covers
  rw [e,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  simpa [Disk.timesQ] using mul_le_mul_of_nonneg_left ha (abs_nonneg (q:ℝ))

theorem Covers.widen (ha : a.Covers u) {e : ℚ} (h : ‖u-v‖ ≤ (e:ℝ)) :
    (a.widen e).Covers v := by
  unfold Covers Disk.widen
  simp only [Rat.cast_add]
  exact (triangle _ u _).trans (add_le_add ha h)

private theorem diff (x : ℚ) : |(down x:ℝ) - x| ≤ (1:ℝ)/D := by
  have l := (Rat.cast_le (K:=ℝ)).mpr (down_le x)
  have r := (Rat.cast_le (K:=ℝ)).mpr (down_error x)
  push_cast at r
  rw [abs_of_nonpos (sub_nonpos.mpr l)]
  linarith

theorem Covers.rounded (ha : a.Covers u) : a.rounded.Covers u := by
  unfold Covers
  refine (triangle _ a.val _).trans ?_
  have hd := (Complex.norm_le_abs_re_add_abs_im (a.rounded.val-a.val)).trans
    (add_le_add (diff a.x) (diff a.y))
  refine (add_le_add hd ha).trans ?_
  have h := (Rat.cast_le (K:=ℝ)).mpr (le_up a.r)
  simp only [Disk.rounded,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast]
  exact (add_le_add le_rfl h).trans (le_of_eq (by ring))

theorem Covers.spin (ha : a.Covers u) (hb : b.Covers v) (hv : ‖v‖ = 1) :
    (a.spin b).Covers (u*v) := by
  apply Covers.rounded
  have e : (a.product b).val = a.val*b.val := by
    apply Complex.ext <;> simp [val,product,Complex.mul_re,Complex.mul_im]
  unfold Covers
  rw [e,show a.val*b.val-u*v = a.val*(b.val-v) + (a.val-u)*v by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,hv,mul_one]
  simp only [product,Rat.cast_add,Rat.cast_mul]
  exact add_le_add (mul_le_mul a.norm_val hb (norm_nonneg _) ((norm_nonneg _).trans a.norm_val)) ha

end Disk

def rot (x : ℚ) : Disk :=
  if accurate x then ⟨cosine x,sine x,2*epsilon,true⟩ else ⟨0,0,1,false⟩

theorem rot_ok (x : ℚ) : (rot x).Covers (expI x) := by
  unfold rot
  split
  next h =>
    obtain ⟨hc,hs⟩ := phase h
    unfold Disk.Covers
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re,Complex.sub_im,Disk.val,expI_re,expI_im,Rat.cast_mul,Rat.cast_ofNat]
    linarith
  next =>
    simp [Disk.Covers,Disk.val,Disk.plain,norm_expI]

def tau : ℚ := 2*((Native.piEncl.cn:ℚ)/Native.piEncl.cd)
def tauErr : ℚ := 2*((Native.piEncl.rn:ℚ)/Native.piEncl.rd)
theorem tau_range : 0 < tau ∧ tau < 7 := by decide +kernel

theorem tau_error : |(tau:ℝ)-2*Real.pi| ≤ (tauErr:ℝ) := by
  have h := Native.piEncl_encloses
  unfold tau tauErr
  push_cast
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_sub_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa [Native.Encl.Encloses,Enclosure.Real.IsNear,Enclosure.sfrac,Native.piEncl] using h

end Psi094.Final.Eval.Fourier
