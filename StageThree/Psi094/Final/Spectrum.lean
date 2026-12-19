import Psi094.Final.Frequency

namespace Psi094.Final.Eval.Fourier
open Buthe Buthe.StageTwo.Opt.OSBridge Buthe.Opt.Stage3BandlimitedMain
open Psi094.Weight
set_option autoImplicit false
set_option maxHeartbeats 2400000

def correction (d m : ℕ) : ℚ := -(15*pitch d*elapsed m)
def factor (d m : ℕ) : ℚ :=
  pitch d/557551170 * (pitch d*elapsed m)^31 * elapsed m

structure Spectrum where
  bins : Tree
  mass : ℚ

namespace Spectrum

def empty : Spectrum := ⟨.empty,0⟩
def add (x y : Spectrum) : Spectrum := ⟨x.bins.merge y.bins,x.mass+y.mass⟩

def Models (s : Spectrum) (d m : ℕ) (z : ℂ) : Prop :=
  ∃ u, Tree.Tracks m d s.bins u ∧
    ‖u*expI (correction d m) - z‖ ≤ (s.mass:ℝ) * factor d m

variable {d m : ℕ} {s r : Spectrum} {z w : ℂ}

theorem empty_ok (d m : ℕ) : empty.Models d m 0 := by
  refine ⟨0,.empty d,?_⟩
  simp [empty]

theorem Models.add (a : s.Models d m z) (b : r.Models d m w) :
    (s.add r).Models d m (z+w) := by
  obtain ⟨u,hu,eu⟩ := a
  obtain ⟨v,hv,ev⟩ := b
  refine ⟨u+v,hu.merge hv,?_⟩
  simp only [Spectrum.add,Rat.cast_add,add_mul,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add eu ev)

def coeff (H : ℕ) (p g : ℚ) (n : ℕ) : Disk :=
  (Disk.mk (reQ H p g) (imQ H g) 0 true).timesQ (2*n)

noncomputable def amplitude (H : ℕ) (p g : ℚ) (n : ℕ) : ℂ :=
  (2*(n:ℂ))*frozen p H g

theorem coeff_eq (H : ℕ) (p g : ℚ) (n : ℕ) :
    (coeff H p g n).val = amplitude H p g n := by
  apply Complex.ext <;>
    simp [Disk.val,coeff,Disk.timesQ,amplitude,Complex.mul_re,Complex.mul_im,
      re_cast,im_cast H p]

def singleton (H d : ℕ) (p g : ℚ) (n : ℕ) (phase0 : Disk) : Spectrum :=
  let a := coeff H p g n
  ⟨Fourier.bins d g (a.spin phase0),up a.mag⟩

noncomputable def tone (H : ℕ) (p g t : ℚ) (n : ℕ) :=
  amplitude H p g n * expI (↑g*(t:ℝ))

theorem singleton_ok {g : ℚ} (hg : 0 ≤ g) (hm : m < size d)
    (H : ℕ) (p a : ℚ) (n : ℕ) :
    (singleton H d p g n (rot (g*a))).Models d m (tone H p g (a+elapsed m) n) := by
  have hc : (coeff H p g n).Covers (amplitude H p g n) := by
    rw [Disk.Covers,coeff_eq,sub_self,norm_zero]
    simp [coeff,Disk.timesQ]
  have ha := hc.spin (rot_ok (g*a)) (norm_expI _)
  obtain ⟨v,hv,ev⟩ := bins_ok hm ha hg
  refine ⟨v,hv,?_⟩
  have e : tone H p g (a+elapsed m) n =
      (amplitude H p g n * expI (↑(g*a):ℝ) * expI (shifted d m g))*expI (correction d m) := by
    unfold tone
    rw [mul_assoc,mul_assoc,← expI_add,← expI_add]
    congr 2
    unfold shifted correction
    push_cast
    ring
  rw [e,← sub_mul,norm_mul,norm_expI,mul_one]
  refine ev.trans ?_
  rw [norm_mul,norm_expI,mul_one,← coeff_eq]
  have h := ((coeff H p g n).norm_val).trans ((Rat.cast_le (K:=ℝ)).mpr (le_up _))
  simp only [singleton,factor,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
  have hp := pitch_pos d
  have he : 0 ≤ elapsed m := by unfold elapsed step; positivity
  exact mul_le_mul_of_nonneg_right h (by positivity)

def realPart (d m : ℕ) (mass : ℚ) (v : Tree.Frame d) : Bool × Ball :=
  let w := ((Tree.lookup v m).spin (rot (correction d m))).widen (mass*factor d m)
  (w.ok,⟨w.x,w.r⟩)

theorem Models.realPart (h : s.Models d m z) :
    (Spectrum.realPart d m s.mass (Tree.fft d s.bins)).2.Covers z.re := by
  obtain ⟨u,hu,e⟩ := h
  have a := hu.fft.spin (rot_ok (correction d m)) (norm_expI _)
  exact (a.widen (e:=s.mass*factor d m) (by rw [Rat.cast_mul];exact e)).real

end Spectrum

def tilt (neg : Bool) : ℚ := if neg then -piQ else piQ

structure Pair where
  plus : Spectrum
  minus : Spectrum

def Pair.select (v : Pair) (neg : Bool) := if neg then v.minus else v.plus
def Pair.empty : Pair := ⟨.empty,.empty⟩
def Pair.add (u v : Pair) : Pair := ⟨u.plus.add v.plus,u.minus.add v.minus⟩

def pair (H d : ℕ) (a : ℚ) (b : ZeroBox) : Pair :=
  let g := mid H b
  let v := rot (g*a)
  ⟨.singleton H d piQ g b.multiplicity v,.singleton H d (-piQ) g b.multiplicity v⟩

def collect (H d : ℕ) (a : ℚ) (xs : List ZeroBox) :=
  xs.foldr (fun b acc => (pair H d a b).add acc) Pair.empty

noncomputable def signal (H : ℕ) (p t : ℚ) (xs : List ZeroBox) :=
  (xs.map (fun b => Spectrum.tone H p (mid H b) t b.multiplicity)).sum

theorem signal_real (H : ℕ) (p t : ℚ) (xs : List ZeroBox) :
    (signal H p t xs).re = sweep H t xs (frozen p H) := by
  induction xs with
  | nil => simp [signal,sweep]
  | cons b xs ih =>
    change (Spectrum.tone H p (mid H b) t b.multiplicity + signal H p t xs).re = _
    rw [Complex.add_re,ih,Spectrum.tone,Spectrum.amplitude,mul_assoc,
      mul_comm (frozen _ _ _)]
    simp only [mid_cast,expI,wave,sweep,List.map_cons,List.sum_cons]
    rw [mul_comm Complex.I]
    simp [Complex.mul_re]
    ring

def Pair.Matches (s : Pair) (H d m : ℕ) (a : ℚ) (xs : List ZeroBox) : Prop :=
  ∀ neg, (s.select neg).Models d m (signal H (tilt neg) (a+elapsed m) xs)

theorem Pair.Matches.add {s t : Pair} {H d m : ℕ} {a : ℚ} {xs ys : List ZeroBox}
    (hs : s.Matches H d m a xs) (ht : t.Matches H d m a ys) :
    (s.add t).Matches H d m a (xs++ys) := by
  intro neg
  have e : (s.add t).select neg = (s.select neg).add (t.select neg) := by cases neg <;> rfl
  rw [e,signal,List.map_append,List.sum_append]
  exact (hs neg).add (ht neg)

theorem collect_ok {d m : ℕ} (hm : m < size d) (H : ℕ) (a : ℚ) (xs : List ZeroBox) :
    (collect H d a xs).Matches H d m a xs := by
  induction xs with
  | nil =>
    intro neg
    cases neg <;> exact Spectrum.empty_ok d m
  | cons b xs ih =>
    have h : (pair H d a b).Matches H d m a [b] := by
      intro neg
      rw [signal,List.map_singleton,List.sum_singleton]
      have he : 0 ≤ mid H b := le_max_left _ _
      cases neg <;> exact Spectrum.singleton_ok he hm H _ a _
    exact h.add ih

end Psi094.Final.Eval.Fourier
