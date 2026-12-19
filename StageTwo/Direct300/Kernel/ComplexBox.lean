import Direct300.Kernel.Precise

namespace Direct300.Kernel.High
open Native Enclosure Complex
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure Box where
  re : Fx
  im : Fx

namespace Box

def Fits (a : Box) (z : ℂ) := a.re.Encloses grid z.re ∧ a.im.Encloses grid z.im

def real (x : Fx) : Box := ⟨x,Fx.zero⟩
def integer (n : ℤ) := real (Fx.ofInt grid n)
def rat (q : ℚ) := real (Fx.ofRat (decide (q.num < 0)) q.num.natAbs q.den grid)
def imag : Box := ⟨Fx.zero,Fx.ofInt grid 1⟩
def add (a b : Box) : Box := ⟨a.re.add b.re,a.im.add b.im⟩
def neg (a : Box) : Box := ⟨a.re.neg,a.im.neg⟩
def sub (a b : Box) : Box := a.add b.neg
def rawProduct (a b : Box) : Box :=
  ⟨(Fx.mulExact grid a.re b.re).sub (Fx.mulExact grid a.im b.im),
   (Fx.mulExact grid a.re b.im).add (Fx.mulExact grid a.im b.re)⟩
def tighten (a : Box) : Box := ⟨Fx.tighten grid a.re,Fx.tighten grid a.im⟩
def mul (a b : Box) : Box := (a.rawProduct b).tighten
theorem tighten_exact (a : Box) :
    a.tighten.re.c = a.re.c ∧ a.tighten.re.r = a.re.r ∧
    a.tighten.im.c = a.im.c ∧ a.tighten.im.r = a.im.r := ⟨rfl,rfl,rfl,rfl⟩

def divN (a : Box) (n : ℕ) : Box :=
  if n = 0 then integer 0 else ⟨a.re.divNat n,a.im.divNat n⟩
def inv (a : Box) : Option Box := do
  let r ← Fx.inv grid ((Fx.mulExact grid a.re a.re).add (Fx.mulExact grid a.im a.im))
  return ⟨Fx.mulExact grid a.re r,Fx.mulExact grid a.im.neg r⟩
def widen (a : Box) (n : ℕ) : Box := ⟨a.re.addRad n,a.im.addRad n⟩

variable {a b : Box} {x y : ℂ}

theorem real_ok {f : Fx} {r : ℝ} (h : f.Encloses grid r) : (real f).Fits r := ⟨h,Fx.zero_encloses⟩

theorem integer_ok (n : ℤ) : (integer n).Fits n := by
  simpa [integer] using real_ok (Fx.ofInt_encloses grid_pos n)

theorem rat_ok (q : ℚ) : (rat q).Fits (q:ℝ) := by
  have e : (q:ℝ) = sfrac (decide (q.num < 0)) q.num.natAbs q.den := by
    rw [Rat.cast_def]
    cases q.num <;> simp [sfrac,Int.cast_negSucc]
    ring
  rw [e]
  exact real_ok (Fx.ofRat_encloses grid_pos q.den_pos _)

theorem zero_ok : (integer 0).Fits 0 := by simpa using integer_ok 0
theorem one_ok : (integer 1).Fits 1 := by simpa using integer_ok 1
theorem imag_ok : imag.Fits I :=
  ⟨Fx.zero_encloses,by simpa [imag] using Fx.ofInt_encloses grid_pos (1:ℤ)⟩

theorem Fits.add (ha : a.Fits x) (hb : b.Fits y) : (a.add b).Fits (x+y) :=
  ⟨Fx.add_encloses ha.1 hb.1,Fx.add_encloses ha.2 hb.2⟩

theorem Fits.neg (ha : a.Fits x) : a.neg.Fits (-x) :=
  ⟨Fx.neg_encloses ha.1,Fx.neg_encloses ha.2⟩

theorem Fits.sub (ha : a.Fits x) (hb : b.Fits y) : (a.sub b).Fits (x-y) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem Fits.tighten (ha : a.Fits x) : a.tighten.Fits x :=
  ⟨Fx.tighten_encloses grid_pos ha.1,Fx.tighten_encloses grid_pos ha.2⟩

theorem Fits.mul (ha : a.Fits x) (hb : b.Fits y) : (a.mul b).Fits (x*y) :=
  Fits.tighten (a:=a.rawProduct b)
    ⟨Fx.sub_encloses (Fx.mulExact_encloses grid_pos ha.1 hb.1)
    (Fx.mulExact_encloses grid_pos ha.2 hb.2),Fx.add_encloses
    (Fx.mulExact_encloses grid_pos ha.1 hb.2) (Fx.mulExact_encloses grid_pos ha.2 hb.1)⟩

theorem Fits.divN (ha : a.Fits x) (n : ℕ) : (a.divN n).Fits (x/n) := by
  unfold Box.divN
  split
  · rename_i e
    subst n
    simpa using zero_ok
  · rename_i e
    have h := Nat.pos_of_ne_zero e
    rw [← Complex.ofReal_natCast,div_eq_mul_inv,← Complex.ofReal_inv]
    constructor
    · simpa only [Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, div_eq_mul_inv] using Fx.divNat_encloses grid_pos h ha.1
    · simpa only [Complex.mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, div_eq_mul_inv] using Fx.divNat_encloses grid_pos h ha.2

theorem Fits.inv (ha : a.Fits x) (h : a.inv = some b) : b.Fits x⁻¹ := by
  obtain ⟨r,hr,rfl⟩ := by simpa only [Box.inv,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] using h
  have hn := Fx.inv_encloses (Fx.add_encloses (Fx.mulExact_encloses grid_pos ha.1 ha.1)
      (Fx.mulExact_encloses grid_pos ha.2 ha.2)) hr
  constructor
  · simpa only [Complex.inv_re,Complex.normSq_apply,div_eq_mul_inv] using
      Fx.mulExact_encloses grid_pos ha.1 hn
  · simpa only [Complex.inv_im,Complex.normSq_apply,div_eq_mul_inv] using
      Fx.mulExact_encloses grid_pos (Fx.neg_encloses ha.2) hn

theorem Fits.widen (ha : a.Fits x) {r : ℝ} {n : ℕ} (hy : ‖y-x‖ ≤ r)
    (h : r ≤ (n:ℝ)/grid) : (a.widen n).Fits y :=
  ⟨Fx.encloses_of_poly ha.1 ((Complex.abs_re_le_norm _).trans hy) h,
   Fx.encloses_of_poly ha.2 ((Complex.abs_im_le_norm _).trans hy) h⟩

def series (z : Box) (term : ℕ → Box → Box) : ℕ → Box × Box
  | 0 => (integer 1,integer 0)
  | k+1 =>
    let v := series z term k
    (v.1.mul z,v.2.add (term k v.1))

theorem Fits.series (ha : a.Fits x) (f : ℕ → Box → Box) (g : ℕ → ℂ → ℂ)
    (h : ∀ k b y, Fits b y → Fits (f k b) (g k y)) (n : ℕ) :
    (Box.series a f n).1.Fits (x^n) ∧
    (Box.series a f n).2.Fits (∑ k ∈ Finset.range n, g k (x^k)) := by
  induction n with
  | zero => simp only [Box.series,Finset.sum_range_zero,pow_zero];exact ⟨one_ok,zero_ok⟩
  | succ k ih =>
    rw [Box.series,Finset.sum_range_succ,pow_succ]
    exact ⟨ih.1.mul ha,ih.2.add (h k _ _ ih.1)⟩

def expSum (a : Box) (n : ℕ) := (series a (fun k b => b.divN k.factorial) n).2

theorem Fits.expSum (ha : a.Fits x) (n : ℕ) :
    (a.expSum n).Fits (∑ k ∈ Finset.range n, x^k/(k.factorial:ℂ)) :=
  (ha.series _ (fun k y => y/(k.factorial:ℂ)) (fun _ _ _ h => h.divN _) n).2

def logSum (a : Box) (n : ℕ) :=
  (series a (fun k b => ((integer ((-1:ℤ)^(k+1))).mul b).divN k) n).2

theorem Fits.logSum (ha : a.Fits x) (n : ℕ) :
    (a.logSum n).Fits (Complex.logTaylor n x) := by
  apply (ha.series _ (fun k y => (-1:ℂ)^(k+1)*y/k) _ n).2
  intro k v y hv
  simpa using ((integer_ok ((-1:ℤ)^(k+1))).mul hv).divN k

def square : ℕ → Box → Box
  | 0, v => v
  | k+1, v =>
    let w := square k v
    w.mul w

theorem Fits.square (ha : a.Fits x) (k : ℕ) : (Box.square k a).Fits (x^(2^k:ℕ)) := by
  induction k with
  | zero => simpa [Box.square] using ha
  | succ k ih => rw [Box.square,pow_succ,pow_mul,sq];exact ih.mul ih

def tiny : ℕ := (grid+10^110-1)/10^110

theorem grid_ratio {k n : ℕ} (h : 0 < k) (hk : grid ≤ n*k) :
    (1:ℝ)/k ≤ (n:ℝ)/grid := by
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast grid_pos : (0:ℝ) < grid),one_mul]
  exact_mod_cast hk

theorem tiny_ok : (1:ℝ)/10^110 ≤ (tiny:ℝ)/grid := by
  exact_mod_cast (grid_ratio (by decide : 0 < 10^110) (by decide +kernel : grid ≤ tiny*10^110))

def exponential (a : Box) : Option Box :=
  let v := a.divN 1024
  if v.re.absBound+v.im.absBound ≤ grid then
    some (square 10 ((v.expSum 80).widen tiny))
  else none

theorem Fits.exponential (ha : a.Fits x) (h : a.exponential = some b) : b.Fits (Complex.exp x) := by
  simp only [Box.exponential] at h
  split at h
  · rename_i bound
    rw [← Option.some.inj h]
    have hx := ha.divN 1024
    have hl : ‖x/(↑(1024:ℕ):ℂ)‖ ≤ 1 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans
        ((add_le_add (Fx.abs_le_absBound hx.1) (Fx.abs_le_absBound hx.2)).trans ?_)
      rw [← add_div,← Nat.cast_add]
      exact (div_le_one (by exact_mod_cast grid_pos : (0:ℝ)<grid)).mpr (by exact_mod_cast bound)
    have he := Complex.exp_bound hl (by decide : 0 < 80)
    have r : ‖Complex.exp (x/(↑(1024:ℕ):ℂ)) - ∑ k ∈ Finset.range 80,
        (x/(↑(1024:ℕ):ℂ))^k/k.factorial‖ ≤ (1:ℝ)/10^110 := by
      apply he.trans
      apply (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hl : ‖_‖^80 ≤ 1)
        (by positivity)).trans
      norm_num [Nat.factorial]
    have he' := ((hx.expSum 80).widen (n:=tiny) r
      tiny_ok).square 10
    rw [← Complex.exp_nat_mul,show (↑(2^10:ℕ):ℂ)*(x/↑(1024:ℕ)) = x by norm_num;ring] at he'
    exact he'
  · contradiction

end Box
end Direct300.Kernel.High
