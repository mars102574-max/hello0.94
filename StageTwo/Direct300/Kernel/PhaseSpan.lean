import Direct300.Kernel.Moments
import Zeta.Gram.Averaging

namespace Direct300.Kernel
open Native Enclosure
set_option autoImplicit false
set_option maxHeartbeats 2200000

def encloseSpan (a b : ℚ) : Encl :=
  let c := (a+b)/2
  let r := (b-a)/2
  ⟨decide (c.num < 0), c.num.natAbs,c.den,r.num.natAbs,r.den⟩

theorem encloseSpan_ok {a b : ℚ} {y : ℝ} (ha : (a:ℝ) ≤ y) (hb : y ≤ (b:ℝ)) :
    (encloseSpan a b).Encloses y := by
  let c := (a+b)/2
  let r := (b-a)/2
  have ec : (c:ℝ) = sfrac (decide (c.num < 0)) c.num.natAbs c.den := by
    rw [Rat.cast_def]
    cases c.num <;> simp [sfrac,Int.cast_negSucc]
    ring
  have er : (r:ℝ) ≤ (r.num.natAbs:ℝ)/r.den := by
    rw [Rat.cast_def]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := (Int.cast_le (R:=ℝ)).mpr (Int.le_natAbs : r.num ≤ (r.num.natAbs:ℤ))
    rwa [Int.cast_natCast] at h
  change |y - sfrac (decide (c.num < 0)) c.num.natAbs c.den| ≤ (r.num.natAbs:ℝ)/r.den
  rw [← ec]
  refine le_trans ?_ er
  unfold c r
  push_cast
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def heightQ (x : ℕ) : ℚ := (x:ℚ)/unit
noncomputable def height (x : ℕ) := sfrac false x unit
theorem height_cast (x : ℕ) : (heightQ x:ℝ) = height x := by
  rw [heightQ,height,sfrac_false_div,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]

theorem height_mono {x y : ℕ} (h : x ≤ y) : height x ≤ height y := by
  unfold height
  rw [sfrac_false_div,sfrac_false_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem height_large {x : ℕ} (hx : 128*unit ≤ x) : 128 ≤ height x := by
  rw [height,sfrac_false_div]
  exact (le_div_iff₀ (by norm_num [unit] : (0:ℝ) < unit)).mpr (by exact_mod_cast hx)

def coordQ (z : Encl) : ℚ :=
  if z.neg then -(z.cn:ℚ)/z.cd else (z.cn:ℚ)/z.cd

def radQ (z : Encl) : ℚ := (z.rn:ℚ)/z.rd

theorem boundsQ {z : Encl} {v : ℝ} (h : z.Encloses v) :
    (coordQ z:ℝ) - radQ z ≤ v ∧ v ≤ (coordQ z:ℝ) + radQ z := by
  have e : (coordQ z:ℝ) = sfrac z.neg z.cn z.cd := by
    unfold coordQ
    cases z.neg <;> simp [sfrac,neg_div]
  rw [e,radQ,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  exact ⟨Enclosure.Real.IsNear.lower h, Enclosure.Real.IsNear.upper h⟩

def thetaSpan (l r : ℕ) : Option Encl := do
  let a ← theta l unit W tab512.logPi
  let b ← theta r unit W tab512.logPi
  let e := 24/(heightQ l)^4
  return encloseSpan (coordQ a - radQ a - e) (coordQ b + radQ b + e)

theorem thetaSpan_ok {l r x : ℕ} {e : Encl} (hl : 128*unit ≤ l)
    (ha : l ≤ x) (hb : x ≤ r) (he : thetaSpan l r = some e) :
    e.Encloses (riemannSiegelThetaApproximant 2 0 (height x)) := by
  obtain ⟨a,ea,b,eb,rfl⟩ := by
    simpa only [thetaSpan,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] using he
  have lo := height_large hl
  have ax := height_mono ha
  have xb := height_mono hb
  have lp : 0 < height l := by linarith
  have xp := lp.trans_le ax
  have rp := xp.trans_le xb
  have mono := strictMonoOn_riemannSiegelTheta_gramDomain.monotoneOn
  have m₁ := mono (show height l ∈ gramDomain from by apply Set.mem_Ici.mpr;linarith)
    (show height x ∈ gramDomain from by apply Set.mem_Ici.mpr;linarith) ax
  have m₂ := mono (show height x ∈ gramDomain from by apply Set.mem_Ici.mpr;linarith)
    (show height r ∈ gramDomain from by apply Set.mem_Ici.mpr;linarith) xb
  have loA := (boundsQ (theta_encloses good.logPi ea)).1
  have hiB := (boundsQ (theta_encloses good.logPi eb)).2
  change _ ≤ riemannSiegelThetaApproximant 2 0 (height l) at loA
  change riemannSiegelThetaApproximant 2 0 (height r) ≤ _ at hiB
  have e₁ := abs_le.mp (abs_riemannSiegelTheta_sub_approximant_two_le lp)
  have e₂ := abs_le.mp (abs_riemannSiegelTheta_sub_approximant_two_le xp)
  have e₃ := abs_le.mp (abs_riemannSiegelTheta_sub_approximant_two_le rp)
  have b₁ : 12/height x^4 ≤ 12/height l^4 := by gcongr
  have b₂ : 12/height r^4 ≤ 12/height l^4 := by gcongr;exact ax.trans xb
  apply encloseSpan_ok <;>
    simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow,height_cast] <;>
    rw [show (24:ℝ)/height l^4 = 2*(12/height l^4) by ring]
  · linarith only [loA,e₁.1,m₁,e₂.2,b₁]
  · linarith only [hiB,e₃.2,m₂,e₂.1,b₁,b₂]

end Direct300.Kernel
