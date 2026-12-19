import Direct300.Kernel.IntegralSum
import Direct300.Kernel.LocalSiegel

namespace Direct300.Kernel.High
open Native Enclosure Complex Zeta.RiemannSiegel Zeta.RiemannSiegel.HighOrder
open Buthe.StageTwo.HighEndpoint
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

noncomputable def reduced (t : ℝ) (ν : ℕ) :=
  BSN.headSumC (1/2 + I * (t:ℂ)) (ν+1) - Rule.contourSum t ν

theorem projection_error {t : ℝ} (ht : 0 < t) (hmax : t ≤ 40000000000)
    (hs : 8192 ≤ Real.sqrt (t/(2*π))) {ν : ℕ} (lo : (ν:ℝ) ≤ Real.sqrt (t/(2*π)))
    (hi : Real.sqrt (t/(2*π)) ≤ ν+1) :
    let v := reduced t ν
    let a := riemannSiegelThetaApproximant 2 0 t
    |Zeta.hardyZ t/2 - (Real.cos a*v.re - Real.sin a*v.im)| ≤
      1/10^38 + (12/t^4)*‖v‖ := by
  intro v a
  let u := Complex.exp (I*↑(riemannSiegelTheta t))
  let w := Complex.exp (I*(a:ℂ))
  let J := contourIntegral (1/2+t*I) ((ν:ℝ)+1/2)
  let H := BSN.headSumC (1/2 + I*(t:ℂ)) (ν+1)
  have hZ : Zeta.hardyZ t/2 = (u*(H-J)).re := by
    rw [hardyZ_eq_mainSum_sub ht ν,mainSum_eq_mainSumOfPhase,
      Buthe.StageTwo.Opt.mainSumOfPhase_eq_two_re_headSumC,mul_sub u,Complex.sub_re]
    dsimp [u,H,J]
    ring
  have hnorm : ‖u‖ = 1 := by simp [u,Complex.norm_exp]
  have hw : ‖w‖ = 1 := by simp [w,Complex.norm_exp]
  have hph : ‖u-w‖ ≤ 12/t^4 := by
    rw [show u-w = w * (exp (I*((riemannSiegelTheta t-a:ℝ):ℂ))-1) by
        unfold u w;rw [mul_sub,← Complex.exp_add,mul_one,Complex.ofReal_sub (riemannSiegelTheta t) a,
          show I*(a:ℂ)+I*((riemannSiegelTheta t:ℂ)-a) = I*(riemannSiegelTheta t:ℂ) by ring],
      norm_mul,hw,one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (abs_riemannSiegelTheta_sub_approximant_two_le ht)
  rw [hZ,← BSN.re_exp_mul,← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  rw [show u*(H-J)-w*v = u*(Rule.contourSum t ν - J)+(u-w)*v by
        change u*(H-J)-w*(H-Rule.contourSum t ν) = _ + (u-w)*(H-Rule.contourSum t ν)
        ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,hnorm,one_mul,norm_sub_rev (Rule.contourSum t ν),norm_mul]
  exact add_le_add (Rule.contour_error ht hmax hs lo hi)
    (mul_le_mul_of_nonneg_right hph (norm_nonneg _))

def negative (b : Box) : Rect :=
  (Fx.toEncl grid b.re.neg,Fx.toEncl grid b.im.neg)

def estimate (p : Moments) (x : ℕ) : Option Rect := do
  let a ← Params.make x p.lengthN
  let corr ← a.correction
  plus (p.evaluate x) (negative corr)

theorem estimate_ok {x : ℕ} {p : Moments} {v : Rect}
    (hp : p.Valid) (hx : 0 < x) (hc : p.covers x = true) (ok : estimate p x = some v) :
    Holds v (reduced (height x) p.lengthN) := by
  obtain ⟨a,ha,b,hb,h⟩ := by simpa only [estimate,bind,Option.bind_eq_some_iff] using ok
  have hd := Params.correction_ok (Params.make_ok hx ha) hb
  have hn : Holds (negative b) (-Rule.contourSum (height x) p.lengthN) :=
    ⟨Fx.toEncl_encloses (Fx.neg_encloses hd.1),Fx.toEncl_encloses (Fx.neg_encloses hd.2)⟩
  rw [reduced,sub_eq_add_neg]
  exact plus_ok (p.evaluate_ok hp hc) hn h

def sizeQ (e : Encl) := (e.cn:ℚ)/e.cd + radQ e

theorem size_ok {e : Encl} {v : ℝ} (he : e.Encloses v) : |v| ≤ (sizeQ e:ℝ) := by
  obtain ⟨l,r⟩ := boundsQ he
  have hn : (0:ℝ) ≤ (e.cn:ℝ)/e.cd := by positivity
  unfold sizeQ
  rw [Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  unfold coordQ at l r
  cases h : e.neg <;> simp only [h,Bool.false_eq_true,↓reduceIte,Rat.cast_neg,
    Rat.cast_div,Rat.cast_natCast,neg_div] at l r <;> rw [abs_le] <;> constructor <;> linarith

def margin (x : ℕ) (v : Rect) : ℚ :=
  1/10^38 + 12/heightQ x^4*(sizeQ v.1+sizeQ v.2)

def sign (p : Moments) (x : ℕ) : Option Bool :=
  if 0 < x && x ≤ 40000000000*unit && 8192 ≤ p.lengthN &&
      p.covers x && Native.cutoff x unit == some p.lengthN then
    (estimate p x).bind fun v =>
    (project x v).bind fun e =>
    let b := margin x v
    if strict e (encloseSpan b b) then some e.neg else none
  else none

theorem sign_ok {p : Moments} {x : ℕ} {b : Bool} (hp : p.Valid)
    (ok : sign p x = some b) : Fine.signed (x,b) := by
  unfold sign at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hx,hmax⟩,hmin⟩,hc⟩,hn⟩ := h
    simp only [Option.bind_eq_some_iff] at ok
    obtain ⟨v,hv,e,he,hs⟩ := ok
    split at hs
    · rename_i ha
      cases hs
      have hl : 0 < height x := by unfold height;rw [sfrac_false_div];positivity
      have hu : height x ≤ 40000000000 := by
        rw [height,sfrac_false_div]
        exact (div_le_iff₀ (by norm_num [unit] : (0:ℝ) < unit)).mpr (by exact_mod_cast hmax)
      have hf : ⌊Real.sqrt (height x/(2*π))⌋₊ = p.lengthN := Native.cutoff_eq hn
      have hlo : (p.lengthN:ℝ) ≤ Real.sqrt (height x/(2*π)) := hf ▸ Nat.floor_le (Real.sqrt_nonneg _)
      have hhi : Real.sqrt (height x/(2*π)) ≤ p.lengthN+1 := by
        rw [← hf]
        exact (Nat.lt_floor_add_one _).le
      have z := estimate_ok hp hx hc hv
      have hn₁ := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (size_ok z.1) (size_ok z.2))
      have hproj := projection_error hl hu
        ((show (8192:ℝ) ≤ p.lengthN by exact_mod_cast hmin).trans hlo) hlo hhi
      have hmag := hproj.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hn₁ (by positivity)))
      have hprice : (margin x v:ℝ) = 1/10^38 + 12/height x^4 *
          ((sizeQ v.1:ℝ)+sizeQ v.2) := by
        simp only [margin,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_one,
          Rat.cast_pow,Rat.cast_ofNat,height_cast]
      rw [← hprice] at hmag
      have ht := strict_sound (project_ok z he) (encloseSpan_ok le_rfl le_rfl) hmag ha
      rw [height,sfrac_false_div] at ht
      change if e.neg then Zeta.hardyZ ((x:ℝ)/unit) < 0 else 0 < Zeta.hardyZ ((x:ℝ)/unit)
      split at ht <;> rename_i hneg
      · rw [ite_eq_left hneg];linarith only [ht]
      · rw [ite_eq_right hneg];linarith only [ht]
    · cases hs
  · contradiction

def forPair (x y : ℕ) : Option Moments := do
  let n ← Native.cutoff x unit
  if 8192 ≤ n && Native.cutoff y unit == some n then Moments.build x 1 n 2
  else none

theorem forPair_ok {x y : ℕ} {p : Moments} (hp : forPair x y = some p) : p.Valid := by
  obtain ⟨n,_,h⟩ := Option.bind_eq_some_iff.mp hp
  split at h
  · exact (Moments.build_ok h).1
  · cases h

def joint (opt : Option Moments) (fn : Moments → ℕ → Option Bool) (x y : ℕ) (l r : Bool) : Bool :=
  match opt with
  | none => false
  | some p => fn p x == some l && fn p y == some r

private theorem joint_ok {opt : Option Moments}
    (valid : ∀ {p : Moments}, opt = some p → p.Valid) {fn : Moments → ℕ → Option Bool}
    (sound : ∀ {p : Moments} {x : ℕ} {b : Bool}, p.Valid → fn p x = some b → Fine.signed (x,b))
    {x y : ℕ} {l r : Bool} (h : joint opt fn x y l r = true) :
    Fine.signed (x,l) ∧ Fine.signed (y,r) := by
  cases opt with
  | none => cases h
  | some p =>
    have v := valid rfl
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨sound v (beq_iff_eq.mp a),sound v (beq_iff_eq.mp b)⟩

def paired (x y : ℕ) := joint (forPair x y) sign x y

theorem paired_ok {x y : ℕ} {l r : Bool} (h : paired x y l r = true) :
    Fine.signed (x,l) ∧ Fine.signed (y,r) :=
  joint_ok (opt:=forPair x y) forPair_ok (fn:=sign) sign_ok h

#print axioms paired_ok
#print axioms sign_ok
end Direct300.Kernel.High
