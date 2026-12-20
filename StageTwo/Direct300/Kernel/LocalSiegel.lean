import Direct300.Kernel.LocalEuler
import Direct300.Kernel.PhaseSpan
import Opt.FastRS
import Psi094.RS.AtLarge

namespace Direct300.Kernel.Moments
open Native Enclosure BSN
set_option autoImplicit false
set_option maxHeartbeats 2400000

private def perturbation (ph : Encl) : Encl := ⟨false,0,1,ph.rn,ph.rd⟩

def phaseTrig (ph : Encl) : Option (Encl × Encl) := do
  let cs ← cosSinE tab512 (Encl.const ph.neg ph.cn ph.cd)
  let c ← cs.1.addR (perturbation ph) grid
  let s ← cs.2.addR (perturbation ph) grid
  return (c,s)

theorem phaseTrig_ok {ph c s : Encl} {x : ℝ} (hp : ph.Encloses x)
    (h : phaseTrig ph = some (c,s)) :
    c.Encloses (Real.cos x) ∧ s.Encloses (Real.sin x) := by
  simp only [phaseTrig,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨⟨u,v⟩,huv,_,hc,_,hs,rfl,rfl⟩ := h
  let m := sfrac ph.neg ph.cn ph.cd
  have shift {z : ℝ} (hz : |z| ≤ |x-m|) : (perturbation ph).Encloses z := by
    change |z - sfrac false 0 1| ≤ (ph.rn:ℝ) / ph.rd
    rw [sfrac_false_div,Nat.cast_zero,zero_div,sub_zero]
    exact hz.trans hp
  obtain ⟨cu,sv⟩ := cosSinE_encloses good (Encl.const_encloses _ _ _) huv
  have C := Encl.addR_encloses cu (shift (Real.abs_cos_sub_cos_le x m)) hc
  have S := Encl.addR_encloses sv (shift (Real.abs_sin_sub_sin_le x m)) hs
  simpa only [m,add_sub_cancel] using And.intro C S

private def parts (p : Moments) (box ph : Encl) : Option ApproxParts := do
  let X ← Fx.ofEncl grid box
  let z := p.atOffset (X.sub (Fx.ofRat false p.anchorX unit grid))
  let cs ← phaseTrig ph
  let c ← cs.1.mulR z.1 grid
  let s ← cs.2.mulR z.2 grid
  let S ← c.subR s grid
  let S₂ ← Encl.mulR (Encl.const false 2 1) S grid
  let tp ← twoPi
  let inv ← tp.inv grid
  let T ← box.mulR inv grid
  let sqT ← T.sqrt grid
  let q ← sqT.sqrt grid
  let iq ← q.inv grid
  let sgnq ← Encl.mulR (Encl.const (p.lengthN % 2 == 1) 1 1) iq grid
  let P ← Encl.subR sqT (Encl.const false p.lengthN 1) grid
  let L ← corrLeaves tab512 P grid
  return ⟨S₂,sqT,sgnq,P,L⟩

private theorem parts_ok {p : Moments} {x : ℕ} {a : ApproxParts} {box ph : Encl}
    (hp : p.Valid) (hc : p.covers x = true) (hb : box.Encloses (height x))
    (hph : ph.Encloses (riemannSiegelThetaApproximant 2 0 (height x)))
    (h : parts p box ph = some a) :
    a.Encloses (sfrac false x unit) p.lengthN := by
  simp only [parts,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨X,hX,cs,hcs,c,hc₁,s,hs,S,hS,S₂,hS₂,tp,htp,inv,hinv,T,hT,
    sqT,hsqT,q,hq,iq,hiq,sgnq,hsgnq,P,hP,L,hL,rfl⟩ := h
  have eT := Encl.mulR_encloses hb (Encl.inv_encloses (twoPi_encloses htp) hinv) hT
  rw [show sfrac false 2 1 = (2:ℝ) by norm_num [sfrac],← div_eq_mul_inv] at eT
  have esqT := Encl.sqrt_encloses eT hsqT
  have eiq := Encl.inv_encloses (Encl.sqrt_encloses esqT hq) hiq
  have esgnq := Encl.mulR_encloses (Encl.const_encloses _ 1 1) eiq hsgnq
  rw [height,← neg_one_pow_eq_sfrac,← rpow_neg_quarter_mk _ (sfrac_div_two_pi_nonneg x unit)] at esgnq
  have eP := Encl.subR_encloses esqT (Encl.const_encloses false p.lengthN 1) hP
  refine ⟨?_,esqT,esgnq,eP,corrLeaves_encloses good eP hL⟩
  have hz := p.atOffset_ok hp hc (Fx.sub_encloses (Fx.ofEncl_encloses grid_pos hb hX)
    (Fx.ofRat_encloses grid_pos (by decide : 0 < unit) false (a:=p.anchorX)))
  obtain ⟨ac,as'⟩ := phaseTrig_ok hph hcs
  have eS := Encl.subR_encloses (Encl.mulR_encloses ac hz.1 hc₁)
    (Encl.mulR_encloses as' hz.2 hs) hS
  have eS₂ := Encl.mulR_encloses (Encl.const_encloses false 2 1) eS hS₂
  rw [Buthe.StageTwo.Opt.mainSumOfPhase_eq_two_re_headSumC,BSN.re_exp_mul]
  rw [show sfrac false 2 1 = (2:ℝ) by norm_num [sfrac]] at eS₂
  exact eS₂

def errorBox (n l : ℕ) : Option Encl :=
  (errBound₁ l unit W).bind fun b =>
    if 100 ≤ n then (Encl.const false 84 625).mulR b grid else some b

def siegelSpan (p : Moments) (l r : ℕ) : Option Bool :=
  if 128*unit ≤ l && p.covers l && p.covers r &&
      Native.cutoff l unit == some p.lengthN && Native.cutoff r unit == some p.lengthN then
    (thetaSpan l r).bind fun ph =>
    (parts p (encloseSpan (heightQ l) (heightQ r)) ph).bind fun a =>
    (approx₁Of a grid).bind fun e =>
    (errorBox p.lengthN l).bind fun b =>
    if strict e b then some e.neg else none
  else none

private theorem decreasing {l x : ℝ} (hl : 0 < l) (hx : l ≤ x) :
    hardyZErrorBoundRS x ≤ hardyZErrorBoundRS l := by
  have ht := div_le_div_of_nonneg_right hx (by positivity : 0 ≤ 2*Real.pi)
  have hq : 0 < l / (2*Real.pi) := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hq ht (by norm_num)) (by norm_num))
    (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hq ht (by norm_num)) (by norm_num))

theorem errorBox_ok {l x n : ℕ} {b : Encl} (hl : 0 < height l) (hx : height l ≤ height x)
    (ht : 16 ≤ height x / (2*Real.pi))
    (cut : ⌊Real.sqrt (height x / (2*Real.pi))⌋₊ = n) (hb : errorBox n l = some b) :
    ∃ R, b.Encloses R ∧ |hardyZRemainderRS (height x)| ≤ R := by
  obtain ⟨e,he,ok⟩ := Option.bind_eq_some_iff.mp hb
  have h := errBound₁_encloses he
  have mono := decreasing hl hx
  split at ok
  · rename_i hn
    let T := height x / (2*Real.pi)
    have hs : (100:ℝ) ≤ Real.sqrt T := by
      exact (show (100:ℝ) ≤ n by exact_mod_cast hn).trans
        (cut ▸ Nat.floor_le (Real.sqrt_nonneg _))
    have hT : 10000 ≤ T := by
      have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hs 2
      rw [Real.sq_sqrt (show 0 ≤ T from by unfold T;linarith)] at h₂
      norm_num at h₂
      exact h₂
    have v := Encl.mulR_encloses (Encl.const_encloses false 84 625) h ok
    rw [sfrac_false_div] at v
    refine ⟨_,v,?_⟩
    have h₁ := Zeta.RiemannSiegel.Narrow.sharper hT
    have pos := Real.rpow_nonneg (show 0 ≤ T by linarith) (-(15/4):ℝ)
    change _ ≤ (↑(84:ℕ) / ↑(625:ℕ) : ℝ) * hardyZErrorBoundRS (height l)
    push_cast
    refine h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_left mono (by norm_num : (0:ℝ) ≤ 84/625)))
    unfold hardyZErrorBoundRS
    unfold T at pos
    linarith
  · cases ok
    exact ⟨_,h,(abs_hardyZRemainderRS_le ht).trans mono⟩

theorem siegelSpan_ok {p : Moments} {l r : ℕ} {neg : Bool} (hp : p.Valid)
    (ok : p.siegelSpan l r = some neg) {x : ℕ} (hl : l ≤ x) (hr : x ≤ r) :
    Fine.signed (x,neg) := by
  unfold siegelSpan at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,covers] at h
    obtain ⟨⟨⟨⟨hlo,al,bl⟩,ar,br⟩,nl⟩,nr⟩ := h
    simp only [Option.bind_eq_some_iff] at ok
    obtain ⟨ph,hph,a,ha,e,he,b,hb,k⟩ := ok
    split at k
    · rename_i hc
      cases k
      have hpos : endpointPos x unit = true := by
        simp only [endpointPos,Bool.and_eq_true]
        exact ⟨Nat.ble_eq.mpr ((by decide : 1 ≤ 128*unit).trans (hlo.trans hl)),by decide⟩
      have h₁ := height_mono hl
      have h₂ := height_mono hr
      have cut : ⌊Real.sqrt (height x / (2*Real.pi))⌋₊ = p.lengthN :=
        Nat.le_antisymm ((Nat.floor_mono (Real.sqrt_le_sqrt
          (div_le_div_of_nonneg_right h₂ (by positivity)))).trans_eq (cutoff_eq nr))
          ((cutoff_eq nl).symm.le.trans (Nat.floor_mono (Real.sqrt_le_sqrt
          (div_le_div_of_nonneg_right h₁ (by positivity)))))
      have hx : p.covers x = true := decide_eq_true ⟨hr.trans ar,bl.trans (by omega)⟩
      have box : (encloseSpan (heightQ l) (heightQ r)).Encloses (height x) :=
        encloseSpan_ok (by rw [height_cast];exact h₁) (by rw [height_cast];exact h₂)
      have ht : 16 ≤ height x / (2*Real.pi) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith [Real.pi_lt_four,height_large hlo])
      obtain ⟨_,hb',bound⟩ := errorBox_ok (by linarith [height_large hlo]) h₁ ht cut hb
      have hs := strict_sound (approx₁Of_encloses hpos cut
        (parts_ok hp hx box (thetaSpan_ok hlo hl hr hph) ha) he) hb' bound hc
      rw [height,sfrac_false_div] at hs
      exact hs
    · cases k
  · cases ok

end Direct300.Kernel.Moments
