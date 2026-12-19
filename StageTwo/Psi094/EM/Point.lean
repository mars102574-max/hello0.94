import Psi094.EM.Head

namespace Psi094.EM
open Complex Finset Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.OSFFTSincNarrow Buthe.Opt.OSFFTSincBridge
open Psi094.Interp Psi094.Interp.Cache
set_option autoImplicit false
set_option maxHeartbeats 650000

def Ready (c : OSWindowCert) : Prop :=
  c.hNum = stride ∧ c.tShift = 20 ∧ 1 ≤ c.ν ∧ c.ν ≤ 80000

def origin (c : OSWindowCert) (m : Nat) := Nat.add c.t0Num (Nat.mul m stride)

def lift80 (x : Nat) := x * 2^60

lemma lift_real (x : Nat) : sfrac false (lift80 x) (2^80) = (x:ℝ)/((2^20:ℕ):ℝ) := by
  rw [sfrac_false_div,lift80,show (2^80:ℕ) = 2^20*2^60 by decide,
      Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (by positivity : ((2^60:ℕ):ℝ) ≠ 0)]

def head (c : OSWindowCert) (eps : Nat) (lg : F128) (x : Nat) (a : Run) :
    Option C128 :=
  let o := Nat.sub x (origin c a.1)
  let z := valueAt o a.2
  if Nat.ble (origin c a.1) x && accepts o (common o) (propose o (common o)) a.2 z
    then unrotate lg (lift80 x) z (allowance eps) else none

theorem head_ok {c : OSWindowCert} {eps x : Nat} {lg : F128} {a : Run} {v : C128}
    (hc : Ready c) (hl : lg.Encloses (Real.log (c.ν:ℝ)))
    (hs : ∀ (j : Nat) (hj : j < a.2.length), sampleOK c eps (a.1+j) (a.2[j]'hj))
    (hok : head c eps lg x a = some v) :
    v.Encloses (BSN.headSumC (1/2 + I * (sfrac false (lift80 x) (2^80):ℝ)) (c.ν+1)) := by
  obtain ⟨hh,he,h1,h2⟩ := hc
  unfold head at hok
  dsimp only at hok
  split at hok
  · rename_i hk
    simp only [Bool.and_eq_true,Nat.ble_eq] at hk
    obtain ⟨hb,hk⟩ := hk
    refine unrotate_ok hl ?_ hok
    have hlen := (accepts_sound hk).1
    rw [lift_real]
    apply accurate h1 h2 hk
    intro j hj
    have hj' : j < a.2.length := hlen.symm ▸ Finset.mem_range.mp hj
    have hv : samples a.2 j = cn48Val (a.2[j]'hj') := by
      simp [samples,sample,List.getD,hj']
    have ht : (x:ℝ) / ((2^20:ℕ):ℝ) +
        offset (shift (Nat.sub x (origin c a.1))) gap j =
        (c.t0Num:ℝ)/((2^c.tShift:Nat):ℝ) +
          ((a.1+j:Nat):ℝ)*((c.hNum:ℝ)/((2^c.tShift:Nat):ℝ)) := by
      rw [offset,shift,nat_sub_eq,Nat.cast_sub hb,hh,he,show (2^20:Nat) = den by decide]
      simp only [origin,nat_add_eq,nat_mul_eq,Nat.cast_add,Nat.cast_mul,gap]
      ring
    rw [hv,ht]
    exact hs j hj'
  · cases hok

#print axioms head_ok
end Psi094.EM
