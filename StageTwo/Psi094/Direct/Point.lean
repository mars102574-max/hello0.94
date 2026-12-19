import Psi094.Interp.Accurate
import Psi094.Direct.Check

/-! Read a 16-sample certified stencil and return a new sample at a
rational point. Its error is independent of the ordinate and of the
index of the first sample, assuming the displayed grid parameters. -/
namespace Psi094.Direct.Poly
open Psi094.Interp
open Finset Buthe.StageTwo.Opt.OSBridge Buthe.StageTwo.Opt.OSKernel
open Buthe.Opt.OSFFTSincNarrow Psi094.Direct
set_option autoImplicit false
set_option maxHeartbeats 500000

def base (wa : SincWindowAnchor) (m : ℕ) : ℕ :=
  Nat.add wa.t0Num (Nat.mul m stride)

def propose (o : Nat) (p : ℤ) (j : Nat) : ℤ :=
  if p == 0 then (if δ o j == 0 then Int.ofNat D else 0)
  else raw o p j

def valueAt (o : Nat) (s : List CN48) : CN48 :=
  approx (propose o (common o)) s

def pointOK (wa : SincWindowAnchor) (x m : Nat) (s : List CN48) (z : CN48) : Bool :=
  Nat.beq wa.hNum stride && Nat.beq wa.den den && Nat.beq wa.tShift 20 &&
  Nat.ble (base wa m) x &&
  let o := Nat.sub x (base wa m)
  accepts o (common o) (propose o (common o)) s z

def Grid (wa : SincWindowAnchor) (m : Nat) (s : List CN48) : Prop :=
  ∀ j : Nat, ∀ hj : j < s.length,
    ‖cn48Val (s[j]'hj) - centeredMainPoly wa.ν
      (((wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) +
        ((m + j : Nat) : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)))‖ ≤
      (wa.epsGrid48 : ℝ) / Q48R

theorem pointOK_sound {wa : SincWindowAnchor} {x m : ℕ} {s : List CN48} {z : CN48}
    (hwa : wa.Valid) (hs : Grid wa m s) (hok : pointOK wa x m s z = true) :
    ‖cn48Val z - centeredMainPoly wa.ν ((x:ℝ) / ((2^wa.tShift:ℕ):ℝ))‖ ≤
      (allowance wa.epsGrid48 : ℝ) / Q48R := by
  simp only [pointOK,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨hh,_⟩,he⟩,hb⟩,hok⟩ := hok
  have hlen := (accepts_sound hok).1
  apply accurate hwa.hν1 hwa.hνMax hok
  intro j hj
  have hj' : j < s.length := hlen.symm ▸ Finset.mem_range.mp hj
  have hv : samples s j = cn48Val (s[j]'hj') := by simp [samples,sample,List.getD,hj']
  have ht : (x:ℝ) / ((2 ^ wa.tShift : Nat) : ℝ) +
        offset (shift (Nat.sub x (base wa m))) gap j =
      (wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ) +
        ((m + j : Nat) : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) := by
    rw [offset,shift,nat_sub_eq,Nat.cast_sub hb,hh,he,show (2^20:Nat) = den by decide]
    simp only [base,nat_add_eq,nat_mul_eq,Nat.cast_add,Nat.cast_mul,gap]
    ring
  rw [hv,ht]
  exact hs j hj'

/-- The analytic part of the phase and RS correction is unchanged. -/
def atTarget (wa : SincWindowAnchor) (x : Nat) : SincWindowAnchor :=
  {wa with t0Num := x, epsGrid48 := allowance wa.epsGrid48}

theorem atTarget_valid {wa : SincWindowAnchor} (hwa : wa.Valid) (x : ℕ) :
    (atTarget wa x).Valid :=
  ⟨hwa.hν1,hwa.hνMax,hwa.hh1,hwa.hdenPos,hwa.htShift,hwa.hWinOrd,hwa.hNyq,hwa.hT16,
   hwa.hFloor,hwa.hErrRS0,hwa.hTnqLe,hwa.hTnq,hwa.hRot,hwa.hP96,hwa.hLip⟩

def endpoint (wa : SincWindowAnchor) (x m : Nat) (s : List CN48)
    (err : Nat) (neg : Bool) : Bool :=
  let z := valueAt (Nat.sub x (base wa m)) s
  pointOK wa x m s z &&
    checkTouchNudgeEndpoint (atTarget wa x) 0 x 0 z err neg

theorem endpoint_sound {wa : SincWindowAnchor} {x m err : ℕ} {s : List CN48} {neg : Bool}
    (hwa : wa.Valid) (hs : Grid wa m s) (hok : endpoint wa x m s err neg = true) :
    if neg then Zeta.hardyZ ((x:ℝ) / (wa.den:ℝ)) < 0
    else 0 < Zeta.hardyZ ((x:ℝ) / (wa.den:ℝ)) := by
  simp only [endpoint,Bool.and_eq_true] at hok
  refine checkTouchNudgeEndpoint_sound (wa:=atTarget wa x) (atTarget_valid hwa x) ?_ hok.2
  simpa only [atTarget,Nat.cast_zero,zero_mul,add_zero] using pointOK_sound hwa hs hok.1

#print axioms endpoint_sound
end Psi094.Direct.Poly
