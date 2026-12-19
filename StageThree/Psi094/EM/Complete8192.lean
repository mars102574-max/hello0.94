import Psi094.EM.Complete4096
import Psi094.EM.Limit8192
import Psi094.EM.F4096.ClosedWindow
import Psi094.EM.F4188.ClosedWindow
import Psi094.EM.F4280.ClosedWindow
import Psi094.EM.F4372.ClosedWindow
import Psi094.EM.F4464.ClosedWindow
import Psi094.EM.F4556.ClosedWindow
import Psi094.EM.F4648.ClosedWindow
import Psi094.EM.F4740.ClosedWindow
import Psi094.EM.F4832.ClosedWindow
import Psi094.EM.F4924.ClosedWindow
import Psi094.EM.F5016.ClosedWindow
import Psi094.EM.F5108.ClosedWindow
import Psi094.EM.F5200.ClosedWindow
import Psi094.EM.F5292.ClosedWindow
import Psi094.EM.F5384.ClosedWindow
import Psi094.EM.F5476.ClosedWindow
import Psi094.EM.F5568.ClosedWindow
import Psi094.EM.F5660.ClosedWindow
import Psi094.EM.F5752.ClosedWindow
import Psi094.EM.F5844.ClosedWindow
import Psi094.EM.F5936.ClosedWindow
import Psi094.EM.F6028.ClosedWindow
import Psi094.EM.F6120.ClosedWindow
import Psi094.EM.F6212.ClosedWindow
import Psi094.EM.F6304.ClosedWindow
import Psi094.EM.F6396.ClosedWindow
import Psi094.EM.F6488.ClosedWindow
import Psi094.EM.F6580.ClosedWindow
import Psi094.EM.F6672.ClosedWindow
import Psi094.EM.F6764.ClosedWindow
import Psi094.EM.F6856.ClosedWindow
import Psi094.EM.F6948.ClosedWindow
import Psi094.EM.F7040.ClosedWindow
import Psi094.EM.F7132.ClosedWindow
import Psi094.EM.F7224.ClosedWindow
import Psi094.EM.F7316.ClosedWindow
import Psi094.EM.F7408.ClosedWindow
import Psi094.EM.F7500.ClosedWindow
import Psi094.EM.F7592.ClosedWindow
import Psi094.EM.F7684.ClosedWindow
import Psi094.EM.F7776.ClosedWindow
import Psi094.EM.F7868.ClosedWindow
import Psi094.EM.F7960.ClosedWindow
import Psi094.EM.F8052.ClosedWindow
import Psi094.EM.F8144.ClosedWindow

namespace Psi094.EM.At8192
open Buthe Buthe.StageTwo Buthe.Opt.OneShotZeroBracket Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.Stage3BandlimitedWeighted Psi094.Midpoint
open Generated.Psi094.EM
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 131072

def rows8192 := (((((F4096.ClosedWindow.raw ++ F4188.ClosedWindow.raw) ++ (F4280.ClosedWindow.raw ++ (F4372.ClosedWindow.raw ++ F4464.ClosedWindow.raw))) ++ ((F4556.ClosedWindow.raw ++ (F4648.ClosedWindow.raw ++ F4740.ClosedWindow.raw)) ++ (F4832.ClosedWindow.raw ++ (F4924.ClosedWindow.raw ++ F5016.ClosedWindow.raw)))) ++ (((F5108.ClosedWindow.raw ++ F5200.ClosedWindow.raw) ++ (F5292.ClosedWindow.raw ++ (F5384.ClosedWindow.raw ++ F5476.ClosedWindow.raw))) ++ ((F5568.ClosedWindow.raw ++ (F5660.ClosedWindow.raw ++ F5752.ClosedWindow.raw)) ++ (F5844.ClosedWindow.raw ++ (F5936.ClosedWindow.raw ++ F6028.ClosedWindow.raw))))) ++ ((((F6120.ClosedWindow.raw ++ F6212.ClosedWindow.raw) ++ (F6304.ClosedWindow.raw ++ (F6396.ClosedWindow.raw ++ F6488.ClosedWindow.raw))) ++ ((F6580.ClosedWindow.raw ++ (F6672.ClosedWindow.raw ++ F6764.ClosedWindow.raw)) ++ (F6856.ClosedWindow.raw ++ (F6948.ClosedWindow.raw ++ F7040.ClosedWindow.raw)))) ++ (((F7132.ClosedWindow.raw ++ (F7224.ClosedWindow.raw ++ F7316.ClosedWindow.raw)) ++ (F7408.ClosedWindow.raw ++ (F7500.ClosedWindow.raw ++ F7592.ClosedWindow.raw))) ++ ((F7684.ClosedWindow.raw ++ (F7776.ClosedWindow.raw ++ F7868.ClosedWindow.raw)) ++ (F7960.ClosedWindow.raw ++ (F8052.ClosedWindow.raw ++ F8144.ClosedWindow.raw))))))
def boxes4476 := rows8192.map (wideBoxOfRat unit20)
def list8192 := list4096 ++ boxes4476

theorem all_gains : ∀ p ∈ rows8192, HasRoot p := (join (join (join (join (join F4096.ClosedWindow.gains F4188.ClosedWindow.gains) (join F4280.ClosedWindow.gains (join F4372.ClosedWindow.gains F4464.ClosedWindow.gains))) (join (join F4556.ClosedWindow.gains (join F4648.ClosedWindow.gains F4740.ClosedWindow.gains)) (join F4832.ClosedWindow.gains (join F4924.ClosedWindow.gains F5016.ClosedWindow.gains)))) (join (join (join F5108.ClosedWindow.gains F5200.ClosedWindow.gains) (join F5292.ClosedWindow.gains (join F5384.ClosedWindow.gains F5476.ClosedWindow.gains))) (join (join F5568.ClosedWindow.gains (join F5660.ClosedWindow.gains F5752.ClosedWindow.gains)) (join F5844.ClosedWindow.gains (join F5936.ClosedWindow.gains F6028.ClosedWindow.gains))))) (join (join (join (join F6120.ClosedWindow.gains F6212.ClosedWindow.gains) (join F6304.ClosedWindow.gains (join F6396.ClosedWindow.gains F6488.ClosedWindow.gains))) (join (join F6580.ClosedWindow.gains (join F6672.ClosedWindow.gains F6764.ClosedWindow.gains)) (join F6856.ClosedWindow.gains (join F6948.ClosedWindow.gains F7040.ClosedWindow.gains)))) (join (join (join F7132.ClosedWindow.gains (join F7224.ClosedWindow.gains F7316.ClosedWindow.gains)) (join F7408.ClosedWindow.gains (join F7500.ClosedWindow.gains F7592.ClosedWindow.gains))) (join (join F7684.ClosedWindow.gains (join F7776.ClosedWindow.gains F7868.ClosedWindow.gains)) (join F7960.ClosedWindow.gains (join F8052.ClosedWindow.gains F8144.ClosedWindow.gains))))))

theorem upper8192 : ZetaWindow.count ((4096:ℕ):ℝ) ((8192:ℕ):ℝ) ≤ 4476 := by
  have ht := count_to_8192
  rw [← ZetaWindow.count_append (by norm_num : (0:ℝ) ≤ 4096)
      (by norm_num : (4096:ℝ) ≤ 8192),exact4096] at ht
  norm_num
  omega

theorem certified : Segment (2/1048576) 4096 8192 boxes4476 ∧
    ZetaWindow.count ((4096:ℕ):ℝ) ((8192:ℕ):ℝ) = 4476 := by
  have hh := sealSegment (l:=4096) (u:=8192) (k:=2) (xs:=rows8192)
    (by decide) (by decide +kernel) all_gains upper8192 (by decide +kernel)
  unfold boxes4476
  simpa only [unit20,Nat.cast_ofNat,show (2^20:ℕ) = 1048576 by decide] using hh

theorem segment4476 : Segment (2/1048576) 4096 8192 boxes4476 := certified.1

theorem narrow8192 : ValidWideZeroList 0 8192 list8192 ∧
    ∀ b ∈ list8192, Fine (2/1048576) b := by
  rw [list8192,list4096,List.append_assoc]
  exact join2000 (segment2056.append segment4476)

theorem length8192 : list8192.length = 8049 := by decide +kernel

theorem exact8192 : ZetaWindow.count 0 8192 = 8049 := by
  have hp : ZetaWindow.count 0 4096 = 3573 :=
    exact4096
  have hs : ZetaWindow.count 4096 8192 = 4476 := by simpa only [Nat.cast_ofNat] using certified.2
  rw [← ZetaWindow.count_append (by norm_num : (0:ℝ) ≤ 4096)
      (by norm_num : (4096:ℝ) ≤ 8192),hp,hs]

#print axioms narrow8192
#print axioms length8192
#print axioms exact8192
end Psi094.EM.At8192
