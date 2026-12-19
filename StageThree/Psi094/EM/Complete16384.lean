import Psi094.EM.Complete8192
import Psi094.EM.Limit16384
import Psi094.EM.G8192.ClosedWindow
import Psi094.EM.G8284.ClosedWindow
import Psi094.EM.G8376.ClosedWindow
import Psi094.EM.G8468.ClosedWindow
import Psi094.EM.G8560.ClosedWindow
import Psi094.EM.G8652.ClosedWindow
import Psi094.EM.G8744.ClosedWindow
import Psi094.EM.G8836.ClosedWindow
import Psi094.EM.G8928.ClosedWindow
import Psi094.EM.G9020.ClosedWindow
import Psi094.EM.G9112.ClosedWindow
import Psi094.EM.G9204.ClosedWindow
import Psi094.EM.G9296.ClosedWindow
import Psi094.EM.G9388.ClosedWindow
import Psi094.EM.G9480.ClosedWindow
import Psi094.EM.G9572.ClosedWindow
import Psi094.EM.G9664.ClosedWindow
import Psi094.EM.G9756.ClosedWindow
import Psi094.EM.G9848.ClosedWindow
import Psi094.EM.G9940.ClosedWindow
import Psi094.EM.G10032.ClosedWindow
import Psi094.EM.G10124.ClosedWindow
import Psi094.EM.G10216.ClosedWindow
import Psi094.EM.G10308.ClosedWindow
import Psi094.EM.G10400.ClosedWindow
import Psi094.EM.G10492.ClosedWindow
import Psi094.EM.G10584.ClosedWindow
import Psi094.EM.G10676.ClosedWindow
import Psi094.EM.G10768.ClosedWindow
import Psi094.EM.G10860.ClosedWindow
import Psi094.EM.G10952.ClosedWindow
import Psi094.EM.G11044.ClosedWindow
import Psi094.EM.G11136.ClosedWindow
import Psi094.EM.G11228.ClosedWindow
import Psi094.EM.G11320.ClosedWindow
import Psi094.EM.G11412.ClosedWindow
import Psi094.EM.G11504.ClosedWindow
import Psi094.EM.G11596.ClosedWindow
import Psi094.EM.G11688.ClosedWindow
import Psi094.EM.G11780.ClosedWindow
import Psi094.EM.G11872.ClosedWindow
import Psi094.EM.G11964.ClosedWindow
import Psi094.EM.G12056.ClosedWindow
import Psi094.EM.G12148.ClosedWindow
import Psi094.EM.G12240.ClosedWindow
import Psi094.EM.G12332.ClosedWindow
import Psi094.EM.G12424.ClosedWindow
import Psi094.EM.G12516.ClosedWindow
import Psi094.EM.G12608.ClosedWindow
import Psi094.EM.G12700.ClosedWindow
import Psi094.EM.G12792.ClosedWindow
import Psi094.EM.G12884.ClosedWindow
import Psi094.EM.G12976.ClosedWindow
import Psi094.EM.G13068.ClosedWindow
import Psi094.EM.G13160.ClosedWindow
import Psi094.EM.G13252.ClosedWindow
import Psi094.EM.G13344.ClosedWindow
import Psi094.EM.G13436.ClosedWindow
import Psi094.EM.G13528.ClosedWindow
import Psi094.EM.G13620.ClosedWindow
import Psi094.EM.G13712.ClosedWindow
import Psi094.EM.G13804.ClosedWindow
import Psi094.EM.G13896.ClosedWindow
import Psi094.EM.G13988.ClosedWindow
import Psi094.EM.G14080.ClosedWindow
import Psi094.EM.G14172.ClosedWindow
import Psi094.EM.G14264.ClosedWindow
import Psi094.EM.G14356.ClosedWindow
import Psi094.EM.G14448.ClosedWindow
import Psi094.EM.G14540.ClosedWindow
import Psi094.EM.G14632.ClosedWindow
import Psi094.EM.G14724.ClosedWindow
import Psi094.EM.G14816.ClosedWindow
import Psi094.EM.G14908.ClosedWindow
import Psi094.EM.G15000.ClosedWindow
import Psi094.EM.G15092.ClosedWindow
import Psi094.EM.G15184.ClosedWindow
import Psi094.EM.G15276.ClosedWindow
import Psi094.EM.G15368.ClosedWindow
import Psi094.EM.G15460.ClosedWindow
import Psi094.EM.G15552.ClosedWindow
import Psi094.EM.G15644.ClosedWindow
import Psi094.EM.G15736.ClosedWindow
import Psi094.EM.G15828.ClosedWindow
import Psi094.EM.G15920.ClosedWindow
import Psi094.EM.G16012.ClosedWindow
import Psi094.EM.G16104.ClosedWindow
import Psi094.EM.G16196.ClosedWindow
import Psi094.EM.G16290.ClosedWindow

namespace Psi094.EM.At16384
open Buthe Buthe.StageTwo Buthe.Opt.OneShotZeroBracket Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.Stage3BandlimitedWeighted Psi094.Midpoint Psi094.EM.At8192
open Generated.Psi094.EM
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 131072

def rows16384 := ((((((G8192.ClosedWindow.raw ++ G8284.ClosedWindow.raw) ++ (G8376.ClosedWindow.raw ++ (G8468.ClosedWindow.raw ++ G8560.ClosedWindow.raw))) ++ ((G8652.ClosedWindow.raw ++ (G8744.ClosedWindow.raw ++ G8836.ClosedWindow.raw)) ++ (G8928.ClosedWindow.raw ++ (G9020.ClosedWindow.raw ++ G9112.ClosedWindow.raw)))) ++ (((G9204.ClosedWindow.raw ++ G9296.ClosedWindow.raw) ++ (G9388.ClosedWindow.raw ++ (G9480.ClosedWindow.raw ++ G9572.ClosedWindow.raw))) ++ ((G9664.ClosedWindow.raw ++ (G9756.ClosedWindow.raw ++ G9848.ClosedWindow.raw)) ++ (G9940.ClosedWindow.raw ++ (G10032.ClosedWindow.raw ++ G10124.ClosedWindow.raw))))) ++ ((((G10216.ClosedWindow.raw ++ G10308.ClosedWindow.raw) ++ (G10400.ClosedWindow.raw ++ (G10492.ClosedWindow.raw ++ G10584.ClosedWindow.raw))) ++ ((G10676.ClosedWindow.raw ++ (G10768.ClosedWindow.raw ++ G10860.ClosedWindow.raw)) ++ (G10952.ClosedWindow.raw ++ (G11044.ClosedWindow.raw ++ G11136.ClosedWindow.raw)))) ++ (((G11228.ClosedWindow.raw ++ G11320.ClosedWindow.raw) ++ (G11412.ClosedWindow.raw ++ (G11504.ClosedWindow.raw ++ G11596.ClosedWindow.raw))) ++ ((G11688.ClosedWindow.raw ++ (G11780.ClosedWindow.raw ++ G11872.ClosedWindow.raw)) ++ (G11964.ClosedWindow.raw ++ (G12056.ClosedWindow.raw ++ G12148.ClosedWindow.raw)))))) ++ (((((G12240.ClosedWindow.raw ++ G12332.ClosedWindow.raw) ++ (G12424.ClosedWindow.raw ++ (G12516.ClosedWindow.raw ++ G12608.ClosedWindow.raw))) ++ ((G12700.ClosedWindow.raw ++ (G12792.ClosedWindow.raw ++ G12884.ClosedWindow.raw)) ++ (G12976.ClosedWindow.raw ++ (G13068.ClosedWindow.raw ++ G13160.ClosedWindow.raw)))) ++ (((G13252.ClosedWindow.raw ++ G13344.ClosedWindow.raw) ++ (G13436.ClosedWindow.raw ++ (G13528.ClosedWindow.raw ++ G13620.ClosedWindow.raw))) ++ ((G13712.ClosedWindow.raw ++ (G13804.ClosedWindow.raw ++ G13896.ClosedWindow.raw)) ++ (G13988.ClosedWindow.raw ++ (G14080.ClosedWindow.raw ++ G14172.ClosedWindow.raw))))) ++ ((((G14264.ClosedWindow.raw ++ G14356.ClosedWindow.raw) ++ (G14448.ClosedWindow.raw ++ (G14540.ClosedWindow.raw ++ G14632.ClosedWindow.raw))) ++ ((G14724.ClosedWindow.raw ++ (G14816.ClosedWindow.raw ++ G14908.ClosedWindow.raw)) ++ (G15000.ClosedWindow.raw ++ (G15092.ClosedWindow.raw ++ G15184.ClosedWindow.raw)))) ++ (((G15276.ClosedWindow.raw ++ (G15368.ClosedWindow.raw ++ G15460.ClosedWindow.raw)) ++ (G15552.ClosedWindow.raw ++ (G15644.ClosedWindow.raw ++ G15736.ClosedWindow.raw))) ++ ((G15828.ClosedWindow.raw ++ (G15920.ClosedWindow.raw ++ G16012.ClosedWindow.raw)) ++ (G16104.ClosedWindow.raw ++ (G16196.ClosedWindow.raw ++ G16290.ClosedWindow.raw)))))))
def boxes9856 := rows16384.map (wideBoxOfRat unit20)
def list16384 := list8192 ++ boxes9856

theorem all_gains : ∀ p ∈ rows16384, HasRoot p := (join (join (join (join (join (join G8192.ClosedWindow.gains G8284.ClosedWindow.gains) (join G8376.ClosedWindow.gains (join G8468.ClosedWindow.gains G8560.ClosedWindow.gains))) (join (join G8652.ClosedWindow.gains (join G8744.ClosedWindow.gains G8836.ClosedWindow.gains)) (join G8928.ClosedWindow.gains (join G9020.ClosedWindow.gains G9112.ClosedWindow.gains)))) (join (join (join G9204.ClosedWindow.gains G9296.ClosedWindow.gains) (join G9388.ClosedWindow.gains (join G9480.ClosedWindow.gains G9572.ClosedWindow.gains))) (join (join G9664.ClosedWindow.gains (join G9756.ClosedWindow.gains G9848.ClosedWindow.gains)) (join G9940.ClosedWindow.gains (join G10032.ClosedWindow.gains G10124.ClosedWindow.gains))))) (join (join (join (join G10216.ClosedWindow.gains G10308.ClosedWindow.gains) (join G10400.ClosedWindow.gains (join G10492.ClosedWindow.gains G10584.ClosedWindow.gains))) (join (join G10676.ClosedWindow.gains (join G10768.ClosedWindow.gains G10860.ClosedWindow.gains)) (join G10952.ClosedWindow.gains (join G11044.ClosedWindow.gains G11136.ClosedWindow.gains)))) (join (join (join G11228.ClosedWindow.gains G11320.ClosedWindow.gains) (join G11412.ClosedWindow.gains (join G11504.ClosedWindow.gains G11596.ClosedWindow.gains))) (join (join G11688.ClosedWindow.gains (join G11780.ClosedWindow.gains G11872.ClosedWindow.gains)) (join G11964.ClosedWindow.gains (join G12056.ClosedWindow.gains G12148.ClosedWindow.gains)))))) (join (join (join (join (join G12240.ClosedWindow.gains G12332.ClosedWindow.gains) (join G12424.ClosedWindow.gains (join G12516.ClosedWindow.gains G12608.ClosedWindow.gains))) (join (join G12700.ClosedWindow.gains (join G12792.ClosedWindow.gains G12884.ClosedWindow.gains)) (join G12976.ClosedWindow.gains (join G13068.ClosedWindow.gains G13160.ClosedWindow.gains)))) (join (join (join G13252.ClosedWindow.gains G13344.ClosedWindow.gains) (join G13436.ClosedWindow.gains (join G13528.ClosedWindow.gains G13620.ClosedWindow.gains))) (join (join G13712.ClosedWindow.gains (join G13804.ClosedWindow.gains G13896.ClosedWindow.gains)) (join G13988.ClosedWindow.gains (join G14080.ClosedWindow.gains G14172.ClosedWindow.gains))))) (join (join (join (join G14264.ClosedWindow.gains G14356.ClosedWindow.gains) (join G14448.ClosedWindow.gains (join G14540.ClosedWindow.gains G14632.ClosedWindow.gains))) (join (join G14724.ClosedWindow.gains (join G14816.ClosedWindow.gains G14908.ClosedWindow.gains)) (join G15000.ClosedWindow.gains (join G15092.ClosedWindow.gains G15184.ClosedWindow.gains)))) (join (join (join G15276.ClosedWindow.gains (join G15368.ClosedWindow.gains G15460.ClosedWindow.gains)) (join G15552.ClosedWindow.gains (join G15644.ClosedWindow.gains G15736.ClosedWindow.gains))) (join (join G15828.ClosedWindow.gains (join G15920.ClosedWindow.gains G16012.ClosedWindow.gains)) (join G16104.ClosedWindow.gains (join G16196.ClosedWindow.gains G16290.ClosedWindow.gains)))))))

theorem upper16384 : ZetaWindow.count ((8192:ℕ):ℝ) ((16384:ℕ):ℝ) ≤ 9856 := by
  have ht := count_to_16384
  rw [← ZetaWindow.count_append (by norm_num : (0:ℝ) ≤ 8192)
      (by norm_num : (8192:ℝ) ≤ 16384),exact8192] at ht
  norm_num
  omega

theorem certified : Segment (2/1048576) 8192 16384 boxes9856 ∧
    ZetaWindow.count ((8192:ℕ):ℝ) ((16384:ℕ):ℝ) = 9856 := by
  have hh := sealSegment (l:=8192) (u:=16384) (k:=2) (xs:=rows16384)
    (by decide) (by decide +kernel) all_gains upper16384 (by decide +kernel)
  unfold boxes9856
  simpa only [unit20,Nat.cast_ofNat,show (2^20:ℕ) = 1048576 by decide] using hh

theorem segment9856 : Segment (2/1048576) 8192 16384 boxes9856 := certified.1

theorem narrow16384 : ValidWideZeroList 0 16384 list16384 ∧
    ∀ b ∈ list16384, Fine (2/1048576) b := by
  rw [list16384,list8192,list4096,List.append_assoc,List.append_assoc]
  exact join2000 (segment2056.append (segment4476.append segment9856))

theorem length16384 : list16384.length = 17905 := by decide +kernel

theorem exact16384 : ZetaWindow.count 0 16384 = 17905 := by
  have hp : ZetaWindow.count 0 8192 = 8049 :=
    exact8192
  have hs : ZetaWindow.count 8192 16384 = 9856 := by simpa only [Nat.cast_ofNat] using certified.2
  rw [← ZetaWindow.count_append (by norm_num : (0:ℝ) ≤ 8192)
      (by norm_num : (8192:ℝ) ≤ 16384),hp,hs]

#print axioms narrow16384
#print axioms length16384
#print axioms exact16384
end Psi094.EM.At16384
