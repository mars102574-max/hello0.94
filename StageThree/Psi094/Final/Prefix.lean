import Direct300.Certification
import Psi094.Midpoint.Segment

namespace Psi094.Final
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt Buthe.Opt.OSFFTWithOAIRH
open Buthe.Opt.OneShotZeroBracket Buthe.Opt.Stage3ExplicitFormula
open Psi094.Shard Psi094.Midpoint
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure Initial (xs : List ZeroBox) : Prop where
  valid : ValidWideZeroList 0 16384 xs
  upper : ∀ z ∈ xs, z.upper ≤ ((16384:ℕ):ℚ)
  count : ZetaWindow.count 0 ((16384:ℕ):ℝ) = 17905

theorem Initial.of_segments {p q r s : List ZeroBox}
    (hp : Segment (2/1048576) 1146 2000 p)
    (hq : Segment (2/1048576) 2000 4096 q)
    (hr : Segment (2/1048576) 4096 8192 r)
    (hs : Segment (2/1048576) 8192 16384 s)
    (hn : ZetaWindow.count 0 16384 = 17905) :
    Initial ((((first1146 ++ p) ++ q) ++ r) ++ s) := by
  have hv := hp.append (hq.append (hr.append hs))
  simp only [List.append_assoc]
  refine ⟨(Midpoint.complete (by norm_num) hv).1, ?_, by simpa only [Nat.cast_ofNat] using hn⟩
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · have hu : z.upper ≤ ((1146:ℕ):ℚ) := by
      exact_mod_cast (certified_0_1146.fits z h).2
    exact hu.trans (by norm_num)
  · exact hv.upper z h

def table (xs : List ZeroBox) (rows : Psi094.Shard.Data) :=
  xs ++ rows.map (wideBoxOfRat Direct300.Fine.den)

end Psi094.Final
