import Psi094.Midpoint.Mass.Part00
import Psi094.Midpoint.Mass.Part01
import Psi094.Midpoint.Mass.Part02
import Psi094.Midpoint.Mass.Part03
import Psi094.Midpoint.Mass.Part04
import Psi094.Midpoint.Mass.Part05
import Psi094.Midpoint.Mass.Part06
import Psi094.Midpoint.Mass.Part07

namespace Psi094.Midpoint.Mass
open Psi094.Tail
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem area : Gap 1146 37500000000 35755741493 :=
  (Gap.add (Gap.add (Gap.add area00 area01) (Gap.add area02 area03)) (Gap.add (Gap.add area04 area05) (Gap.add area06 area07)))

private def start : Endpoint := ⟨1146, 747, 792, 12, 4⟩
private def stop : Endpoint := ⟨37500000000, 128376742738, 128376742783, 54, 9⟩
private theorem start_ok : start.check = true := by decide +kernel
private theorem stop_ok : stop.check = true := by decide +kernel

theorem upper : mass 37500000000 ≤ 38527289/1000000 := by
  have hl : 747 ≤ (positive 1146).card := (endpoint_count _ start_ok).1
  have hu : (positive 37500000000).card ≤ 128376742783 := (endpoint_count _ stop_ok).2
  refine (mass_upper hl hu area).trans ?_
  rw [mass_base]
  norm_num

theorem through {A : ℕ} (ha : A ≤ 37500000000) : mass A ≤ 38527289/1000000 :=
  (mass_mono ha).trans upper

#print axioms upper
end Psi094.Midpoint.Mass
