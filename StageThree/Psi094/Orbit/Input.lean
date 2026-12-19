import Psi094.EM.EndToEnd
import Psi094.Orbit.Pilot

/-! Direct, order-preserving comparison with the certified zero intervals.
The list of integer frequencies is allowed only through this exact test. -/
namespace Psi094.Orbit.Pilot
open Data Buthe Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedMain
open Psi094.EM
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def stamp (b : ZeroBox) : ℚ × ℕ := ((b.lower+b.upper)*(2^80), b.multiplicity)
def tag (g : ℕ) : ℚ × ℕ := (g,1)

theorem same : list2000.map stamp = numerators.map tag := by decide +kernel

theorem mid_exact {b : ZeroBox} {g : ℕ} (h : stamp b = tag g) :
    boxMid b = freq low g ∧ b.multiplicity = 1 := by
  rw [stamp,tag,Prod.mk.injEq] at h
  refine ⟨?_,h.2⟩
  have hr := congrArg (fun q : ℚ => (q:ℝ)) h.1
  simp only [boxMid,freq,low]
  push_cast at hr ⊢
  linarith

theorem bounds {g : ℕ} (hg : g ∈ numerators) : 14 ≤ freq low g ∧ freq low g ≤ 2000 := by
  have hh := List.all_eq_true.mp ranges g hg
  rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at hh
  rw [show freq low g = g/(2:ℝ)^81 by norm_num [freq,low]]
  exact ⟨(le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hh.1),
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hh.2)⟩

#print axioms same
#print axioms mid_exact
end Psi094.Orbit.Pilot
