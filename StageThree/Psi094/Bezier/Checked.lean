import Psi094.Bezier.Kernel
import Psi094.Orbit.Total

namespace Psi094.Bezier
open Orbit.Pilot
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem run_sub {w k s n : Nat} (h : run w s n = true) (hl : s ≤ k) (hu : k < s+n) :
    cell w k = true := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [run,Bool.and_eq_true] at h
    by_cases he : k=s
    · exact he.symm ▸ h.1
    · exact ih (s:=s+1) h.2 (by omega) (by omega)

theorem batch0 : run total 0 296 = true := by decide +kernel
theorem batch1 : run total 296 296 = true := by decide +kernel
theorem batch2 : run total 592 296 = true := by decide +kernel
theorem batch3 : run total 888 296 = true := by decide +kernel
theorem batch4 : run total 1184 296 = true := by decide +kernel
theorem batch5 : run total 1480 296 = true := by decide +kernel
theorem batch6 : run total 1776 296 = true := by decide +kernel
theorem batch7 : run total 2072 296 = true := by decide +kernel
theorem batch8 : run total 2368 296 = true := by decide +kernel
theorem batch9 : run total 2664 296 = true := by decide +kernel
theorem batch10 : run total 2960 296 = true := by decide +kernel
theorem batch11 : run total 3256 296 = true := by decide +kernel
theorem batch12 : run total 3552 296 = true := by decide +kernel
theorem batch13 : run total 3848 296 = true := by decide +kernel
theorem batch14 : run total 4144 296 = true := by decide +kernel
theorem batch15 : run total 4440 296 = true := by decide +kernel

theorem checked (k : Nat) (hk : k < ncell) : cell total k = true := by
  unfold ncell at hk
  by_cases h0 : k < 296
  · exact run_sub batch0 (by omega) (by omega)
  by_cases h1 : k < 592
  · exact run_sub batch1 (by omega) (by omega)
  by_cases h2 : k < 888
  · exact run_sub batch2 (by omega) (by omega)
  by_cases h3 : k < 1184
  · exact run_sub batch3 (by omega) (by omega)
  by_cases h4 : k < 1480
  · exact run_sub batch4 (by omega) (by omega)
  by_cases h5 : k < 1776
  · exact run_sub batch5 (by omega) (by omega)
  by_cases h6 : k < 2072
  · exact run_sub batch6 (by omega) (by omega)
  by_cases h7 : k < 2368
  · exact run_sub batch7 (by omega) (by omega)
  by_cases h8 : k < 2664
  · exact run_sub batch8 (by omega) (by omega)
  by_cases h9 : k < 2960
  · exact run_sub batch9 (by omega) (by omega)
  by_cases h10 : k < 3256
  · exact run_sub batch10 (by omega) (by omega)
  by_cases h11 : k < 3552
  · exact run_sub batch11 (by omega) (by omega)
  by_cases h12 : k < 3848
  · exact run_sub batch12 (by omega) (by omega)
  by_cases h13 : k < 4144
  · exact run_sub batch13 (by omega) (by omega)
  by_cases h14 : k < 4440
  · exact run_sub batch14 (by omega) (by omega)
  exact run_sub batch15 (by omega) (by omega)

#print axioms checked
end Psi094.Bezier
