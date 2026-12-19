import Psi094.Corridor.Band

/-! Consolidate real division and casting in one lemma. All instances
then compare two exact rationals in the kernel. -/
namespace Psi094.Corridor
set_option autoImplicit false
set_option maxHeartbeats 500000

def priced (s t H b : ℕ) : ℚ :=
  2/(s:ℚ) + (15600000*t+186400)/(H:ℚ)^2 + 3120000000000/(4294967296:ℚ)^2 +
    (686/100)*(30/H + 7/1000000000) + (1/10^12 + 3697*(4/1048576)) + b/1000000

theorem rational {s t H b : ℕ} (h : priced s t H b ≤ 47/50) :
    costs s t H (4/1048576) + (b:ℝ)/1000000 ≤ 47/50 := by
  have hv := (Rat.cast_le (K:=ℝ)).mpr h
  unfold priced at hv
  push_cast at hv
  exact hv

theorem audit : costs 65536 100000 10000000 (4/1048576) + 910245/1000000 ≤ 47/50 :=
  rational (s:=65536) (t:=100000) (H:=10000000) (b:=910245) (by decide +kernel)

#print axioms audit
end Psi094.Corridor
