import Psi094.Corridor.Offset
import Psi094.Omit.Region
import Psi094.Tail.Line

/-! The same zero-location and signed hypotheses as the original
theorem, with a line independent of x. -/
namespace Psi094.Omit.Offset
open Buthe Buthe.Opt.Stage3BandlimitedMain Buthe.Opt.Stage3BandlimitedCert
open Psi094.Corridor (Controls)
open Psi094.Weight (piC demand)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {l u H s t : ℕ} {B d e : ℝ}

theorem region (hl : 4294967296 ≤ l) (hu : u ≤ 10^19)
    (h0 : 0 < s) (hs : s^2 ≤ l) (ht : u ≤ t^2)
    (hh : 200 ≤ H) (hm : H ≤ 40000000000)
    {L C : ℝ} (hL : Real.log ((H:ℝ)+3) ≤ L)
    (hf : 11/10*Corridor.Offset.loss L+8 ≤ C)
    (hc : Corridor.Offset.contour s t H C + d + B ≤ 47/50) : Fits l u H B d := by
  intro xs hv hb
  have hH : 200 ≤ (H:ℝ) := by exact_mod_cast hh
  have hH' : (H:ℝ) ≤ 40000000000 := by exact_mod_cast hm
  have ht' : Real.log (u:ℝ) ≤ 44 := by
    by_cases hu0 : u = 0
    · simp [hu0]
    exact Corridor.log_stop (by positivity) (by exact_mod_cast hu)
  refine Tail.approx_line (σ:=Corridor.Offset.σ) (by norm_num [Corridor.Offset.σ])
    (by norm_num [Corridor.Offset.σ]) hH (Bounded.approx hv ht') (by omega) ?_
  intro x hxl hxu
  have hl' : (4294967296:ℝ) ≤ x := le_trans (by exact_mod_cast hl) hxl.le
  have hu' : x ≤ ((10^19:ℕ):ℝ) := le_trans hxu (by exact_mod_cast hu)
  have hsl : (s:ℝ) ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by positivity) (by linarith)).mpr
    exact le_trans (by exact_mod_cast hs) hxl.le
  have htu : Real.sqrt x ≤ (t:ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    exact le_trans hxu (by exact_mod_cast ht)
  have he := Corridor.Offset.error hl' hu' (by linarith : 0 < (H:ℝ)) hH'
    (by exact_mod_cast h0) hsl htu hL hf
  obtain ⟨hp,hn⟩ := sides_of_demand (hb x hxl hxu)
  obtain ⟨sp,sn⟩ := Corridor.shifts hH
  have sp' := mul_le_mul_of_nonneg_left sp (Real.sqrt_nonneg x)
  have sn' := mul_le_mul_of_nonneg_left sn (Real.sqrt_nonneg x)
  dsimp only
  constructor
  · linarith only [hc,he,hp,sp']
  · linarith only [hc,he,hn,sn']

def price (s t H C b k : ℕ) : ℚ :=
  2/(s:ℚ) + (C*(t:ℚ)+186400)/(H:ℚ)^2 + 3120000000000/(4294967296:ℚ)^2 +
    k/1000000 + b/1000000

theorem paid {b k C : ℕ} {L : ℝ} (hl : 4294967296 ≤ l) (hu : u ≤ 10^19)
    (h0 : 0 < s) (hs : s^2 ≤ l) (ht : u ≤ t^2)
    (hh : 200 ≤ H) (hm : H ≤ 40000000000)
    (hL : Real.log ((H:ℝ)+3) ≤ L) (hf : 11/10*Corridor.Offset.loss L+8 ≤ C)
    (hc : price s t H C b k ≤ 47/50) :
    Fits l u H (Profile.quota b) (Profile.quota k) := by
  apply region hl hu h0 hs ht hh hm hL hf
  have hv := (Rat.cast_le (K:=ℝ)).mpr hc
  unfold price at hv
  push_cast at hv
  exact hv

variable {b k : ℕ}

theorem low (hl : 4294967296 ≤ l) (hu : u ≤ 10^19)
    (h0 : 0 < s) (hs : s^2 ≤ l) (ht : u ≤ t^2)
    (hh : 200 ≤ H) (hm : H ≤ 50000000)
    (hc : price s t H 5500000 b k ≤ 47/50) :
    Fits l u H (Profile.quota b) (Profile.quota k) := by
  refine paid hl hu h0 hs ht hh (by omega) (L:=18) ?_ ?_ hc
  · exact Corridor.Offset.log_small (by exact_mod_cast (show 0 < H by omega)) (by exact_mod_cast hm)
  · exact_mod_cast Corridor.Offset.small

theorem high (hl : 4294967296 ≤ l) (hu : u ≤ 10^19)
    (h0 : 0 < s) (hs : s^2 ≤ l) (ht : u ≤ t^2)
    (hh : 200 ≤ H) (hm : H ≤ 40000000000)
    (hc : price s t H 6630000 b k ≤ 47/50) :
    Fits l u H (Profile.quota b) (Profile.quota k) := by
  refine paid hl hu h0 hs ht hh hm (L:=25) ?_ ?_ hc
  · exact Corridor.log_height (by exact_mod_cast (show 0 < H by omega)) (by exact_mod_cast hm)
  · exact_mod_cast Corridor.Offset.large

#print axioms low
#print axioms high
end
end Psi094.Omit.Offset

