import Psi094.Omit.Bounded
import Psi094.Corridor.Rational

/-! Pass from any incomplete sum to the explicit formula without
invoking a full list at its upper endpoint. The contour cost is the
same one checked for the complete-table route. -/
namespace Psi094.Omit
open Buthe Buthe.Opt.Stage3BandlimitedMain Buthe.Opt.Stage3BandlimitedCert
open Psi094.Tail (approx_psi)
open Psi094.Corridor (Controls contour costs)
open Psi094.Weight (piC demand frozen tilt sweep split_sweep)
open Psi094.Continuous (side)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem sides_of_demand {H x B : ℝ} {bs : List ZeroBox} (h : demand H bs x ≤ B) :
    Real.sqrt x * (piC/H) - side H piC bs (Real.log x) ≤ B ∧
    Real.sqrt x * (piC/H) + side H (-piC) bs (Real.log x) ≤ B := by
  obtain ⟨u,v⟩ := split_sweep H (Real.log x) bs
  unfold demand at h
  rw [side,side,u,v]
  constructor
  · linarith only [h,neg_le_abs (sweep H (Real.log x) bs (frozen 0 H))]
  · linarith only [h,le_abs_self (sweep H (Real.log x) bs (frozen 0 H))]

def Fits (l u H : ℕ) (B d : ℝ) : Prop :=
  ∀ {xs : List ZeroBox}, Bounded H H xs d → Controls l u H xs B → Buthe.PsiBoundOn l u

variable {l u H s t : ℕ} {B d e : ℝ}

theorem region (hl : 4294967296 ≤ l) (hu : u ≤ 10^19)
    (h0 : 0 < s) (hs : s^2 ≤ l) (ht : u ≤ t^2)
    (hh : 200 ≤ H) (hm : H ≤ 40000000000)
    (hc : contour s t H + d + B ≤ 47/50) : Fits l u H B d := by
  intro xs hv hb
  have hH : 200 ≤ (H:ℝ) := by exact_mod_cast hh
  have hH' : (H:ℝ) ≤ 40000000000 := by exact_mod_cast hm
  have ht' : Real.log (u:ℝ) ≤ 44 := by
    by_cases hu0 : u = 0
    · simp [hu0]
    exact Corridor.log_stop (by positivity) (by exact_mod_cast hu)
  refine approx_psi hH (Bounded.approx hv ht') (by omega) ?_
  intro x hxl hxu
  have hl' : (4294967296:ℝ) ≤ x := le_trans (by exact_mod_cast hl) hxl.le
  have hu' : x ≤ ((10^19:ℕ):ℝ) := le_trans hxu (by exact_mod_cast hu)
  have hsl : (s:ℝ) ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by positivity) (by linarith)).mpr
    exact le_trans (by exact_mod_cast hs) hxl.le
  have htu : Real.sqrt x ≤ (t:ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    exact le_trans hxu (by exact_mod_cast ht)
  have he := Corridor.error hl' hu' (by linarith : 0 < (H:ℝ)) hH'
    (by exact_mod_cast h0) hsl htu
  obtain ⟨hp,hn⟩ := sides_of_demand (hb x hxl hxu)
  obtain ⟨sp,sn⟩ := Corridor.shifts hH
  have sp' := mul_le_mul_of_nonneg_left sp (Real.sqrt_nonneg x)
  have sn' := mul_le_mul_of_nonneg_left sn (Real.sqrt_nonneg x)
  dsimp only
  constructor
  · linarith only [hc,he,hp,sp']
  · linarith only [hc,he,hn,sn']

def price (s t H b k : ℕ) : ℚ :=
  2/(s:ℚ) + (15600000*t+186400)/(H:ℚ)^2 + 3120000000000/(4294967296:ℚ)^2 +
    k/1000000 + b/1000000

theorem paid {b k : ℕ} (hl : 4294967296 ≤ l) (hu : u ≤ 10^19)
    (h0 : 0 < s) (hs : s^2 ≤ l) (ht : u ≤ t^2)
    (hh : 200 ≤ H) (hm : H ≤ 40000000000)
    (hc : price s t H b k ≤ 47/50) :
    Fits l u H (Profile.quota b) (Profile.quota k) := by
  apply region hl hu h0 hs ht hh hm
  have hv := (Rat.cast_le (K:=ℝ)).mpr hc
  unfold price at hv
  push_cast at hv
  exact hv

#print axioms region
#print axioms paid
end
end Psi094.Omit

