import Psi094.Arc.Local
import Psi094.Profile.Input
import Psi094.Corridor.Band

/-! Consume a single, moving low-frequency bound across all ten heights.
The tests on the high-frequency remainder are separate for the two signs.
Neither the midpoint allowance nor the contour loss is charged twice. -/
namespace Psi094.Arc
open Buthe Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedMain
open Psi094.Weight Psi094.Tail Psi094.Continuous
open Psi094.Orbit (lead)
open Psi094.Corridor (Controls)
open Psi094.Profile (Input exactSum quota)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {H p x B : ℝ} {pre post : List ZeroBox} {k a l u N : ℕ} {cap : ℕ → ℕ}

theorem low_cost (inp : Input pre) (hh : 4096 ≤ H) (hp : |p| ≤ 4) (t : ℝ) :
    |side H p pre t - sweep H t pre lead| ≤ 42876/H := by
  have hc : ((positive 4096).card:ℝ) = (pre.map fun v => (v.multiplicity:ℝ)).sum := by
    rw [positive,card_pos_zerosUpTo_of_validWideZeroList inp.valid]
    simp [Function.comp_def]
  have h0 : 0 < H := by linarith
  refine (sweep_dist (a:=frozen p H) (b:=lead) (t:=t) h0.le
    (fun _ hg ht => Bezier.lead_dist hp h0 hg ht) pre).trans ?_
  rw [← hc,inp.cardinal]
  push_cast
  apply le_of_eq
  ring

def low (a : ℕ) (H : ℝ) := quota a + 589/1000000 + 42876/H

theorem low_side (inp : Input pre) (hh : 4096 ≤ H) (hp : |p| ≤ 4)
    (hc : Certified k a) (ht : Within k x) :
    |side H p pre (Real.log x)| ≤ low a H := by
  obtain ⟨y,hy,hu,ht⟩ := ht
  have he : sweep H (Real.log x) pre lead = exactSum (90112+k+y) := by
    rw [ht,site,inp.sweep_exact hh]
  have hm := hc y hy hu
  rw [← he] at hm
  have ht' := abs_sub_le (side H p pre (Real.log x)) (sweep H (Real.log x) pre lead) 0
  rw [sub_zero,sub_zero] at ht'
  unfold low
  linarith only [low_cost inp hh hp (Real.log x),hm,ht']

theorem side_append (H p t : ℝ) (xs ys : List ZeroBox) :
    side H p (xs++ys) t = side H p xs t + side H p ys t := by
  simp only [side,sweep,List.map_append,List.sum_append,mul_add]

def budget (B H x : ℝ) (a : ℕ) := B - Real.sqrt x*(piC/H) - low a H

def Remaining (cap : ℕ → ℕ) (l u N : ℕ) (post : List ZeroBox) (B : ℝ) : Prop :=
  ∀ x : ℝ, (l:ℝ) < x → x ≤ (u:ℝ) → ∀ k : ℕ, k < ncell → Within k x →
    -side N piC post (Real.log x) ≤ budget B N x (cap k) ∧
    side N (-piC) post (Real.log x) ≤ budget B N x (cap k)

theorem controls (inp : Input pre) (henv : Envelope cap)
    (hl : 4294967296 ≤ l) (hu : u ≤ 10^19) (hh : 4096 ≤ N)
    (h : Remaining cap l u N post B) : Controls l u N (pre++post) B := by
  intro x hx hy
  obtain ⟨k,hk,ht⟩ := locate (lt_of_le_of_lt (by exact_mod_cast hl) hx)
    (hy.trans (by exact_mod_cast hu))
  obtain ⟨ha,hb⟩ := h x hx hy k hk ht
  unfold budget at ha hb
  have hn : 4096 ≤ (N:ℝ) := by exact_mod_cast hh
  have hp := low_side inp hn (by norm_num [piC] : |piC| ≤ 4) (henv k hk) ht
  have hm := low_side inp hn (by norm_num [piC] : |-piC| ≤ 4) (henv k hk) ht
  apply demand_of_sides
  · rw [side_append]
    linarith only [(abs_le.mp hp).1,ha]
  · rw [side_append]
    linarith only [(abs_le.mp hm).2,hb]

#print axioms low_side
#print axioms controls
end
end Psi094.Arc
