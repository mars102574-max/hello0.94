import Psi094.Tail.Base
import Opt.Stage2TopWindowGlue

/-! Prefix counts at a chosen height using one empty Turing step on each
    side. No individual zero witnesses, initial counts or zero files enter
    the soundness proof. Indices account for analytic multiplicity. -/
namespace Psi094.Tail
open Complex Buthe Buthe.StageTwo Buthe.StageTwo.Opt Buthe.StageTwo.FastStage2
open Buthe.Opt.Stage3ContourBounds Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.OAIRHBridge
open Buthe.Opt.Stage2TopWindowGlue OAI.NumberTheory.ExtendedRiemannHypothesis
open Native Enclosure

set_option maxHeartbeats 600000

def smooth (u v : Nat) : Nat := 2^u * 3^v

def anchor (u v : Nat) : ThetaAnchor :=
  { u0 := F128.ofInt (smooth u v)
    invU0 := F128.ofRat false 1 (smooth u v)
    logU0 := (log2F.smul u).add (log3F.smul v) }

theorem anchor_valid (u v : Nat) : (anchor u v).Valid := by
  have hu : (smooth u v : ℝ) = (2:ℝ)^u * (3:ℝ)^v := by unfold smooth; push_cast; rfl
  have hp : 0 < smooth u v := by unfold smooth; positivity
  have hs := F128.add_encloses (F128.smul_encloses (u : ℤ) log2F_encloses)
    (F128.smul_encloses (v : ℤ) log3F_encloses)
  have hl : (u:ℝ) * Real.log 2 + (v:ℝ) * Real.log 3 = Real.log (smooth u v : ℝ) := by
    rw [hu, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  refine ⟨⟨(smooth u v : ℝ), by exact_mod_cast hp,
    by simpa [anchor] using F128.ofInt_encloses (smooth u v), ?_, ?_⟩⟩
  · simpa [anchor, sfrac_false_div] using F128.ofRat_encloses (b := smooth u v) hp false (a := 1)
  · rw [← hl]
    simpa [anchor] using hs

structure Endpoint where
  t : Nat
  lo : Nat
  hi : Nat
  u : Nat
  v : Nat
  deriving Inhabited

def Endpoint.check (e : Endpoint) : Bool :=
  Nat.ble 1 e.t &&
    checkTuringLowerGains (anchor e.u e.v) 1 (e.t-1) e.t e.lo [⟨e.t, []⟩] &&
    checkTuringUpperGains (anchor e.u e.v) 1 (e.t+1) e.hi [⟨e.t+2, []⟩]

noncomputable section

def positive (t : Nat) := (zerosUpTo t).filter fun i => 0 < (riemannXiZeros i).im
def strictPrefix (t : Nat) := (positive t).filter fun i => (riemannXiZeros i).im < (t:ℝ)

theorem mem_positive {t : Nat} {i : RiemannXiZerosIndex} :
    i ∈ positive t ↔ 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im ≤ (t:ℝ) := by
  rw [positive, Finset.mem_filter, mem_zerosUpTo]
  exact ⟨fun ⟨ha,hp⟩ => ⟨hp, by rwa [abs_of_pos hp] at ha⟩,
         fun ⟨hp,ha⟩ => ⟨by rwa [abs_of_pos hp], hp⟩⟩

theorem mem_strictPrefix {t : Nat} {i : RiemannXiZerosIndex} :
    i ∈ strictPrefix t ↔ 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im < (t:ℝ) := by
  rw [strictPrefix, Finset.mem_filter, mem_positive]
  exact ⟨fun ⟨⟨h,_⟩, h'⟩ => ⟨h,h'⟩, fun ⟨h,h'⟩ => ⟨⟨h,h'.le⟩, h'⟩⟩

theorem positive_mono {a b : Nat} (h : a ≤ b) : positive a ⊆ positive b := by
  intro i hi
  exact mem_positive.mpr ⟨(mem_positive.mp hi).1,(mem_positive.mp hi).2.trans (by exact_mod_cast h)⟩

theorem strict_count (t : Nat) (ht : 0 < t) :
    ((strictPrefix t).card : ℝ) = riemannZeta.N t := by
  have hs : (↑(strictPrefix t) : Set RiemannXiZerosIndex) =
      {i : RiemannXiZerosIndex | 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im < (t:ℝ)} := by
    ext i
    exact mem_strictPrefix
  have h := ncard_Ioo_eq_N (show (0:ℝ) < t by exact_mod_cast ht)
  rwa [← hs, Set.ncard_coe_finset] at h

theorem endpoint_count (e : Endpoint) (hc : e.check = true) :
    e.lo ≤ (positive e.t).card ∧ (positive e.t).card ≤ e.hi := by
  unfold Endpoint.check at hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨ht,hl⟩,hu⟩ := hc
  have ht' : 0 < e.t := Nat.le_of_ble_eq_true ht
  have l := checkTuringLowerGains_sound (anchor_valid _ _)
    (by intro st hst g hg; simp only [List.mem_singleton] at hst; subst st; simp at hg) hl
  have u := checkTuringUpperGains_sound (anchor_valid _ _)
    (by intro st hst g hg; simp only [List.mem_singleton] at hst; subst st; simp at hg) hu
  rw [Nat.cast_one, div_one, ← strict_count e.t ht'] at l
  rw [Nat.cast_one, div_one, ← strict_count (e.t+1) (by omega)] at u
  have sl : strictPrefix e.t ⊆ positive e.t := Finset.filter_subset _ _
  have su : positive e.t ⊆ strictPrefix (e.t+1) := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_positive.mp hi
    exact mem_strictPrefix.mpr ⟨h1, by push_cast; linarith⟩
  exact ⟨le_trans (by exact_mod_cast l) (Finset.card_le_card sl),
    le_trans (Finset.card_le_card su) (by exact_mod_cast u)⟩

def strip (a b : Nat) := positive b \ positive a

theorem strip_count {u v : Endpoint} (h : u.t ≤ v.t)
    (hu : u.check = true) (hv : v.check = true) :
    v.lo - u.hi ≤ (strip u.t v.t).card ∧ (strip u.t v.t).card ≤ v.hi - u.lo := by
  obtain ⟨hl,hh⟩ := endpoint_count u hu
  obtain ⟨hl',hh'⟩ := endpoint_count v hv
  rw [strip, Finset.card_sdiff_of_subset (positive_mono h)]
  omega

#print axioms strip_count
end
end Psi094.Tail
