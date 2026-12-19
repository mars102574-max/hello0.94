import Psi094.Continuous.Pair
import Psi094.Midpoint.Sweep

/-! A finite test over log x. The halo uses 15 sample sites on each
side of the actual grid. The table has no periodicity requirement. -/
namespace Psi094.Continuous
open Buthe Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedEndToEnd
open Psi094.Midpoint Psi094.Weight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

lemma cover {a t h : ℝ} {n : ℕ} (hn : 0 < n)
    (hl : a ≤ t) (hu : t ≤ a + n*h) :
    ∃ k : ℕ, k < n ∧ a+k*h ≤ t ∧ t ≤ a+k*h+h := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at hu
    by_cases he : a+n*h ≤ t
    · exact ⟨n,Nat.lt_succ_self n,he,hu⟩
    have hn' : 0 < n := Nat.pos_of_ne_zero (by intro e;subst n;simp [hl] at he)
    obtain ⟨k,hk,hl',hu'⟩ := ih hn' (le_of_not_ge he)
    exact ⟨k,Nat.lt_succ_of_lt hk,hl',hu'⟩

def Grid (H : ℝ) (bs : List ZeroBox) (B a h : ℝ) (n : ℕ) : Prop :=
  ∀ k : ℕ, k < n → Pass H bs B (a+k*h) h

theorem Grid.everywhere {bs : List ZeroBox} {H B a h x : ℝ} {n A : ℕ}
    (ok : Grid H bs B a h n) (hn : 0 < n)
    (hh : 0 ≤ h) (hd : h ≤ 1/2^35) (hH : 0 < H) (ht : H ≤ 37500000000)
    (ha : A ≤ 37500000000) (hv : ValidWideZeroList 0 A bs)
    (hx : 0 < x) (hl : a ≤ Real.log x) (hr : Real.log x ≤ a+n*h) :
    demand H bs x ≤ B := by
  obtain ⟨k,hk,he,hu⟩ := cover hn hl hr
  exact (ok k hk).sound hh hd hH ht ha hv hx he hu

def origin : ℝ := 5305/128
def pitch : ℝ := 1/2^35
abbrev steps : ℕ := 79456894976

lemma edge : origin + steps*pitch = 5601/128 := by norm_num [origin,steps,pitch]

def DecadeGrid (H : ℕ) (bs : List ZeroBox) (B : ℝ) := Grid H bs B origin pitch steps

theorem grid_to_decade {bs : List ZeroBox} {H A : ℕ} {B : ℝ}
    (hh : 0 < H) (ht : H ≤ 37500000000) (ha : A ≤ 37500000000)
    (hv : ValidWideZeroList 0 A bs) (ok : DecadeGrid H bs B) : OnDecade H bs B := by
  intro x hl hu
  have hp : 0 < ((10^18:ℕ):ℝ) := by norm_num
  refine Grid.everywhere ok (by decide) (by norm_num [pitch]) le_rfl
    (by exact_mod_cast hh) (by exact_mod_cast ht) ha hv (hp.trans hl)
    (gv_tLo_le_log_1e18.trans (Real.log_le_log hp hl.le)) ?_
  rw [edge]
  exact (Real.log_le_log (hp.trans hl) hu).trans log_1e19_le_gv_tHi

#print axioms grid_to_decade
end
end Psi094.Continuous
