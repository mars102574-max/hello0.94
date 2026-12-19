import Psi094.Final.Mesh
import Psi094.Final.Evaluate
import Psi094.Final.Exponential

namespace Psi094.Final.Eval
open Buthe Psi094.Continuous Psi094.Weight
set_option autoImplicit false
set_option maxHeartbeats 1800000

def piQ : ℚ := 3141592654/1000000000
theorem pi_cast : (piQ:ℝ) = piC := by norm_num [piQ,piC]

def atNode (H : ℕ) (xs : List ZeroBox) (q : Block) (t : ℚ) : Bool :=
  allowed H t xs &&
  (sample H piQ t xs).fits q.plus q.plusRadius &&
  (sample H (-piQ) t xs).fits q.minus q.minusRadius

theorem node_sound {H : ℕ} {xs : List ZeroBox} {q : Block} {t : ℚ}
    (h : atNode H xs q t = true) :
    |side H piC xs t - q.plus| ≤ (q.plusRadius:ℝ) ∧
    |side H (-piC) xs t - q.minus| ≤ (q.minusRadius:ℝ) := by
  simp only [atNode, Bool.and_eq_true] at h
  have hp := (sample_sound (p:=piQ) h.1.1).fits h.1.2
  have hm := (sample_sound (p:=-piQ) h.1.1).fits h.2
  rw [pi_cast] at hp
  rw [Rat.cast_neg,pi_cast] at hm
  exact ⟨hp,hm⟩

def burnOK (H : ℕ) (t c : ℚ) : Bool :=
  decide (0 ≤ t/2 ∧ t/2 < 2^64 ∧ (exponential (t/2)).2 * (piQ/H) ≤ c)

theorem burn_sound {H : ℕ} {t c : ℚ} (h : burnOK H t c = true) : burn H t ≤ c := by
  unfold burnOK at h
  obtain ⟨l,u,hc⟩ := of_decide_eq_true h
  have he := (exp_bounds l u).2
  have hr := (Rat.cast_le (K:=ℝ)).mpr hc
  rw [Rat.cast_mul,Rat.cast_div,pi_cast,Rat.cast_natCast] at hr
  rw [Rat.cast_div,Rat.cast_ofNat] at he
  exact (mul_le_mul_of_nonneg_right he (by unfold piC; positivity : (0:ℝ) ≤ piC/H)).trans hr

def siteQ (a h : ℚ) (j : ℕ) := a + ((j:ℚ)-15)*h

theorem site_cast (a h : ℚ) (j : ℕ) : (siteQ a h j:ℝ) = node a h j := by
  unfold siteQ node
  push_cast
  rfl

structure Piece where
  count : ℕ
  box : Block

def Piece.check (v : Piece) (H : ℕ) (xs : List ZeroBox) (B a h : ℚ) : Bool :=
  decide (v.box.accepts B) &&
  burnOK H (a+v.count*h) v.box.cost &&
  (List.range (v.count+31)).all (fun j => atNode H xs v.box (siteQ a h j))

theorem Piece.sound {H : ℕ} {xs : List ZeroBox} {B a h : ℚ} {v : Piece}
    (hH : 0 < H) (hh : 0 ≤ h) (ok : v.check H xs B a h = true) :
    Grid H xs B a h v.count := by
  simp only [Piece.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at ok
  have hc := burn_sound ok.1.2
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_natCast] at hc
  apply Block.sound ok.1.1 hH (by exact_mod_cast hh) hc
  · intro j hj
    have s := (node_sound (ok.2 j hj)).1
    rw [site_cast] at s
    exact s
  · intro j hj
    have s := (node_sound (ok.2 j hj)).2
    rw [site_cast] at s
    exact s

end Psi094.Final.Eval
