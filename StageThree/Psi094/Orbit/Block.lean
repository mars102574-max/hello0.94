import Psi094.Orbit.Propagate

/-! A packed block of m consecutive samples, starting at position b.
All positions are expressed in units of one time step. -/
namespace Psi094.Orbit
open Buthe.StageTwo.Opt.OSBridge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

def Block (f : ℝ → ℝ) (n m : ℕ) (b : ℝ) (z : ℕ) : Prop :=
  ∃ u : ℕ → ℕ, z = pack m u ∧ ∀ i, i < m → Near (cost n) (u i) (f (b+i))

theorem singleton {f : ℝ → ℝ} {z : ℕ} {b : ℝ} (h : Near 21 z (f b)) :
    Block f 0 1 b z := by
  refine ⟨fun _ => z,by simp [pack],?_⟩
  intro i hi
  have : i=0 := by omega
  simpa [this,base_cost] using h

theorem Block.weaken {f : ℝ → ℝ} {n m z : ℕ} {b : ℝ} (h : Block f n m b z) :
    Block f (n+1) m b z := by
  obtain ⟨u,hu,hp⟩ := h
  refine ⟨u,hu,fun i hi => (hp i hi).trans ?_⟩
  exact div_le_div_of_nonneg_right
    (by unfold cost; rw [pow_succ];nlinarith [show 0 < (3:ℝ)^n by positivity]) Q48R_pos.le

theorem Block.stack {f : ℝ → ℝ} {n m u v : ℕ} {b d : ℝ}
    (hl : Block f n m b u) (hr : Block f n m d v) (hd : b+m = d) :
    Block f n (m+m) b (Orbit.stack m u v) := by
  obtain ⟨x,rfl,hx⟩ := hl
  obtain ⟨y,rfl,hy⟩ := hr
  let w (i : ℕ) := if i < m then x i else y (i-m)
  have ha : pack m x = pack m w := pack_eq (fun i hi => by simp [w,hi])
  have hb : pack m y = pack m (fun i => w (m+i)) :=
    pack_eq (fun i _ => by simp [w])
  refine ⟨w,by rw [ha,hb,pack_concat],?_⟩
  intro i hi
  by_cases he : i < m
  · simpa [w,he] using hx i he
  · have ht : d+((i-m:ℕ):ℝ) = b+i := by
      rw [← hd,Nat.cast_sub (by omega : m ≤ i)]
      ring
    simpa only [ht,w,ite_eq_right he] using hy (i-m) (by omega)

theorem reflect {f : ℝ → ℝ} {n m u v c : ℕ} {b d s r : ℝ} (hn : n ≤ 12)
    (hb : ∀ t, |f t| ≤ 1/12)
    (hc : |n48Val c-r| ≤ 224/Q48R) (hr : |r| ≤ 1)
    (he : ∀ t, 2*r*f (b+t)-f (d+t) = f (s+t))
    (hx : Block f n m b u) (hy : Block f n m d v) :
    Block f (n+1) m s (turn m c u v) := by
  obtain ⟨x,rfl,hx⟩ := hx
  obtain ⟨y,rfl,hy⟩ := hy
  have ht (i : ℕ) (hi : i < m) := propagate hn hc hr
    (hx i hi) (hy i hi) (hb _) (hb _) (he i)
  exact ⟨_,turn_pack (fun i hi => (ht i hi).1),fun i hi => (ht i hi).2⟩

#print axioms Block.stack
#print axioms reflect
end
end Psi094.Orbit
