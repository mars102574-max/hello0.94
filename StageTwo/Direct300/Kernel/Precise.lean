import Direct300.Kernel.Signs

/-! Certified constants for the long Euler–Maclaurin head. In this sum the
phase error is paid once for every integer, before any cancellation. -/
namespace Direct300.Kernel
open Native Enclosure BSN
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 262144

abbrev grid := dyadic W
theorem good : tab512.Valid := termTable_valid 64 W
theorem grid_pos : 0 < grid := dyadic_pos W

private def precision : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def logNum : ℕ := log2Num% 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def logDen : ℕ := log2Den% 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem logTwo :
    Real.IsNear (Real.log 2) false logNum logDen 1 precision :=
  log2_near% 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def circle : Encl := ⟨false, piNum% 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, piDen% 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 1, precision⟩
private theorem circle_ok : circle.Encloses Real.pi := pi_near% 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def quadrant : Option Fx := (Fx.ofEncl grid circle).map (Fx.divNat 2)

theorem quadrant_ok {p : Fx} (h : quadrant = some p) : p.Encloses grid (Real.pi / 2) := by
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
  simpa using Fx.divNat_encloses grid_pos (by decide : 0 < 2)
    (Fx.ofEncl_encloses grid_pos circle_ok hv)

def logBox (n : ℕ) : Option Encl :=
  let k := n.log2
  let u := n - 2^k
  let v := n + 2^k
  (logLeaf u v W).bind fun r =>
    if Nat.ble 1 n && (v+u).beq (Nat.mul 2 n) &&
        (v-u).beq (Nat.mul 1 (Nat.pow 2 (Nat.succ k))) &&
        r.neg == false && r.rn == 1 && Nat.ble 1 r.rd && Nat.ble 1 r.cd then
      some ⟨false, (r.cn.mul logDen).add ((k.mul logNum).mul r.cd),
        r.cd.mul logDen, precision.add (k.mul r.rd), r.rd.mul precision⟩
    else none

theorem logBox_ok {n : ℕ} {z : Encl} (h : logBox n = some z) :
    z.Encloses (Real.log n) := by
  simp only [logBox,Option.bind_eq_some_iff] at h
  obtain ⟨r,hr,h⟩ := h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true,and_assoc,beq_iff_eq] at ok
    obtain ⟨hn,hs,hd,hneg,hnum,hrd,hcd⟩ := ok
    cases h
    have hl := logLeaf_encloses hr
    obtain ⟨neg,cn,cd,rn,rd⟩ := r
    simp only at hneg hnum hrd hcd ⊢
    subst hneg hnum
    have bound := log_rat_reduce_isNear n 1 n.log2 _ _ _ _ _ _ _ _
      hn (by decide) hs hd hl logTwo hrd (by decide) hcd (by decide)
    rw [Nat.cast_one,div_one] at bound
    exact bound
  · cases h

def logFixed (n : ℕ) := (logBox n).bind (Fx.ofEncl grid)

theorem logFixed_ok {n : ℕ} {f : Fx} (h : logFixed n = some f) :
    f.Encloses grid (Real.log n) := by
  obtain ⟨_,hz,hf⟩ := Option.bind_eq_some_iff.mp h
  exact Fx.ofEncl_encloses grid_pos (logBox_ok hz) hf

#print axioms logFixed_ok
#print axioms quadrant_ok
end Direct300.Kernel
