import Direct300.Kernel.Dirichlet
import Direct300.Kernel.Centered

namespace Direct300.Kernel
open Native Enclosure Buthe.StageTwo
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 131072

structure Moments where
  anchorX : ℕ
  reach : ℕ
  lengthN : ℕ
  degreeK : ℕ
  entries : List SharedBand.Rect
  error : ℕ

namespace Moments

@[noinline] def joinTask {α : Type} (right : Task α) (left : Unit → α)
    (combine : α → α → α) : α := combine (left ()) right.get

def limit (reach lengthN : ℕ) : ℚ :=
  (reach:ℚ) / unit * ((lengthN.log2+1:ℕ) * (7/10:ℚ))

def charge (n k : ℕ) (u : ℚ) : ℕ :=
  ⌈n * (u^k/k.factorial * ((k+1:ℚ)/(k+1-u))) * grid⌉₊

def packet (c k : ℕ) : ℕ → ℕ → ℕ → Option (List SharedBand.Rect)
  | 0, i, n => SharedBand.packet c unit W k 1 i n
  | d+1, i, n =>
    if n ≤ 256 then SharedBand.packet c unit W k 1 i n else
    let mid := n/2
    let right := Task.spawn fun _ => packet c k d (i+mid) (n-mid)
    joinTask right (fun _ => packet c k d i mid) fun l r => do
      let a ← l
      let b ← r
      return List.zipWith (fun x y => (x.1.add y.1,x.2.add y.2)) a b

theorem packet_eq (c k d i n : ℕ) : packet c k d i n = SharedBand.packet c unit W k 1 i n := by
  induction d generalizing i n with
  | zero => rfl
  | succ d ih =>
    rw [packet]
    split
    · rfl
    · rename_i hn
      rw [SharedBand.packet, dite_eq_right (by omega : ¬ n ≤ 32)]
      simp only [joinTask,Task.spawn,ih]
      rfl

def build (c r n k : ℕ) : Option Moments :=
  let u := limit r n
  if u < k+1 then
    (packet c k 4 1 n).map fun cs =>
      ⟨c,r,n,k,cs,charge n k u⟩
  else none

structure Valid (p : Moments) : Prop where
  small : limit p.reach p.lengthN < p.degreeK+1
  coeff : SharedBand.PacketGood p.anchorX unit W p.degreeK 1 1 p.lengthN p.entries
  budget : p.error = charge p.lengthN p.degreeK (limit p.reach p.lengthN)

variable {p : Moments} {c r n k x : ℕ}

theorem build_ok (ok : build c r n k = some p) :
    p.Valid ∧ p.lengthN = n := by
  simp only [build] at ok
  split at ok
  · rename_i hl
    obtain ⟨cs,hcs,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [packet_eq] at hcs
    exact ⟨⟨hl,SharedBand.packet_sound (by decide) (by decide) hcs,rfl⟩,rfl⟩
  · cases ok

def covers (p : Moments) (x : ℕ) :=
  decide (x ≤ p.anchorX+p.reach ∧ p.anchorX ≤ x+p.reach)

def atOffset (p : Moments) (off : Fx) : Rect :=
  let v := Centered.evaluate off p.entries
  (Fx.toEncl grid (v.1.addRad p.error), Fx.toEncl grid (v.2.addRad p.error))

def evaluate (p : Moments) (x : ℕ) : Rect :=
  p.atOffset (SharedBand.offsetAt x p.anchorX unit W)

private theorem log_bound (a n : ℕ) (h : a ∈ Finset.Ico 1 (n+1)) :
    Real.log a ≤ ((n.log2+1:ℕ):ℝ) * (7/10) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp h
  have ha : 0 < a := hl
  have hn : (a:ℝ) ≤ 2^(n.log2+1) := by
    exact_mod_cast (Nat.le_of_lt_succ hu).trans (Nat.lt_log2_self.le)
  refine (Real.log_le_log (by positivity) hn).trans ?_
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg _)

private theorem offset_bound (h : p.covers x = true) :
    |sfrac false x unit - sfrac false p.anchorX unit| ≤ (p.reach:ℝ)/unit := by
  obtain ⟨a,b⟩ := of_decide_eq_true h
  have hu : (0:ℝ) < unit := by norm_num [unit]
  rw [sfrac_false_div,sfrac_false_div,← sub_div,abs_div,abs_of_pos hu]
  exact div_le_div_of_nonneg_right (abs_le.mpr
    ⟨by linarith [(show (p.anchorX:ℝ) ≤ x+p.reach by exact_mod_cast b)],
     by linarith [(show (x:ℝ) ≤ p.anchorX+p.reach by exact_mod_cast a)]⟩) hu.le

theorem atOffset_ok (hp : p.Valid) (hx : p.covers x = true) {off : Fx}
    (ho : off.Encloses grid (sfrac false x unit - sfrac false p.anchorX unit)) :
    Holds (p.atOffset off) (BSN.headSumC (argZ x) (p.lengthN+1)) := by
  let t := sfrac false x unit
  let t₀ := sfrac false p.anchorX unit
  let δ := t-t₀
  let U := limit p.reach p.lengthN
  let S := Finset.Ico 1 (p.lengthN+1)
  have sz := hp.coeff.1
  have hc (j : ℕ) (hj : j < p.entries.length) :
      (p.entries[j]!).Contains grid (DirichletInterpolation.moment t₀ S (0+j)) := by
    have h := hp.coeff.2 j (sz ▸ hj)
    simpa [SharedBand.partialCoefficient,DirichletInterpolation.moment,
      t₀,S,add_comm 1 p.lengthN] using h
  change off.Encloses grid δ at ho
  have poly := Centered.evaluate_ok ho p.entries (DirichletInterpolation.moment t₀ S) hc
  simp only [sz,Nat.zero_add] at poly
  have width (i : ℕ) (hi : i ∈ S) : |δ| * Real.log i ≤ (U:ℝ) := by
    have hi1 : (1:ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
    unfold U limit
    simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    exact mul_le_mul (offset_bound hx) (log_bound i p.lengthN hi)
      (Real.log_nonneg hi1) (by positivity)
  have small : (U:ℝ) < p.degreeK+1 := by exact_mod_cast hp.small
  have h := DirichletInterpolation.head_error t₀ δ U S p.degreeK
    (fun _ hi => (Finset.mem_Ico.mp hi).1) width small
  have he : t₀ + δ = t := by unfold δ; ring
  rw [← Complex.ofReal_add,he,show S.card = p.lengthN by simp [S]] at h
  have e : (p.lengthN:ℝ) * DirichletInterpolation.radius U p.degreeK ≤ (p.error:ℝ)/grid := by
    rw [hp.budget,le_div_iff₀ (by exact_mod_cast grid_pos : (0:ℝ) < grid)]
    unfold charge
    have hq := (Rat.cast_le (K:=ℝ)).mpr (Nat.le_ceil
      ((p.lengthN:ℚ) * (U^p.degreeK/p.degreeK.factorial *
        ((p.degreeK+1:ℚ)/(p.degreeK+1-U))) * grid))
    simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_one,
      Rat.cast_pow,Rat.cast_sub] at hq
    exact hq
  exact ⟨Fx.toEncl_encloses (Fx.encloses_of_poly poly.1
    ((Complex.abs_re_le_norm _).trans h) e),
    Fx.toEncl_encloses (Fx.encloses_of_poly poly.2
    ((Complex.abs_im_le_norm _).trans h) e)⟩

theorem evaluate_ok (hp : p.Valid) (hx : p.covers x = true) :
    Holds (p.evaluate x) (BSN.headSumC (argZ x) (p.lengthN+1)) :=
  atOffset_ok hp hx (Fx.sub_encloses
    (Fx.ofRat_encloses grid_pos (by decide : 0 < unit) false)
    (Fx.ofRat_encloses grid_pos (by decide : 0 < unit) false))

end Moments
end Direct300.Kernel
