import Psi094.Q40.Kernel
import Opt.OSFFTKroneckerQ40

namespace Psi094.Q40
open Complex Finset Native Enclosure Zeta.RiemannSiegel
open Buthe.StageTwo Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.StageTwo.Opt.OSKroneckerQ40 (Q40R Q40R_pos Q80R)
set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 0

theorem slot_spec {K M m : Nat} {aRe aIm cRe cIm : Nat → Nat}
    (hK : 1 ≤ K) (hKmax : K ≤ 65536) (hm : m < M)
    (haR : ∀ k < K, aRe k ≤ KRON40_BA2) (haI : ∀ k < K, aIm k ≤ KRON40_BA2)
    (hcR : ∀ j < K + M - 1, cRe j ≤ KRON40_BC2) (hcI : ∀ j < K + M - 1, cIm j ≤ KRON40_BC2) :
    let L := K + M - 1
    let A := ∑ k ∈ range K, (aRe k + aIm k * 2 ^ 108) * (2 ^ 324) ^ k
    let C := ∑ j ∈ range L, (cRe j + cIm j * 2 ^ 108) * (2 ^ 324) ^ j
    let s := m + K - 1
    let raw := Nat.land (Nat.shiftRight (Nat.mul A C) (s * 324)) KRON40_MASK324
    Nat.land raw KRON40_MASK108 = ∑ k ∈ range K, aRe k * cRe (s - k) ∧
    Nat.land (Nat.shiftRight raw KRON40_SUB) KRON40_MASK108 =
      ∑ k ∈ range K, (aRe k * cIm (s - k) + aIm k * cRe (s - k)) ∧
    Nat.shiftRight raw 216 = ∑ k ∈ range K, aIm k * cIm (s - k) := by
  exact Buthe.StageTwo.Opt.OSKroneckerQ40.kron40_slot_extract hK hKmax hm haR haI hcR hcI
theorem onesK_eq_sum40 (K : Nat) :
    Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul K KRON40_SLOT)) 1) KRON40_MASK324 =
      ∑ k ∈ range K, (2 ^ 324) ^ k := by
  have hgeom : ∀ (B n : Nat), 1 ≤ B → (∑ k ∈ range n, B ^ k) * (B - 1) = B ^ n - 1 := by
    intro B n hB
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      have h1 : 1 ≤ B ^ m := Nat.one_le_pow _ _ hB
      have h2 : B ^ m * (B - 1) = B ^ m * B - B ^ m := Nat.mul_sub_left_distrib (B ^ m) B 1 |>.trans (by simp)
      rw [h2]
      have h3 : B ^ m ≤ B ^ m * B := Nat.le_mul_of_pos_right _ hB
      omega
  have hmask : KRON40_MASK324 = 2 ^ 324 - 1 := by unfold KRON40_MASK324; norm_num
  have hsh : Nat.shiftLeft 1 (Nat.mul K KRON40_SLOT) = (2 ^ 324) ^ K := by
    rw [nat_shiftLeft_mul, one_mul, ← Nat.pow_mul, mul_comm]; rfl
  have hB1 : 1 ≤ (2 ^ 324 : Nat) := Nat.one_le_pow 324 2 (by decide)
  have hpos : 0 < 2 ^ 324 - 1 := by norm_num
  change ((Nat.shiftLeft 1 (Nat.mul K KRON40_SLOT)) - 1) / KRON40_MASK324 = _
  rw [hmask, hsh, ← hgeom (2 ^ 324) K hB1, Nat.mul_div_cancel _ hpos]

theorem kron_ones_extract40 {K M m : Nat} {cRe cIm : Nat → Nat}
    (hK : 1 ≤ K) (hKmax : K ≤ 65536) (hm : m < M)
    (hcR : ∀ j < K + M - 1, cRe j ≤ KRON40_BC2) (hcI : ∀ j < K + M - 1, cIm j ≤ KRON40_BC2) :
    let L := K + M - 1
    let onesK := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul K KRON40_SLOT)) 1) KRON40_MASK324
    let C := ∑ j ∈ range L, (cRe j + cIm j * 2 ^ 108) * (2 ^ 324) ^ j
    let s := m + K - 1
    let wRaw := Nat.land (Nat.shiftRight (Nat.mul onesK C) (s * 324)) KRON40_MASK324
    Nat.land wRaw KRON40_MASK108 = ∑ k ∈ range K, cRe (s - k) ∧
    Nat.shiftRight wRaw KRON40_SUB = ∑ k ∈ range K, cIm (s - k) := by
  intro L onesK C s wRaw
  have hones : onesK = ∑ k ∈ range K, ((1 : Nat) + 0 * 2 ^ 108) * (2 ^ 324) ^ k :=
    (onesK_eq_sum40 K).trans (Finset.sum_congr rfl fun _ _ => by simp)
  have h := slot_spec (aRe := fun _ => 1) (aIm := fun _ => 0) (cRe := cRe) (cIm := cIm)
    hK hKmax hm (fun _ _ => by unfold KRON40_BA2; decide) (fun _ _ => Nat.zero_le _) hcR hcI
  dsimp only at h
  have hwEq : Nat.land (Nat.shiftRight (Nat.mul (∑ k ∈ range K, (1 + 0 * 2 ^ 108) * (2 ^ 324) ^ k) C) (s * 324)) KRON40_MASK324 = wRaw := by
    dsimp only [wRaw]; rw [hones]
  have hrr := h.1; have hri := h.2.1; have hii := h.2.2
  rw [hwEq] at hrr hri hii
  simp only [one_mul, zero_mul, add_zero, Finset.sum_const_zero] at hrr hri hii
  refine ⟨hrr, ?_⟩
  have hm88 : KRON40_MASK108 = 2 ^ 108 - 1 := by unfold KRON40_MASK108; norm_num
  have hsh : Nat.shiftRight wRaw 216 = Nat.shiftRight (Nat.shiftRight wRaw KRON40_SUB) 108 := by
    rw [nat_shiftRight_div, nat_shiftRight_div, nat_shiftRight_div, show KRON40_SUB = 108 from rfl,
      Nat.div_div_eq_div_mul, ← pow_add]
  have hlt : Nat.shiftRight wRaw KRON40_SUB < 2 ^ 108 := by
    rw [hsh, nat_shiftRight_div] at hii
    exact (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide : 0 < 2))).mp hii
  rw [hm88, nat_land_mask, Nat.mod_eq_of_lt hlt] at hri
  exact hri

private theorem coord_err {v : Nat} {y : ℝ} (hy : |y| ≤ 1)
    (hv : |n48Val v-y| ≤ 224/Q48R) :
    |((quantC40 v : ℝ) - (KRON40_BC : ℝ)) / Q40R - y| ≤ 1 / Q40R + 224 / Q48R := by
  have hb : |n48Val v| ≤ 3 / 2 := by
    have := abs_sub_abs_le_abs_sub (n48Val v) y
    have : (224:ℝ)/Q48R ≤ 1/2 := by unfold Q48R Q48; norm_num
    linarith
  have hq : |((quantC40 v : ℝ) - (KRON40_BC : ℝ)) / Q40R - n48Val v| ≤ 1 / Q40R :=
    Buthe.StageTwo.Opt.OSKroneckerQ40.quantC40_err hb
  exact (abs_sub_le _ (n48Val v) _).trans (add_le_add hq hv)

theorem direct_chirp_spec {b o j : Nat} (hb : b ≤ 2^99) (ho : o ≤ 131072) (hj : j ≤ 131072) :
    let z := chirpCoord b o j
    z.re ≤ KRON40_BC2 ∧ z.im ≤ KRON40_BC2 ∧
    ‖(⟨((z.re : ℝ)-(KRON40_BC : ℝ))/Q40R, ((z.im : ℝ)-(KRON40_BC : ℝ))/Q40R⟩ : ℂ) -
       expI (((b:ℝ) / Q96R) * (((j:ℤ)-(o:ℤ):ℤ):ℝ)^2)‖ ≤ 2.67 / Q40R := by
  intro z
  unfold z chirpCoord
  dsimp only
  refine ⟨Buthe.StageTwo.Opt.OSKroneckerQ40.quantC40_bound _,
    Buthe.StageTwo.Opt.OSKroneckerQ40.quantC40_bound _, ?_⟩
  set d := if Nat.ble o j = true then Nat.sub j o else Nat.sub o j
  have hd : d ≤ 131072 := by unfold d; split <;> rw [nat_sub_eq] <;> omega
  have hsq : (d:ℝ)^2 = (((j:ℤ)-(o:ℤ):ℤ):ℝ)^2 := by
    unfold d; split
    · rename_i h
      rw [nat_sub_eq, Nat.cast_sub (Nat.le_of_ble_eq_true h)]
      push_cast; ring
    · rename_i h
      have h' : j ≤ o := by by_contra! h'; exact h (Nat.ble_eq.mpr h'.le)
      rw [nat_sub_eq, Nat.cast_sub h']
      push_cast; ring
  have ha : Nat.mul b (Nat.mul d d) ≤ 2 ^ 140 :=
    (Nat.mul_le_mul hb (Nat.mul_le_mul hd hd)).trans (by norm_num)
  have he : ((Nat.mul b (Nat.mul d d) : Nat) : ℝ) / Q96R =
        ((b:ℝ) / Q96R) * (((j:ℤ)-(o:ℤ):ℤ):ℝ)^2 := by
    rw [← hsq, nat_mul_eq, nat_mul_eq, Nat.cast_mul, Nat.cast_mul]; ring
  obtain ⟨hr,hi⟩ := cosSinPos48_spec ha
  rw [← he]
  refine (complex_norm_le_sqrt2_of_coords (ε := 1 / Q40R + 224 / Q48R) (by unfold Q40R; positivity) ?_ ?_).trans
    (by unfold Q40R Q48R Q48; norm_num)
  · rw [Complex.sub_re,expI_re]
    exact coord_err (Real.abs_cos_le_one _) hr
  · rw [Complex.sub_im,expI_im]
    exact coord_err (Real.abs_sin_le_one _) hi

private theorem pack_indexed (f : Nat → Nat) (n k s : Nat) (hn : n ≤ 2^k) :
    packBottomUpAux k s ((List.range n).map f) =
      ∑ j ∈ range n, f j * (2^s)^j := by
  have ht : ((List.range n).map f).length ≤ 2^k := by
    rw [List.length_map,List.length_range]; exact hn
  refine (packBottomUpAux_eq k s _ ht).trans ?_
  rw [polyVal_eq_sum,List.length_map,List.length_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hh : j < ((List.range n).map f).length := by
    rw [List.length_map,List.length_range]; exact Finset.mem_range.mp hj
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh,Option.getD_some,
      List.getElem_map,List.getElem_range]

private theorem pack_via_map (f g : Nat → Nat) (k s n : Nat) (hn : n ≤ 2^k)
    (he : ∀ j, f j = g j) :
    packBottomUpAux k s ((List.range n).map f) =
      ∑ j ∈ range n, g j * (2^s)^j := by
  rw [show f = g from funext he]
  exact pack_indexed _ _ _ _ hn

private theorem shift_chirp (b o j : Nat) :
    chirpSlot b o j = ((chirpCoord b o j).re + (chirpCoord b o j).im * 2^108) := by
  unfold chirpSlot
  rw [nat_add_eq,nat_shiftLeft_mul]

private theorem pack_direct (b o n : Nat) (hn : n ≤ 131072) :
    packBottomUpAux 17 KRON40_SLOT ((List.range n).map (chirpSlot b o)) =
      ∑ j ∈ range n, ((chirpCoord b o j).re + (chirpCoord b o j).im * 2^108) * (2^324)^j := by
  exact pack_via_map (chirpSlot b o) _ 17 324 n hn (shift_chirp b o)
theorem buildBluesteinCore_spec40 {alpha96 K M cIdx : Nat} {core : BluesteinCore}
    (h : buildBluesteinCore40 alpha96 K M cIdx = some core) :
    1 ≤ K ∧ K ≤ 65536 ∧ 1 ≤ M ∧ M ≤ 65536 ∧ cIdx < M ∧ alpha96 ≤ 2 ^ 100 ∧
    core.K = K ∧ core.M = M ∧ core.cIdx = cIdx ∧
    core.beta96 = Nat.shiftRight alpha96 1 ∧
    core.step2Neg = cosSinNeg48 alpha96 ∧
    ∃ cRe cIm : Nat → Nat,
      core.pConv = ∑ j ∈ range (K + M - 1), (cRe j + cIm j * 2 ^ 108) * (2 ^ 324) ^ j ∧
      core.wConv = Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul K KRON40_SLOT)) 1) KRON40_MASK324 * core.pConv ∧
      (∀ j < K + M - 1, cRe j ≤ KRON40_BC2 ∧ cIm j ≤ KRON40_BC2) ∧
      (∀ j < K + M - 1,
        ‖(⟨((cRe j : ℝ) - (KRON40_BC : ℝ)) / Q40R, ((cIm j : ℝ) - (KRON40_BC : ℝ)) / Q40R⟩ : ℂ) -
          expI (((core.beta96 : ℝ) / Q96R) * (((j : ℤ) - ((cIdx + K - 1 : Nat) : ℤ) : ℤ) : ℝ) ^ 2)‖ ≤
          2.67 / Q40R) := by
  unfold buildBluesteinCore40 at h
  split at h
  · rename_i ht
    simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at ht
    obtain ⟨⟨⟨⟨⟨hk,hk'⟩,hm⟩,hm'⟩,hc⟩,ha⟩ := ht
    have ha' : alpha96 ≤ 2^100 := ha
    have hb : Nat.shiftRight alpha96 1 ≤ 2^99 := by
      rw [nat_shiftRight_div]; norm_num at ha' ⊢; omega
    have hl : K+M-1 ≤ 131072 := by omega
    have ho : cIdx+K-1 ≤ 131072 := by omega
    cases h
    let z := chirpCoord (Nat.shiftRight alpha96 1) (cIdx+K-1)
    refine ⟨hk,hk',hm,hm',hc,ha',rfl,rfl,rfl,rfl,rfl,fun j => (z j).re,fun j => (z j).im,
            pack_direct _ _ _ hl,rfl,?_,?_⟩
    · intro j hj
      have spec := direct_chirp_spec (j := j) hb ho (by omega)
      exact ⟨spec.1,spec.2.1⟩
    · intro j hj
      exact (direct_chirp_spec (j := j) hb ho (by omega)).2.2
  · cases h

#print axioms buildBluesteinCore_spec40

end Psi094.Q40
