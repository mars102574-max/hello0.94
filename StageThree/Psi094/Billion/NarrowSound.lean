import Opt.MidRange1e8.SieveSound
import Psi094.Billion.Narrow

/-! Reuse the walk invariants from Opt.MidRange1e8.SieveSound with shortExp. -/
namespace Psi094.Billion

open Buthe ArithmeticFunction
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.Stage3MidRangeKernel
open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.MidRange1e8.SieveSoundBase

open Buthe.Opt.MidRange1e8.SieveSound
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

private theorem isHigherPP_iff_primePow_not_prime {m : ℕ} :
    isHigherPP m ↔ IsPrimePow m ∧ ¬ m.Prime := by
  constructor
  · rintro ⟨p, k, hp, hk2, rfl⟩
    refine ⟨hp.isPrimePow.pow (by omega), fun hpr => ?_⟩
    rcases hpr.eq_one_or_self_of_dvd p (dvd_pow_self p (by omega)) with h1 | hself
    · exact hp.ne_one h1
    · have h2 : p * p ≤ p ^ k := (show p * p = p ^ 2 by ring).trans_le (Nat.pow_le_pow_right hp.pos hk2)
      have := hp.two_le; nlinarith
  · rintro ⟨hpp, hnp⟩
    rw [isPrimePow_nat_iff] at hpp; rcases hpp with ⟨p, k, hp, hkpos, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra h
      have hk1 : k = 1 := by omega
      subst hk1; simp at hnp; exact hnp hp
    exact ⟨p, k, hp, hk2, rfl⟩

private theorem popPPUpTo_spec {hi : ℕ} :
    ∀ (pp : List PPEntry) (lo hiAcc : ℕ),
      pp.Pairwise (fun a b => a.pk < b.pk) →
      (∀ e ∈ pp, (e.lgLo : ℝ) / Q40R ≤ Λ e.pk ∧ Λ e.pk ≤ (e.lgHi : ℝ) / Q40R) →
      let res := popPPUpTo hi pp lo hiAcc
      res.pp.Pairwise (fun a b => a.pk < b.pk) ∧
      (∀ e ∈ res.pp, hi < e.pk) ∧
      (∀ e, e ∈ pp ↔ (e ∈ pp ∧ e.pk ≤ hi) ∨ e ∈ res.pp) ∧
      (∀ e ∈ res.pp, e ∈ pp) ∧
      (res.psiLo : ℝ) / Q40R ≤ (lo : ℝ) / Q40R + ((pp.filter (fun e => decide (e.pk ≤ hi))).map (fun e => Λ e.pk)).sum ∧
      (hiAcc : ℝ) / Q40R + ((pp.filter (fun e => decide (e.pk ≤ hi))).map (fun e => Λ e.pk)).sum ≤ (res.psiHi : ℝ) / Q40R
  | [], lo, hiAcc, _, _ => by simp [popPPUpTo]
  | e :: rest, lo, hiAcc, hpw, hbnd => by
    unfold popPPUpTo; rw [List.pairwise_cons] at hpw
    have heBnd := hbnd e (.head _)
    by_cases hle : e.pk ≤ hi
    · simp only [Nat.ble_eq.mpr hle, ite_true]
      have hih := popPPUpTo_spec (hi := hi) rest (Nat.add lo e.lgLo) (Nat.add hiAcc e.lgHi)
        hpw.2 (fun x hx => hbnd x (.tail _ hx))
      have hfilt : ((e :: rest).filter (fun x => decide (x.pk ≤ hi))).map (fun x => Λ x.pk) =
          Λ e.pk :: (rest.filter (fun x => decide (x.pk ≤ hi))).map (fun x => Λ x.pk) := by simp [hle]
      rw [hfilt, List.sum_cons]
      refine ⟨hih.1, hih.2.1, fun x => ?_, fun x hx => List.mem_cons_of_mem _ (hih.2.2.2.1 x hx), ?_, ?_⟩
      · simp only [List.mem_cons]; constructor
        · rintro (rfl | hx)
          · exact Or.inl ⟨Or.inl rfl, hle⟩
          · rcases (hih.2.2.1 x).mp hx with ⟨hxr, hxle⟩ | hxres
            · exact Or.inl ⟨Or.inr hxr, hxle⟩
            · exact Or.inr hxres
        · rintro (⟨hxr, _⟩ | hxres)
          · exact hxr
          · exact Or.inr (hih.2.2.2.1 x hxres)
      · have h1 := hih.2.2.2.2.1
        have hadd : ((Nat.add lo e.lgLo : ℕ) : ℝ) / Q40R = (lo : ℝ) / Q40R + (e.lgLo : ℝ) / Q40R := by
          rw [nat_add_eq, Nat.cast_add, add_div]
        linarith only [h1, hadd, heBnd.1]
      · have h2 := hih.2.2.2.2.2
        have hadd : ((Nat.add hiAcc e.lgHi : ℕ) : ℝ) / Q40R = (hiAcc : ℝ) / Q40R + (e.lgHi : ℝ) / Q40R := by
          rw [nat_add_eq, Nat.cast_add, add_div]
        linarith only [h2, hadd, heBnd.2]
    · have hf : Nat.ble e.pk hi = false := Bool.eq_false_iff.mpr fun hc => hle (Nat.le_of_ble_eq_true hc)
      simp only [hf, Bool.false_eq_true, ite_false]
      have hfiltEmpty : (e :: rest).filter (fun x => decide (x.pk ≤ hi)) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; simp only [decide_eq_true_eq, not_le]
        rcases List.mem_cons.mp hx with rfl | hxr
        · omega
        · have := hpw.1 x hxr; omega
      rw [hfiltEmpty, List.map_nil, List.sum_nil, add_zero, add_zero]
      refine ⟨List.pairwise_cons.mpr hpw, fun x hx => ?_, fun x => by tauto, fun _ h => h, le_rfl, le_rfl⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · omega
      · have := hpw.1 x hxr; omega

open Classical in
private theorem list_sum_eq_finset_sum_higherPP {B B' : ℕ} {pp : List PPEntry}
    (hpw : pp.Pairwise (fun a b => a.pk < b.pk))
    (hmem1 : ∀ e ∈ pp, B < e.pk ∧ isHigherPP e.pk)
    (hmem2 : ∀ m, B < m → m ≤ B' → isHigherPP m → ∃ e ∈ pp, e.pk = m) :
    ((pp.filter (fun e => decide (e.pk ≤ B'))).map (fun e => Λ e.pk)).sum =
      ∑ m ∈ (Finset.Ioc B B').filter isHigherPP, Λ m := by
  set l := pp.filter (fun e => decide (e.pk ≤ B'))
  have hnodup : (l.map PPEntry.pk).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (hpw.filter _).imp fun h => ne_of_lt h
  rw [show (l.map (fun e => Λ e.pk)).sum = ((l.map PPEntry.pk).map (fun m => Λ m)).sum by rw [List.map_map]; rfl,
    ← List.sum_toFinset _ hnodup]
  congr 1; ext m
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, Finset.mem_filter, Finset.mem_Ioc, l]
  constructor
  · rintro ⟨e, ⟨hepp, hele⟩, rfl⟩; exact ⟨⟨(hmem1 e hepp).1, hele⟩, (hmem1 e hepp).2⟩
  · rintro ⟨⟨hBm, hmB'⟩, hmh⟩; obtain ⟨e, hepp, rfl⟩ := hmem2 m hBm hmB' hmh; exact ⟨e, ⟨hepp, hmB'⟩, rfl⟩

private theorem psi_Ioc_split {B B' : ℕ} (hBB' : B ≤ B') :
    Chebyshev.psi (B' : ℝ) = Chebyshev.psi (B : ℝ) + ∑ m ∈ Finset.Ioc B B', Λ m := by
  unfold Chebyshev.psi; rw [Nat.floor_natCast, Nat.floor_natCast]
  rw [← Finset.sum_sdiff (Finset.Ioc_subset_Ioc_right hBB'), add_comm]
  congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext m; simp only [Finset.mem_sdiff, Finset.mem_Ioc]; omega

/-- Chunk-local invariant at position `B ∈ [startB, endB]`:
    tracks `(psiLo, psiHi, lgLo, lgHi)` at `effB = max INIT_LIM_1E8 B`, remaining higher
    prime powers in `(effB, endB]`, and `PsiBoundOn (max CHECK_FROM_1E8 startB) (max CHECK_FROM_1E8 effB)`. -/
def ShortInv (startB endB B : ℕ) (st : WalkState) : Prop :=
  st.ok = true →
    let effB := max INIT_LIM_1E8 B
    ChunkStateGood effB st.psiLo st.psiHi st.lgLo st.lgHi ∧
    PPValidRange effB endB st.pp ∧
    Buthe.PsiBoundOn (max CHECK_FROM_1E8 startB) (max CHECK_FROM_1E8 effB)

open Classical in
private theorem stepLeaf_sound_chunk {startB endB leafExp B compBits : ℕ} {st : WalkState}
    (hStartB : startB ≤ B)
    (hBEven : B % 2 = 0)
    (hAlignInit : B < INIT_LIM_1E8 → B + 2 ^ (leafExp + 1) ≤ INIT_LIM_1E8)
    (hAlignCheck : B < CHECK_FROM_1E8 → B + 2 ^ (leafExp + 1) ≤ CHECK_FROM_1E8)
    (hB'Le : B + 2 ^ (leafExp + 1) ≤ endB)
    (hMask : ∀ j < 2 ^ leafExp, INIT_LIM_1E8 ≤ B →
      (compBits.testBit j = false ↔ Nat.Prime (B + 2 * j + 1)))
    (hInv : ShortInv startB endB B st) :
    ShortInv startB endB (B + 2 ^ (leafExp + 1)) (stepLeaf INIT_LIM_1E8 CHECK_FROM_1E8 leafExp B compBits st) := by
  cases st with
  | mk psiLo psiHi lgLo lgHi pp ok =>
    unfold stepLeaf
    cases ok with
    | false => intro h; simp at h
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      by_cases hBlt : B < INIT_LIM_1E8
      · simp only [Nat.blt_eq.mpr hBlt, ite_true]
        intro _; have hi := hInv rfl; dsimp only at hi ⊢
        rwa [max_eq_left (hAlignInit hBlt), ← max_eq_left hBlt.le]
      · have hbltF : Nat.blt B INIT_LIM_1E8 = false := Bool.eq_false_iff.mpr fun hc => hBlt (Nat.blt_eq.mp hc)
        simp only [hbltF, Bool.false_eq_true, ite_false]
        have hBGe : INIT_LIM_1E8 ≤ B := by omega
        have hnBits : Nat.shiftLeft 1 leafExp = 2 ^ leafExp := by rw [nat_shiftLeft_mul, one_mul]
        have hW : Nat.shiftLeft (Nat.shiftLeft 1 leafExp) 1 = 2 ^ (leafExp + 1) := by
          rw [hnBits, nat_shiftLeft_mul, pow_one, pow_succ]
        set nBits := 2 ^ leafExp; set W := 2 ^ (leafExp + 1); set B' := B + W
        set allOnes := Nat.sub (Nat.shiftLeft 1 nBits) 1
        set primeBits := Nat.sub allOnes (Nat.land compBits allOnes)
        set c := popPow2 leafExp primeBits
        set lgPair := logStep40 lgLo lgHi B W
        set popRes := popPPUpTo B' pp (Nat.add psiLo (Nat.mul c lgLo)) (Nat.add psiHi (Nat.mul c lgPair.hi))
        have hAllOnes : allOnes = 2 ^ nBits - 1 := by dsimp only [allOnes]; rw [nat_sub_eq, nat_shiftLeft_mul, one_mul]
        have hPrimeTest : ∀ j < nBits, primeBits.testBit j = !compBits.testBit j := fun j hj => by
          have hsub : primeBits = (2 ^ nBits - 1) - (compBits % 2 ^ nBits) := by
            dsimp only [primeBits]; rw [nat_sub_eq, nat_land_eq_and, hAllOnes, Nat.and_two_pow_sub_one_eq_mod]
          rw [hsub, testBit_two_pow_sub_one_sub nBits (compBits % 2 ^ nBits) j (Nat.mod_lt _ (by positivity)) hj,
            Nat.testBit_mod_two_pow]; simp [hj]
        have hcEq : c = ((Finset.Ioc B B').filter Nat.Prime).card := by
          dsimp only [c]; rw [popPow2_sound]; unfold bitCount
          have hsumCard : (Finset.range nBits).sum (fun j => if primeBits.testBit j then 1 else 0) =
              ((Finset.range nBits).filter (fun j => Nat.Prime (B + 2 * j + 1))).card := by
            rw [Finset.card_filter]; refine Finset.sum_congr rfl fun j hj => ?_
            have hjLt := Finset.mem_range.mp hj; rw [hPrimeTest j hjLt]
            have hmp := hMask j hjLt hBGe
            by_cases hpr : Nat.Prime (B + 2 * j + 1)
            · rw [hmp.mpr hpr]; simp [hpr]
            · have hct : compBits.testBit j = true := by by_contra h; exact hpr (hmp.mp (Bool.eq_false_iff.mpr h))
              rw [hct]; simp [hpr]
          rw [hsumCard]; refine Finset.card_bij (fun j _ => B + 2 * j + 1) ?_ (fun _ _ _ _ h => by omega) ?_
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hj ⊢
            have : W = 2 * nBits := by dsimp only [W, nBits]; rw [pow_succ']
            exact ⟨⟨by omega, by omega⟩, hj.2⟩
          · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hm ⊢
            have hmOdd : m % 2 = 1 := by
              by_contra h
              have h2d : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
              unfold INIT_LIM_1E8 at hBGe
              rcases hm.2.eq_one_or_self_of_dvd 2 h2d with h1 | h2 <;> omega
            have hW2 : W = 2 * nBits := by dsimp only [W, nBits]; rw [pow_succ']
            refine ⟨(m - B - 1) / 2, ⟨by omega, ?_⟩, by omega⟩
            simpa [show B + 2 * ((m - B - 1) / 2) + 1 = m by omega] using hm.2
        have hInv0 := hInv rfl; dsimp only at hInv0
        rw [max_eq_right hBGe] at hInv0
        obtain ⟨⟨hPsiLo0, hPsiHi0, hLgLo0, hLgHi0⟩, ⟨hpw0, hpp1, hpp2⟩, hBnd0⟩ := hInv0
        have hLogNext := logStep40_sound (W := W) (by unfold INIT_LIM_1E8 at hBGe; omega) hLgLo0 hLgHi0
        have hPop := popPPUpTo_spec (hi := B') pp (Nat.add psiLo (Nat.mul c lgLo))
          (Nat.add psiHi (Nat.mul c lgPair.hi)) hpw0 (fun e he => (hpp1 e he).2.2.2)
        have hPrimeSumBounds :
            (c : ℝ) * ((lgLo : ℝ) / Q40R) ≤ ∑ m ∈ (Finset.Ioc B B').filter Nat.Prime, Λ m ∧
            ∑ m ∈ (Finset.Ioc B B').filter Nat.Prime, Λ m ≤ (c : ℝ) * ((lgPair.hi : ℝ) / Q40R) := by
          rw [show (c : ℝ) = (((Finset.Ioc B B').filter Nat.Prime).card : ℝ) by exact_mod_cast hcEq]
          constructor
          · calc _ = ∑ _m ∈ (Finset.Ioc B B').filter Nat.Prime, ((lgLo : ℝ) / Q40R) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ m ∈ (Finset.Ioc B B').filter Nat.Prime, Λ m := Finset.sum_le_sum fun m hm => by
                  simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
                  rw [vonMangoldt_apply_prime hm.2]
                  exact hLgLo0.trans (Real.log_le_log (by unfold INIT_LIM_1E8 at hBGe; exact_mod_cast (show 0 < B by omega)) (by exact_mod_cast hm.1.1.le))
          · calc _ ≤ ∑ _m ∈ (Finset.Ioc B B').filter Nat.Prime, ((lgPair.hi : ℝ) / Q40R) := Finset.sum_le_sum fun m hm => by
                  simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
                  rw [vonMangoldt_apply_prime hm.2]
                  exact (Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hm.1.2)).trans hLogNext.2
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hIocDecomp : ∑ m ∈ Finset.Ioc B B', Λ m =
            (∑ m ∈ (Finset.Ioc B B').filter Nat.Prime, Λ m) +
            (∑ m ∈ (Finset.Ioc B B').filter isHigherPP, Λ m) := by
          classical
          have hdisj : Disjoint ((Finset.Ioc B B').filter Nat.Prime) ((Finset.Ioc B B').filter isHigherPP) :=
            Finset.disjoint_left.mpr fun m h1 h2 =>
              (isHigherPP_iff_primePow_not_prime.mp (Finset.mem_filter.mp h2).2).2 (Finset.mem_filter.mp h1).2
          rw [← Finset.sum_union hdisj]; symm
          refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) fun m hm hnot => ?_
          simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and] at hnot
          by_cases hppM : IsPrimePow m
          · exfalso; by_cases hpr : m.Prime
            · exact hnot.1 hm hpr
            · exact hnot.2 hm (isHigherPP_iff_primePow_not_prime.mpr ⟨hppM, hpr⟩)
          · exact vonMangoldt_eq_zero_iff.mpr hppM
        have hPPSumEq : ((pp.filter (fun e => decide (e.pk ≤ B'))).map (fun e => Λ e.pk)).sum =
            ∑ m ∈ (Finset.Ioc B B').filter isHigherPP, Λ m :=
          list_sum_eq_finset_sum_higherPP hpw0 (fun e he => ⟨(hpp1 e he).1, (hpp1 e he).2.2.1⟩)
            (fun m hm1 hm2 hmh => hpp2 m hm1 (hm2.trans hB'Le) hmh)
        have hPsiLo' : (popRes.psiLo : ℝ) / Q40R ≤ Chebyshev.psi (B' : ℝ) := by
          have h1 := hPop.2.2.2.2.1
          have hadd : ((Nat.add psiLo (Nat.mul c lgLo) : ℕ) : ℝ) / Q40R = (psiLo : ℝ) / Q40R + (c : ℝ) * ((lgLo : ℝ) / Q40R) := by
            rw [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
          rw [hPPSumEq] at h1; rw [psi_Ioc_split (show B ≤ B' by omega), hIocDecomp]; linarith only [h1, hadd, hPsiLo0, hPrimeSumBounds.1]
        have hPsiHi' : Chebyshev.psi (B' : ℝ) ≤ (popRes.psiHi : ℝ) / Q40R := by
          have h2 := hPop.2.2.2.2.2
          have hadd : ((Nat.add psiHi (Nat.mul c lgPair.hi) : ℕ) : ℝ) / Q40R = (psiHi : ℝ) / Q40R + (c : ℝ) * ((lgPair.hi : ℝ) / Q40R) := by
            rw [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
          rw [hPPSumEq] at h2; rw [psi_Ioc_split (show B ≤ B' by omega), hIocDecomp]; linarith only [h2, hadd, hPsiHi0, hPrimeSumBounds.2]
        have hPPValid' : PPValidRange B' endB popRes.pp := by
          refine ⟨hPop.1, fun e he => ?_, fun m hm1 hm2 hmh => ?_⟩
          · have h0 := hpp1 e (hPop.2.2.2.1 e he); exact ⟨hPop.2.1 e he, h0.2.1, h0.2.2.1, h0.2.2.2⟩
          · obtain ⟨e, hepp, rfl⟩ := hpp2 m (by omega) hm2 hmh
            rcases (hPop.2.2.1 e).mp hepp with ⟨_, hele⟩ | heres
            · omega
            · exact ⟨e, heres, rfl⟩
        have hW' : Nat.shiftLeft nBits 1 = W := by dsimp only [nBits, W]; rw [nat_shiftLeft_mul, pow_one, pow_succ]
        rw [hnBits, hW', nat_add_eq]
        change ShortInv startB endB B'
          (if !(Nat.ble popRes.psiLo popRes.psiHi && Nat.ble lgPair.lo lgPair.hi) then
            WalkState.mk popRes.psiLo popRes.psiHi lgPair.lo lgPair.hi popRes.pp false
           else if Nat.blt B CHECK_FROM_1E8 then
            WalkState.mk popRes.psiLo popRes.psiHi lgPair.lo lgPair.hi popRes.pp true
           else
            let dUp := Nat.sub popRes.psiHi (Nat.shiftLeft B 40)
            let dDn := Nat.sub (Nat.shiftLeft B' 40) psiLo
            let okUp := Nat.ble (Nat.mul 2500 (Nat.mul dUp dUp)) (Nat.mul 2209 (Nat.shiftLeft B 80))
            let okDn := Nat.ble (Nat.mul 2500 (Nat.mul dDn dDn)) (Nat.mul 2209 (Nat.shiftLeft B' 80))
            WalkState.mk popRes.psiLo popRes.psiHi lgPair.lo lgPair.hi popRes.pp (okUp && okDn))
        by_cases hst : (Nat.ble popRes.psiLo popRes.psiHi && Nat.ble lgPair.lo lgPair.hi) = false
        · simp only [hst, Bool.not_false, ite_true]; intro h; simp at h
        · simp only [Bool.eq_true_of_not_eq_false hst, Bool.not_true, Bool.false_eq_true, ite_false]
          by_cases hBchk : B < CHECK_FROM_1E8
          · simp only [Nat.blt_eq.mpr hBchk, ite_true]; intro _; dsimp only
            rw [max_eq_right (by omega : INIT_LIM_1E8 ≤ B'),
              max_eq_left (hAlignCheck hBchk), max_eq_left (by omega : startB ≤ CHECK_FROM_1E8)]
            exact ⟨⟨hPsiLo', hPsiHi', hLogNext.1, hLogNext.2⟩, hPPValid', fun x hx1 hx2 => by linarith⟩
          · have hchkF : Nat.blt B CHECK_FROM_1E8 = false := Bool.eq_false_iff.mpr fun hc => hBchk (Nat.blt_eq.mp hc)
            simp only [hchkF, Bool.false_eq_true, ite_false]; intro hokBoth
            simp only [Bool.and_eq_true] at hokBoth; dsimp only
            rw [max_eq_right (by omega : INIT_LIM_1E8 ≤ B'), max_eq_right (by omega : CHECK_FROM_1E8 ≤ B')]
            rw [max_eq_right (by omega : CHECK_FROM_1E8 ≤ B)] at hBnd0
            have hBlock : Buthe.PsiBoundOn B B' :=
              psiBoundOn_of_block_bounds (by unfold INIT_LIM_1E8 at hBGe; omega) (by omega)
                (hPsiHi'.trans (sq_check_up_sound hokBoth.1)) ((sq_check_dn_sound hokBoth.2).trans hPsiLo0)
            exact ⟨⟨hPsiLo', hPsiHi', hLogNext.1, hLogNext.2⟩, hPPValid', psiBoundOn_append hBnd0 hBlock⟩

private theorem walkTree_sound_chunk {startB endB leafExp : ℕ}
    (hDivInit : 2 ^ (leafExp + 1) ∣ INIT_LIM_1E8)
    (hDivCheck : 2 ^ (leafExp + 1) ∣ CHECK_FROM_1E8) :
    ∀ (d B compBits : ℕ) (st : WalkState),
      startB ≤ B →
      2 ^ (leafExp + 1) ∣ B →
      B + 2 ^ (leafExp + d + 1) ≤ endB →
      (∀ j < 2 ^ (leafExp + d), INIT_LIM_1E8 ≤ B + 2 * j →
        (compBits.testBit j = false ↔ Nat.Prime (B + 2 * j + 1))) →
      ShortInv startB endB B st →
      ShortInv startB endB (B + 2 ^ (leafExp + d + 1))
        (walkTree INIT_LIM_1E8 CHECK_FROM_1E8 leafExp d B compBits st)
  | 0, B, compBits, st, hStartB, hDivB, hLe, hMask, hInv => by
    unfold walkTree; simp only [Nat.add_zero] at hLe hMask ⊢
    have hBEven : B % 2 = 0 := Nat.mod_eq_zero_of_dvd ((show 2 ∣ 2 ^ (leafExp + 1) from ⟨2 ^ leafExp, by rw [pow_succ']⟩).trans hDivB)
    have hAlign : ∀ A : ℕ, 2 ^ (leafExp + 1) ∣ A → B < A → B + 2 ^ (leafExp + 1) ≤ A := by
      intro A ⟨kA, hkA⟩ hlt; rcases hDivB with ⟨kB, hkB⟩
      have hklt : kB < kA := by
        by_contra h
        have hle' : kA ≤ kB := by omega
        have : A ≤ B := by rw [hkA, hkB]; exact Nat.mul_le_mul_left _ hle'
        omega
      calc B + 2 ^ (leafExp + 1) = 2 ^ (leafExp + 1) * (kB + 1) := by rw [hkB]; ring
        _ ≤ 2 ^ (leafExp + 1) * kA := Nat.mul_le_mul_left _ (by omega)
        _ = A := hkA.symm
    exact stepLeaf_sound_chunk hStartB hBEven (hAlign INIT_LIM_1E8 hDivInit) (hAlign CHECK_FROM_1E8 hDivCheck)
      hLe (fun j hj hBge => hMask j hj (by omega)) hInv
  | d + 1, B, compBits, st, hStartB, hDivB, hLe, hMask, hInv => by
    cases st with
    | mk psiLo psiHi lgLo lgHi pp ok =>
      unfold walkTree
      cases ok with
      | false => intro h; simp at h
      | true =>
        dsimp only
        have hHalfBits : Nat.shiftLeft 1 (Nat.add leafExp d) = 2 ^ (leafExp + d) := by rw [nat_shiftLeft_mul, nat_add_eq, one_mul]
        have hHalfW : Nat.shiftLeft (Nat.shiftLeft 1 (Nat.add leafExp d)) 1 = 2 ^ (leafExp + d + 1) := by
          rw [hHalfBits, nat_shiftLeft_mul, pow_one, pow_succ]
        have hMaskLo : Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 (Nat.add leafExp d))) 1 = 2 ^ (2 ^ (leafExp + d)) - 1 := by
          rw [nat_sub_eq, hHalfBits, nat_shiftLeft_mul, one_mul]
        have hPow2 : 2 ^ (leafExp + (d + 1) + 1) = 2 ^ (leafExp + d + 1) + 2 ^ (leafExp + d + 1) := by
          rw [show leafExp + (d + 1) + 1 = (leafExp + d + 1) + 1 by omega, pow_succ]; ring
        have hPowHalf : 2 ^ (leafExp + d + 1) = 2 * 2 ^ (leafExp + d) := by rw [pow_succ']
        have hMaskL : ∀ j < 2 ^ (leafExp + d), INIT_LIM_1E8 ≤ B + 2 * j →
            ((Nat.land compBits (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 (Nat.add leafExp d))) 1)).testBit j = false ↔
              Nat.Prime (B + 2 * j + 1)) := fun j hj hge => by
          rw [nat_land_eq_and, hMaskLo, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
          simp only [hj, decide_true, Bool.true_and]
          exact hMask j (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) (by omega))) hge
        have hInvL := walkTree_sound_chunk hDivInit hDivCheck d B _ ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩
          hStartB hDivB (by omega) hMaskL hInv
        have hDivMid : 2 ^ (leafExp + 1) ∣ B + 2 ^ (leafExp + d + 1) := dvd_add hDivB (Nat.pow_dvd_pow 2 (by omega))
        have hMaskR : ∀ j < 2 ^ (leafExp + d), INIT_LIM_1E8 ≤ (B + 2 ^ (leafExp + d + 1)) + 2 * j →
            ((Nat.shiftRight compBits (Nat.shiftLeft 1 (Nat.add leafExp d))).testBit j = false ↔
              Nat.Prime ((B + 2 ^ (leafExp + d + 1)) + 2 * j + 1)) := fun j hj hge => by
          rw [hHalfBits, nat_shiftRight_eq, Nat.testBit_shiftRight]
          have hj2 : 2 ^ (leafExp + d) + j < 2 ^ (leafExp + (d + 1)) := by
            rw [show leafExp + (d + 1) = (leafExp + d) + 1 by omega, pow_succ]; omega
          have hidx : B + 2 * (2 ^ (leafExp + d) + j) + 1 = (B + 2 ^ (leafExp + d + 1)) + 2 * j + 1 := by
            rw [hPowHalf]; ring
          rw [← hidx]; exact hMask (2 ^ (leafExp + d) + j) hj2 (by omega)
        have hInvR := walkTree_sound_chunk hDivInit hDivCheck d (B + 2 ^ (leafExp + d + 1)) _ _
          (by omega) hDivMid (by omega) hMaskR hInvL
        rw [nat_add_eq, hHalfW]
        rwa [show B + 2 ^ (leafExp + d + 1) + 2 ^ (leafExp + d + 1) = B + 2 ^ (leafExp + (d + 1) + 1) by rw [hPow2]; omega] at hInvR

private theorem shortExp_le_10 (segIdx : ℕ) : shortExp segIdx ≤ 10 := by
  unfold shortExp; decide

private theorem runOneShort_sound {oddPrimes : List ℕ} {startB endB segIdx : ℕ} {st : WalkState}
    (hOps : OddPrimesGood endB oddPrimes)
    (hStartLe : startB ≤ segIdx * SEG_W_1E8)
    (hSegLe : (segIdx + 1) * SEG_W_1E8 ≤ endB)
    (hInv : ShortInv startB endB (segIdx * SEG_W_1E8) st) :
    ShortInv startB endB ((segIdx + 1) * SEG_W_1E8) (runOneShort oddPrimes segIdx st) := by
  cases st with
  | mk psiLo psiHi lgLo lgHi pp ok =>
    unfold runOneShort
    cases ok with
    | false => intro h; simp at h
    | true =>
      dsimp only
      set segStart := Nat.mul segIdx SEG_W_1E8
      set leafExp := shortExp segIdx
      set depth := Nat.sub SEG_EXP_1E8 leafExp
      have hSegStart : segStart = segIdx * SEG_W_1E8 := nat_mul_eq _ _
      have hle10 : leafExp ≤ 10 := shortExp_le_10 segIdx
      have hExpSum : leafExp + depth = SEG_EXP_1E8 := by dsimp only [depth]; rw [nat_sub_eq]; unfold SEG_EXP_1E8; omega
      have hPowBits : 2 ^ (leafExp + depth) = SEG_BITS_1E8 := by rw [hExpSum]; decide
      have hPowSeg : 2 ^ (leafExp + depth + 1) = SEG_W_1E8 := by rw [hExpSum]; decide
      have hDivInit : 2 ^ (leafExp + 1) ∣ INIT_LIM_1E8 := by
        rw [show INIT_LIM_1E8 = 2 ^ 14 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
      have hDivCheck : 2 ^ (leafExp + 1) ∣ CHECK_FROM_1E8 := by
        rw [show CHECK_FROM_1E8 = 2 ^ 21 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
      have hDivSegW : 2 ^ (leafExp + 1) ∣ SEG_W_1E8 := by
        rw [show SEG_W_1E8 = 2 ^ 18 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
      have hDivStart : 2 ^ (leafExp + 1) ∣ segStart := by rw [hSegStart]; exact dvd_mul_of_dvd_right hDivSegW segIdx
      have hStartEven : segStart % 2 = 0 := by rw [hSegStart]; unfold SEG_W_1E8; omega
      have hMask : ∀ j < 2 ^ (leafExp + depth), INIT_LIM_1E8 ≤ segStart + 2 * j →
          ((buildSegCompMask segStart SEG_BITS_1E8 oddPrimes 0).testBit j = false ↔
            Nat.Prime (segStart + 2 * j + 1)) := by
        intro j hj hge
        have hjBits : j < SEG_BITS_1E8 := hPowBits ▸ hj
        have htb := buildSegCompMask_testBit hStartEven hjBits oddPrimes 0 (fun d hd => ⟨(hOps.1 d hd).1, (hOps.1 d hd).2.1⟩)
        rw [Nat.zero_testBit] at htb
        set n := segStart + 2 * j + 1
        have hn3 : 3 ≤ n := by dsimp only [n]; unfold INIT_LIM_1E8 at hge; omega
        have hnOdd : n % 2 = 1 := by
          dsimp only [n]
          rw [Nat.add_mod, Nat.add_mod segStart (2 * j), hStartEven]; simp
        have hnLe : n ≤ endB := (show n ≤ (segIdx + 1) * SEG_W_1E8 by
          dsimp only [n]; rw [hSegStart]; unfold SEG_BITS_1E8 at hjBits; unfold SEG_W_1E8; omega).trans hSegLe
        rw [Bool.eq_false_iff, ne_eq, htb]; simp only [Bool.false_eq_true, false_or, not_exists, not_and]
        constructor
        · intro hno; rw [odd_prime_iff_no_odd_dvd hn3 hnOdd]; intro d hd3 hdOdd hd2 hdvd
          set p := d.minFac; have hpP : p.Prime := Nat.minFac_prime (by omega)
          have hpDvdD : p ∣ d := Nat.minFac_dvd d
          have hpOdd : p % 2 = 1 := by
            by_contra h
            have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
            have := Nat.mod_eq_zero_of_dvd (h2p.trans hpDvdD)
            omega
          have hpSqN : p * p ≤ n := le_trans (Nat.mul_le_mul (Nat.minFac_le (by omega)) (Nat.minFac_le (by omega))) hd2
          exact hno p (hOps.2 p (by have := hpP.two_le; omega) hpOdd hpP (hpSqN.trans hnLe)) hpSqN (hpDvdD.trans hdvd)
        · intro hpr d hd hd2 hdvd
          exact (odd_prime_iff_no_odd_dvd hn3 hnOdd).mp hpr d (hOps.1 d hd).1 (hOps.1 d hd).2.1 hd2 hdvd
      have hWalk := walkTree_sound_chunk (startB := startB) (endB := endB) hDivInit hDivCheck
        depth segStart (buildSegCompMask segStart SEG_BITS_1E8 oddPrimes 0) ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩
        (by rw [hSegStart]; exact hStartLe) hDivStart (by rw [hSegStart, hPowSeg]; nlinarith) hMask (by rw [hSegStart]; exact hInv)
      rwa [show segStart + 2 ^ (leafExp + depth + 1) = (segIdx + 1) * SEG_W_1E8 by rw [hSegStart, hPowSeg]; ring] at hWalk

private theorem runShort_zero (oddPrimes : List ℕ) (segIdx : ℕ) (st : WalkState) :
    runShort oddPrimes 0 segIdx st = st := rfl

private theorem runShort_succ (oddPrimes : List ℕ) (rem segIdx : ℕ) (st : WalkState) :
    runShort oddPrimes (rem + 1) segIdx st =
      runShort oddPrimes rem (segIdx + 1) (runOneShort oddPrimes segIdx st) := rfl

private theorem runShort_sound {oddPrimes : List ℕ} {startB endB : ℕ}
    (hOps : OddPrimesGood endB oddPrimes) (rem : ℕ) :
    ∀ (segIdx : ℕ) (st : WalkState),
      startB ≤ segIdx * SEG_W_1E8 →
      (segIdx + rem) * SEG_W_1E8 ≤ endB →
      ShortInv startB endB (segIdx * SEG_W_1E8) st →
      ShortInv startB endB ((segIdx + rem) * SEG_W_1E8) (runShort oddPrimes rem segIdx st) := by
  induction rem with
  | zero =>
    intro segIdx st _ _ hInv
    rw [runShort_zero, Nat.add_zero]
    exact hInv
  | succ rem ih =>
    intro segIdx st hStartLe hLe hInv
    rw [runShort_succ]
    have h1 := runOneShort_sound hOps hStartLe (le_trans (Nat.mul_le_mul_right SEG_W_1E8 (by omega)) hLe) hInv
    have hidx : (segIdx + 1 + rem) * SEG_W_1E8 = (segIdx + (rem + 1)) * SEG_W_1E8 := by ring
    have h2 := ih (segIdx + 1) (runOneShort oddPrimes segIdx st)
      (hStartLe.trans (Nat.mul_le_mul_right SEG_W_1E8 (by omega))) (by rw [hidx]; exact hLe) h1
    rwa [hidx] at h2

/-- **Master Chunked Soundness Theorem (`checkShort_sound`)**:
    Given verified input state at `effStart = max INIT_LIM_1E8 (startSeg * SEG_W_1E8)`,
    verified chunk primes `OddPrimesGood endB oddPrimes`, and verified chunk higher prime powers
    `PPValidRange effStart endB ppIn`, a single `decide +kernel` call `checkShort ... = true`
    certifies the output state at `endB = (startSeg + numSegs) * SEG_W_1E8` AND unconditionally proves
    `Buthe.PsiBoundOn (max CHECK_FROM_1E8 (startSeg * SEG_W_1E8)) (max CHECK_FROM_1E8 endB)`! -/
theorem checkShort_sound
    {oddPrimes : List ℕ} {startSeg numSegs : ℕ}
    {psiLoIn psiHiIn lgLoIn lgHiIn psiLoOut psiHiOut lgLoOut lgHiOut : ℕ}
    {ppIn : List PPEntry}
    (hNumPos : 1 ≤ numSegs)
    (hStIn : ChunkStateGood (max INIT_LIM_1E8 (startSeg * SEG_W_1E8)) psiLoIn psiHiIn lgLoIn lgHiIn)
    (hOps : OddPrimesGood ((startSeg + numSegs) * SEG_W_1E8) oddPrimes)
    (hPP : PPValidRange (max INIT_LIM_1E8 (startSeg * SEG_W_1E8)) ((startSeg + numSegs) * SEG_W_1E8) ppIn)
    (hok : checkShort oddPrimes startSeg numSegs psiLoIn psiHiIn lgLoIn lgHiIn ppIn
             psiLoOut psiHiOut lgLoOut lgHiOut = true) :
    ChunkStateGood ((startSeg + numSegs) * SEG_W_1E8) psiLoOut psiHiOut lgLoOut lgHiOut ∧
    Buthe.PsiBoundOn (max CHECK_FROM_1E8 (startSeg * SEG_W_1E8))
                     (max CHECK_FROM_1E8 ((startSeg + numSegs) * SEG_W_1E8)) := by
  set startB := startSeg * SEG_W_1E8
  set endB := (startSeg + numSegs) * SEG_W_1E8
  have hEndGeInit : INIT_LIM_1E8 ≤ endB := by dsimp only [endB]; unfold INIT_LIM_1E8 SEG_W_1E8; nlinarith
  have hInv0 : ShortInv startB endB startB ⟨psiLoIn, psiHiIn, lgLoIn, lgHiIn, ppIn, true⟩ := by
    intro _; dsimp only
    refine ⟨hStIn, hPP, fun x hx1 hx2 => ?_⟩
    have hle : max CHECK_FROM_1E8 (max INIT_LIM_1E8 startB) ≤ max CHECK_FROM_1E8 startB := by
      unfold INIT_LIM_1E8 CHECK_FROM_1E8; omega
    have hleR : ((max CHECK_FROM_1E8 (max INIT_LIM_1E8 startB) : ℕ) : ℝ) ≤
        ((max CHECK_FROM_1E8 startB : ℕ) : ℝ) := by exact_mod_cast hle
    linarith
  have hRun := runShort_sound hOps numSegs startSeg ⟨psiLoIn, psiHiIn, lgLoIn, lgHiIn, ppIn, true⟩
    le_rfl le_rfl hInv0
  unfold checkShort at hok
  generalize hW : runShort oddPrimes numSegs startSeg ⟨psiLoIn, psiHiIn, lgLoIn, lgHiIn, ppIn, true⟩ = w at hRun hok
  cases w with
  | mk pLo pHi lLo lHi ppRem ok =>
    dsimp only at hok
    simp only [Bool.and_eq_true, Nat.beq_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨hokT, _⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have hFinal := hRun hokT
    dsimp only at hFinal
    rw [max_eq_right hEndGeInit] at hFinal
    exact ⟨hFinal.1, hFinal.2.2⟩


#print axioms checkShort_sound
end Psi094.Billion
