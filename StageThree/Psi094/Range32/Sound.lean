import Psi094.Range32.Result
import Psi094.Range32.Tree
import Psi094.Pop.Sound
import Psi094.Billion.FastSound

namespace Psi094.Range32
open Buthe ArithmeticFunction
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.Stage3MidRangeKernel
open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.MidRange1e8.SieveSoundBase

set_option maxRecDepth 1024
set_option maxHeartbeats 400000
open Buthe.Opt.MidRange1e8.SieveSound

open Psi094.Billion (mergeMasks positioned mergeMasks_eq)
abbrev expWide : ℕ := 20

theorem same_sound : ∀ {ds : List ℕ} {xs : List (ℕ×ℕ)}, same ds xs = true →
    xs = ds.map stamp
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | d::ds, (p,v)::vs, h => by
    simp only [same,Bool.and_eq_true,Nat.beq_eq] at h
    obtain ⟨⟨rfl,rfl⟩,hv⟩ := h
    rw [List.map_cons,same_sound hv]
    rfl

theorem combine_eq {ds : List ℕ} (s : ℕ)
    (h : ∀ d ∈ ds, 3 ≤ d ∧ d%2=1) (a : ℕ) :
    combine s (ds.map stamp) a = mergeMasks s bits ds a := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨hd, ho⟩ := h d List.mem_cons_self
    have hn : (Nat.blt d 3 || Nat.beq (Nat.land d 1) 0 || Nat.beq bits 0) = false := by
      rw [nat_land_one, ho]
      have hx : Nat.blt d 3 = false := Bool.eq_false_iff.mpr (fun he => (not_lt.mpr hd) (Nat.blt_eq.mp he))
      rw [hx]; rfl
    rw [List.map_cons,stamp,combine,mergeMasks,positioned]
    simp only [hn,Bool.false_eq_true,ite_false]
    exact ih (fun d hm => h d (List.mem_cons_of_mem _ hm)) _

theorem leaf_eq (i c e a w : ℕ) (st : WalkState) :
    wideLeaf i c e a w st = stepLeaf i c e a w st := by
  cases st
  simp only [wideLeaf,stepLeaf,Psi094.Pop.fast_eq]

theorem tree_eq (i c e d a w : ℕ) (st : WalkState) :
    wideTree i c e d a w st = walkTree i c e d a w st := by
  induction d generalizing a w st with
  | zero => rw [wideTree,walkTree,leaf_eq]
  | succ d ih =>
    rcases st with ⟨u,v,x,y,p,b⟩
    cases b <;> simp only [wideTree,walkTree,ih]

def runPlain (oddPrimes : List Nat) (segIdx : Nat) (st : WalkState) : WalkState :=
  match st with
  | ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩ => ⟨psiLo, psiHi, lgLo, lgHi, pp, false⟩
  | ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩ =>
    let segStart := Nat.mul segIdx width
    let leafExp := 10
    let depth := Nat.sub expWide leafExp
    let compMask := buildSegCompMask segStart bits oddPrimes 0
    walkTree INIT_LIM_1E8 CHECK_FROM_1E8 leafExp depth segStart compMask
      ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩
private theorem runPlain_sound {oddPrimes : List ℕ} {startB endB segIdx : ℕ} {st : WalkState}
    (hOps : OddPrimesGood endB oddPrimes)
    (hStartLe : startB ≤ segIdx * width)
    (hSegLe : (segIdx + 1) * width ≤ endB)
    (hInv : WalkInvChunk startB endB (segIdx * width) st) :
    WalkInvChunk startB endB ((segIdx + 1) * width) (runPlain oddPrimes segIdx st) := by
  cases st with
  | mk psiLo psiHi lgLo lgHi pp ok =>
    unfold runPlain
    cases ok with
    | false => intro h; simp at h
    | true =>
      dsimp only
      set segStart := Nat.mul segIdx width
      set leafExp := (10:ℕ)
      set depth := Nat.sub expWide leafExp
      have hSegStart : segStart = segIdx * width := nat_mul_eq _ _
      have hle10 : leafExp ≤ 10 := le_rfl
      have hExpSum : leafExp + depth = expWide := by dsimp only [depth]; rw [nat_sub_eq]; unfold expWide; omega
      have hPowBits : 2 ^ (leafExp + depth) = bits := by rw [hExpSum]; decide
      have hPowSeg : 2 ^ (leafExp + depth + 1) = width := by rw [hExpSum]; decide
      have hDivInit : 2 ^ (leafExp + 1) ∣ INIT_LIM_1E8 := by
        rw [show INIT_LIM_1E8 = 2 ^ 14 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
      have hDivCheck : 2 ^ (leafExp + 1) ∣ CHECK_FROM_1E8 := by
        rw [show CHECK_FROM_1E8 = 2 ^ 21 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
      have hDivSegW : 2 ^ (leafExp + 1) ∣ width := by
        rw [show width = 2 ^ 21 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
      have hDivStart : 2 ^ (leafExp + 1) ∣ segStart := by rw [hSegStart]; exact dvd_mul_of_dvd_right hDivSegW segIdx
      have hStartEven : segStart % 2 = 0 := by rw [hSegStart]; unfold width; omega
      have hMask : ∀ j < 2 ^ (leafExp + depth), INIT_LIM_1E8 ≤ segStart + 2 * j →
          ((buildSegCompMask segStart bits oddPrimes 0).testBit j = false ↔
            Nat.Prime (segStart + 2 * j + 1)) := by
        intro j hj hge
        have hjBits : j < bits := hPowBits ▸ hj
        have htb := buildSegCompMask_testBit hStartEven hjBits oddPrimes 0 (fun d hd => ⟨(hOps.1 d hd).1, (hOps.1 d hd).2.1⟩)
        rw [Nat.zero_testBit] at htb
        set n := segStart + 2 * j + 1
        have hn3 : 3 ≤ n := by dsimp only [n]; unfold INIT_LIM_1E8 at hge; omega
        have hnOdd : n % 2 = 1 := by
          dsimp only [n]
          rw [Nat.add_mod, Nat.add_mod segStart (2 * j), hStartEven]; simp
        have hnLe : n ≤ endB := (show n ≤ (segIdx + 1) * width by
          dsimp only [n]; rw [hSegStart]; unfold bits at hjBits; unfold width; omega).trans hSegLe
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
        depth segStart (buildSegCompMask segStart bits oddPrimes 0) ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩
        (by rw [hSegStart]; exact hStartLe) hDivStart (by rw [hSegStart, hPowSeg]; nlinarith) hMask (by rw [hSegStart]; exact hInv)
      rwa [show segStart + 2 ^ (leafExp + depth + 1) = (segIdx + 1) * width by rw [hSegStart, hPowSeg]; ring] at hWalk


private theorem finish {i : ℕ} {ql qh ml mh : ℕ} (w : WalkState)
    (hRun : WalkInvChunk (i*width) ((i+1)*width) ((i+1)*width) w)
    (hok : finalOK w ql qh ml mh = true) :
    ChunkStateGood ((i+1)*width) ql qh ml mh ∧
      Buthe.PsiBoundOn (max CHECK_FROM_1E8 (i*width)) (max CHECK_FROM_1E8 ((i+1)*width)) := by
  rcases w with ⟨a,b,c,d,rem,ok⟩
  simp only [finalOK,Bool.and_eq_true,Nat.beq_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hokT,_⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  have hFinal := hRun hokT
  dsimp only at hFinal
  have hge : INIT_LIM_1E8 ≤ (i+1)*width := by unfold INIT_LIM_1E8 width; omega
  rw [max_eq_right hge] at hFinal
  exact ⟨hFinal.1,hFinal.2.2⟩

private theorem runner_eq {ds : List ℕ} {xs : List (ℕ×ℕ)} {i : ℕ}
    (hbank : xs = ds.map stamp) (hops : OddPrimesGood ((i+1)*width) ds)
    (pl ph ll lh : ℕ) (pp : List PPEntry) :
    runWide xs i ⟨pl,ph,ll,lh,pp,true⟩ = runPlain ds i ⟨pl,ph,ll,lh,pp,true⟩ := by
  let s := Nat.mul i width
  have hm : combine s xs 0 = buildSegCompMask s bits ds 0 :=
    (congrArg (fun ys => combine s ys 0) hbank).trans
      ((combine_eq (ds:=ds) s (fun d hd => ⟨(hops.1 d hd).1,(hops.1 d hd).2.1⟩) 0).trans
        (mergeMasks_eq s bits ds))
  exact (tree_eq INIT_LIM_1E8 CHECK_FROM_1E8 10 10 s (combine s xs 0)
    ⟨pl,ph,ll,lh,pp,true⟩).trans
      (congrArg (fun mask => walkTree INIT_LIM_1E8 CHECK_FROM_1E8 10 10 s mask
        ⟨pl,ph,ll,lh,pp,true⟩) hm)

theorem checkWide_sound {ds : List ℕ} {xs : List (ℕ×ℕ)} {i : ℕ}
    {pl ph ll lh ql qh ml mh : ℕ} {pp : List PPEntry}
    (hbank : xs = ds.map stamp)
    (hst : ChunkStateGood (max INIT_LIM_1E8 (i * width)) pl ph ll lh)
    (hops : OddPrimesGood ((i + 1)*width) ds)
    (hpp : PPValidRange (max INIT_LIM_1E8 (i * width)) ((i+1)*width) pp)
    (hok : finalOK (runWide xs i ⟨pl,ph,ll,lh,pp,true⟩) ql qh ml mh = true) :
    ChunkStateGood ((i+1)*width) ql qh ml mh ∧
      Buthe.PsiBoundOn (max CHECK_FROM_1E8 (i*width)) (max CHECK_FROM_1E8 ((i+1)*width)) := by
  have hInv0 : WalkInvChunk (i*width) ((i+1)*width) (i*width) ⟨pl,ph,ll,lh,pp,true⟩ := by
    intro _
    refine ⟨hst,hpp,?_⟩
    rw [← max_assoc, max_eq_left (by decide : INIT_LIM_1E8 ≤ CHECK_FROM_1E8)]
    intro x h1 h2
    exact False.elim ((not_lt.mpr h2) h1)
  have he := runner_eq (i:=i) hbank hops pl ph ll lh pp
  have hRun := runPlain_sound (segIdx:=i) hops le_rfl le_rfl hInv0
  exact finish (i:=i) _ hRun ((congrArg (fun w => finalOK w ql qh ml mh) he).symm.trans
    hok)

#print axioms checkWide_sound
end Psi094.Range32
