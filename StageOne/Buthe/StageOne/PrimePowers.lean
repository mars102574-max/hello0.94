import Buthe.StageOne

namespace Buthe.StageOne

/-- A prime in the divisor sense, independently of the trial-division code. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

-- Name the actual private constants of the frozen leaf module without rebuilding it.
local macro "oddFactor" : term => return Lean.mkIdent <| .str (.str (.num `_private.Psi_Slice_Test_01 0) "PsiSlice") "firstOddFactor"
local macro "powerTest" : term => return Lean.mkIdent <| .str (.str (.num `_private.Psi_Slice_Test_01 0) "PsiSlice") "purePower"

private theorem odd_step (n d f : Nat) : oddFactor n d (f+1) =
    (if n < d*d then n else if n%d = 0 then d else oddFactor n (d+2) f) := rfl
private theorem power_step (p m f : Nat) : powerTest p m (f+1) =
    (m == 1 || (m % p == 0 && powerTest p (m/p) f)) := rfl

private def base (n : Nat) := if n % 2 = 0 then 2 else oddFactor n 3 n

private theorem executable_eq (n : Nat) : PsiSlice.primePowerBase n =
    (if n < 2 then 0 else if base n == n || powerTest (base n) (n/base n) n then base n else 0) := by
  rfl

private def Least (p n : Nat) : Prop := 2 ≤ p ∧ p ∣ n ∧ ∀ q, 2 ≤ q → q ∣ n → p ≤ q

private theorem finish {d n : Nat} (hn : 2 ≤ n) (stop : n < d*d)
    (none : ∀ q, 2 ≤ q → q < d → ¬ q ∣ n) : Least n n := by
  refine ⟨hn, Nat.dvd_refl _, fun q hq div => ?_⟩
  apply Nat.le_of_not_gt
  intro smaller
  obtain ⟨v, hv⟩ := div
  have vtwo : 2 ≤ v := by
    cases v with
    | zero => simp_all
    | succ v => cases v with
                | zero => simp_all
                | succ v => omega
  have qd : d ≤ q := Nat.le_of_not_gt (fun h => none q hq h ⟨v,hv⟩)
  have vd : d ≤ v := Nat.le_of_not_gt (fun h => none v vtwo h ⟨q, hv.trans (Nat.mul_comm ..)⟩)
  have := Nat.mul_le_mul qd vd
  omega

private theorem odd_least (n d fuel : Nat) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (odd : d % 2 = 1) (nodd : ¬ 2 ∣ n) (hf : n < d+fuel)
    (none : ∀ q, 2 ≤ q → q < d → ¬ q ∣ n) : Least (oddFactor n d fuel) n := by
  induction fuel generalizing d with
  | zero =>
    have h := Nat.mul_le_mul (Nat.le_refl d) (show 1 ≤ d by omega)
    change Least n n
    simp only [Nat.mul_one] at h
    exact finish hn (by omega) none
  | succ k ih =>
    rw [odd_step]
    split
    · next stop => exact finish hn stop none
    · split
      · next hit =>
        exact ⟨hd,Nat.dvd_of_mod_eq_zero hit, fun q hq div =>
          Nat.le_of_not_gt (fun lt => none q hq lt div)⟩
      · next miss =>
        apply ih (d+2) (by omega) (by omega) (by omega)
        intro q hq lt div
        if h : q < d then exact none q hq h div else
          if e : q = d then exact miss (Nat.dvd_iff_mod_eq_zero.mp (e ▸ div)) else
            have eq : q = d+1 := by omega
            exact nodd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega : q%2 = 0)) div)

private theorem least_base {n : Nat} (hn : 2 ≤ n) : Least (base n) n := by
  unfold base
  split
  · next h => exact ⟨Nat.le_refl _,Nat.dvd_of_mod_eq_zero h,fun _ hq _ => hq⟩
  · next h =>
    apply odd_least n 3 n hn (by decide) (by decide) (fun hd => h (Nat.dvd_iff_mod_eq_zero.mp hd)) (by omega)
    intro q lo hi hd
    have eq : q = 2 := by omega
    exact h (Nat.dvd_iff_mod_eq_zero.mp (eq ▸ hd))

private theorem least_prime {p n : Nat} (least : Least p n) : IsPrime p := by
  refine ⟨least.1, fun q div => ?_⟩
  have hp := least.1
  have up := Nat.le_of_dvd (by omega : 0 < p) div
  have qp := Nat.pos_of_dvd_of_pos div (by omega : 0 < p)
  if e : q = 1 then exact Or.inl e else
    exact Or.inr (Nat.le_antisymm up (least.2.2 q (by omega) (Nat.dvd_trans div least.2.1)))

private theorem power_iff (p m fuel : Nat) (hp : 2 ≤ p) (hm : 0 < m) (hf : m ≤ fuel+1) :
    powerTest p m fuel = true ↔ ∃ k, p^k = m := by
  induction fuel generalizing m with
  | zero =>
    have e : m = 1 := by omega
    subst m
    exact ⟨fun _ => ⟨0,rfl⟩,fun _ => rfl⟩
  | succ f ih =>
    rw [power_step, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro (rfl | ⟨hd,hh⟩)
      · exact ⟨0,rfl⟩
      · have hlt := Nat.div_lt_self hm (by omega : 1 < p)
        obtain ⟨k,hk⟩ := (ih (m/p) (Nat.div_pos (Nat.le_of_dvd hm hd) (by omega)) (by omega)).mp hh
        exact ⟨k+1, by rw [Nat.pow_succ,hk,Nat.div_mul_cancel hd]⟩
    · rintro ⟨k,rfl⟩
      cases k with
      | zero => exact Or.inl rfl
      | succ k =>
        have eq : p^(k+1)/p = p^k := by rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
        have lt := Nat.div_lt_self hm (by omega : 1 < p)
        have pos : 0 < p^k := Nat.pow_pos (by omega)
        exact Or.inr ⟨⟨p^k,Nat.mul_comm ..⟩, (ih _ (eq ▸ pos) (by omega)).mpr ⟨k,eq.symm⟩⟩

private theorem prime_div_power {p q k : Nat} (pp : IsPrime p) (qp : IsPrime q)
    (hd : p ∣ q^k) : p = q := by
  have hp := pp.1
  have hq := qp.1
  by_cases e : p = q
  · exact e
  · have g := pp.2 _ (Nat.gcd_dvd_left p q)
    have cop : p.Coprime q := by
      apply Nat.coprime_iff_gcd_eq_one.mpr
      rcases g with one | all
      · exact one
      · have d := Nat.gcd_dvd_right p q
        rw [all] at d
        rcases qp.2 p d with h | h <;> omega
    have cg := cop.pow_right k
    have d : p ∣ 1 := cg.dvd_of_dvd_mul_left (by simpa using hd)
    have := Nat.eq_one_of_dvd_one d
    omega

/-- The executable returns p exactly on positive powers of a prime p. -/
theorem primePowerBase_iff {n p : Nat} (hp : 0 < p) :
    PsiSlice.primePowerBase n = p ↔ IsPrime p ∧ ∃ k : Nat, n = p^(k+1) := by
  rw [executable_eq]
  by_cases small : n < 2
  · rw [ite_eq_left small]
    constructor
    · intro h; omega
    · rintro ⟨pr,k,eq⟩
      have two := pr.1
      have incr := Nat.mul_le_mul (show 1 ≤ p^k from Nat.pow_pos (by omega)) (Nat.le_refl p)
      rw [Nat.pow_succ] at eq
      omega
  · rw [ite_eq_right small]
    have least := least_base (n := n) (by omega)
    have pb := least_prime least
    have bp := pb.1
    have hn : 0 < n := by omega
    have hdiv := least.2.1
    have quot := power_iff (base n) (n/base n) n bp
      (Nat.div_pos (Nat.le_of_dvd hn hdiv) (by omega)) (Nat.le_succ_of_le (Nat.div_le_self ..))
    constructor
    · intro h
      split at h
      · next test =>
        subst p
        refine ⟨pb,?_⟩
        rcases Bool.or_eq_true_iff.mp test with e | e
        · exact ⟨0,by simpa using (beq_iff_eq.mp e).symm⟩
        · obtain ⟨k,hk⟩ := quot.mp e
          exact ⟨k, by rw [Nat.pow_succ,hk,Nat.div_mul_cancel hdiv]⟩
      · omega
    · rintro ⟨pp,k,hk⟩
      have d : base n ∣ p^(k+1) := hk ▸ hdiv
      have eq := prime_div_power pb pp d
      rw [ite_eq_left, eq]
      apply Bool.or_eq_true_iff.mpr
      apply Or.inr
      apply quot.mpr
      refine ⟨k,?_⟩
      rw [eq, hk, Nat.pow_succ, Nat.mul_div_cancel _ hp]

end Buthe.StageOne
