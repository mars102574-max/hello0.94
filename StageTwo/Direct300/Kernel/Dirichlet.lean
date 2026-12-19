import Direct300.Kernel.Signs

/-! The Euler–Maclaurin branch uses a balanced sum of complex rectangles.
Only logarithms and reciprocal square roots of integers are cached. -/
namespace Direct300.Kernel
open Native Enclosure
set_option autoImplicit false
set_option maxHeartbeats 1600000

abbrev grid := dyadic W
theorem good : tab512.Valid := termTable_valid 64 W

abbrev Rect := Encl × Encl
def Holds (p : Rect) (z : ℂ) := p.1.Encloses z.re ∧ p.2.Encloses z.im

def plus (a b : Rect) : Option Rect :=
  (a.1.addR b.1 grid).bind fun r =>
  (a.2.addR b.2 grid).map fun i => (r,i)

def times (a b : Rect) : Option Rect :=
  (a.1.mulR b.1 grid).bind fun ac =>
  (a.2.mulR b.2 grid).bind fun bd =>
  (a.1.mulR b.2 grid).bind fun ad =>
  (a.2.mulR b.1 grid).bind fun bc =>
  (ac.subR bd grid).bind fun r =>
  (ad.addR bc grid).map fun i => (r,i)

theorem plus_ok {a b c : Rect} {x y : ℂ} (ha : Holds a x) (hb : Holds b y)
    (ok : plus a b = some c) : Holds c (x+y) := by
  simp only [plus,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok
  obtain ⟨r,hr,i,hi,rfl⟩ := ok
  exact ⟨Encl.addR_encloses ha.1 hb.1 hr, Encl.addR_encloses ha.2 hb.2 hi⟩

theorem times_ok {a b c : Rect} {x y : ℂ} (ha : Holds a x) (hb : Holds b y)
    (ok : times a b = some c) : Holds c (x*y) := by
  simp only [times,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok
  obtain ⟨_,hac,_,hbd,_,had,_,hbc,r,hr,i,hi,rfl⟩ := ok
  exact ⟨Encl.subR_encloses (Encl.mulR_encloses ha.1 hb.1 hac)
      (Encl.mulR_encloses ha.2 hb.2 hbd) hr,
    Encl.addR_encloses (Encl.mulR_encloses ha.1 hb.2 had)
      (Encl.mulR_encloses ha.2 hb.1 hbc) hi⟩

noncomputable def argZ (x : ℕ) : ℂ := 1/2 + Complex.I * (sfrac false x unit:ℝ)

def powerTerm (x n : ℕ) : Option Rect :=
  tab512.H.bind fun h =>
  (lgAt tab512 n W).bind fun l =>
  (isqAt tab512 n).bind fun v =>
  (Fx.cosSinT grid h tab512.trig (Fx.mul grid (Fx.ofRat false x unit grid) l)).map
    fun cs => (Fx.toEncl grid (Fx.mul grid v cs.1), Fx.toEncl grid (Fx.mul grid v cs.2.neg))

theorem powerTerm_ok {x n : ℕ} {p : Rect} (hn : 0 < n) (ok : powerTerm x n = some p) :
    Holds p ((n:ℂ) ^ (-argZ x)) := by
  simp only [powerTerm,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok
  obtain ⟨h,hh,l,hl,v,hv,cs,hcs,rfl⟩ := ok
  have ht := Fx.ofRat_encloses good.Q (by decide : 0 < unit) false (a:=x)
  have ha := Fx.mul_encloses good.Q ht (lgAt_encloses good hl)
  obtain ⟨hc,hs⟩ := Fx.cosSinT_encloses good.Q (good.H h hh) good.trig ha hcs
  have hq := isqAt_encloses good hv
  rw [argZ, BSN.cpow_neg_s_mk _ x unit n rfl (Nat.ble_eq.mpr hn)]
  rw [sfrac_false_div n 1,Nat.cast_one,div_one]
  exact ⟨Fx.toEncl_encloses (Fx.mul_encloses good.Q hq hc),
    Fx.toEncl_encloses (Fx.mul_encloses good.Q hq (Fx.neg_encloses hs))⟩

def headPart (x : ℕ) : ℕ → ℕ → ℕ → Option Rect
  | 0, _, _ => none
  | k+1, a, b =>
    if b = a+1 then powerTerm x a
    else
      let m := (a+b)/2
      (headPart x k a m).bind fun l =>
      (headPart x k m b).bind fun r => plus l r

theorem headPart_ok {x k a b : ℕ} {p : Rect} (ha : 0 < a) (hab : a < b)
    (ok : headPart x k a b = some p) :
    Holds p (∑ n ∈ Finset.Ico a b, (n:ℂ)^(-argZ x)) := by
  induction k generalizing a b p with
  | zero => simp [headPart] at ok
  | succ k ih =>
    rw [headPart] at ok
    split at ok
    · rename_i e
      subst b
      rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
      exact powerTerm_ok ha ok
    · rename_i e
      let m := (a+b)/2
      have h₁ : a < m := by unfold m; omega
      have h₂ : m < b := by unfold m; omega
      simp only [Option.bind_eq_some_iff] at ok
      obtain ⟨l,hl,r,hr,h⟩ := ok
      rw [← Finset.sum_Ico_consecutive _ h₁.le h₂.le]
      exact plus_ok (ih ha h₁ hl) (ih (ha.trans h₁) h₂ hr) h

end Direct300.Kernel
