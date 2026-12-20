import Direct300.Kernel.IntegralNode

namespace Direct300.Kernel.High
open Native Enclosure Complex Zeta.RiemannSiegel Zeta.RiemannSiegel.HighOrder
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def accumulate (f : ℕ → Option Box) : ℕ → ℕ → ℕ → Option Box
  | 0, _, _ => none
  | k+1, l, u =>
    if u = l+1 then f l
    else
      let m := (l+u)/2
      (accumulate f k l m).bind fun a => (accumulate f k m u).map a.add

theorem accumulate_ok {f : ℕ → Option Box} {g : ℕ → ℂ}
    (hf : ∀ i z, f i = some z → z.Fits (g i)) {k l u : ℕ} (hl : l < u)
    {b : Box} (h : accumulate f k l u = some b) :
    b.Fits (∑ i ∈ Finset.Ico l u, g i) := by
  induction k generalizing l u b with
  | zero => cases h
  | succ k ih =>
    rw [accumulate] at h
    split at h
    · rename_i e
      subst u
      rw [Finset.sum_Ico_succ_top le_rfl,Finset.Ico_self,Finset.sum_empty,zero_add]
      exact hf l b h
    · rename_i e
      obtain ⟨a,ha,x,hx,rfl⟩ := by
        simpa only [Option.bind_eq_some_iff,Option.map_eq_some_iff] using h
      have h₁ : l < (l+u)/2 := by omega
      have h₂ : (l+u)/2 < u := by omega
      rw [← Finset.sum_Ico_consecutive _ h₁.le h₂.le]
      exact (ih h₁ ha).add (ih h₂ hx)

def sum (f : ℕ → Option Box) (n : ℕ) := accumulate f (n.log2+2) 0 n

def parallel (f : ℕ → Option Box) : ℕ → ℕ → ℕ → ℕ → Option Box
  | 0, k, l, u => accumulate f k l u
  | _+1, 0, _, _ => none
  | d+1, k+1, l, u =>
    if u ≤ l+64 then accumulate f (k+1) l u else
      let m := (l+u)/2
      let right := Task.spawn fun _ => parallel f d k m u
      Moments.joinTask right (fun _ => parallel f d k l m) fun a b =>
        a.bind fun v => b.map v.add

theorem parallel_eq (f : ℕ → Option Box) (d k l u : ℕ) :
    parallel f d k l u = accumulate f k l u := by
  induction d generalizing k l u with
  | zero => rfl
  | succ d ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [parallel]
      split
      · rfl
      · rename_i hu
        rw [accumulate,ite_eq_right (by omega : u ≠ l+1)]
        simp only [Moments.joinTask,Task.spawn,ih]

theorem sum_ok {f : ℕ → Option Box} {g : ℕ → ℂ}
    (hf : ∀ i z, f i = some z → z.Fits (g i)) {n : ℕ} (hn : 0 < n)
    {z : Box} (h : sum f n = some z) : z.Fits (∑ i ∈ Finset.range n, g i) := by
  simpa only [Nat.Ico_zero_eq_range] using accumulate_ok hf hn h

namespace Params

def panel (a : Params) (j : ℕ) : Option Box :=
  (sum (fun i => (a.node (Rule.sample j i)).map (Box.rat (Rule.weight i)).mul) 64).map
    (fun b => b.divN 256)

theorem panel_ok {a : Params} {t : ℝ} {ν : ℕ} (ha : a.Correct t ν)
    (j : ℕ) (z : Box) (h : a.panel j = some z) : z.Fits (Rule.panel (approx t ν) j) := by
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
  have hf (i : ℕ) (b : Box)
      (hb : (a.node (Rule.sample j i)).map (Box.rat (Rule.weight i)).mul = some b) :
      b.Fits (((Rule.weight i:ℝ):ℂ) * approx t ν (Rule.sample j i)) := by
    obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp hb
    exact (Box.rat_ok _).mul (node_ok ha hr)
  have h₁ := (sum_ok hf (by decide : 0 < 64) hv).divN 256
  simpa only [Rule.panel,div_eq_inv_mul,Nat.cast_ofNat,mul_one] using h₁

def correction (a : Params) : Option Box :=
  (parallel a.panel 4 ((1536:ℕ).log2+2) 0 1536).map fun g =>
    a.prefactor.mul (((Box.integer 1).add Box.imag).mul g)

theorem correction_ok {a : Params} {t : ℝ} {ν : ℕ} (ha : a.Correct t ν)
    {b : Box} (h : a.correction = some b) : b.Fits (Rule.contourSum t ν) := by
  rw [correction,parallel_eq] at h
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ha.prefactor.mul ((Box.one_ok.add Box.imag_ok).mul
    (sum_ok (panel_ok ha) (by decide) hv))

end Params
end Direct300.Kernel.High
