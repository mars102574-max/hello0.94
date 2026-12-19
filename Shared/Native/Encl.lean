/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Native.Eval.Encl
public import Enclosure.Arith
public import Enclosure.Images

@[expose] public section

namespace Native

open Enclosure

namespace Encl

def Encloses (e : Encl) (x : ℝ) : Prop := Real.IsNear x e.neg e.cn e.cd e.rn e.rd

theorem const_encloses (neg : Bool) (cn cd : ℕ) : (const neg cn cd).Encloses (sfrac neg cn cd) :=
  Real.IsNear.const neg cn cd

theorem negate_encloses {e : Encl} {x : ℝ} (h : e.Encloses x) : e.negate.Encloses (-x) :=
  Real.IsNear.neg h

theorem add_encloses {ex ey e : Encl} {x y : ℝ} (hx : ex.Encloses x) (hy : ey.Encloses y)
    (h : add ex ey = some e) : e.Encloses (x + y) := by
  simp only [add] at h
  split at h
  · rename_i hc
    simp only [denomsPos, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hcdx, hrdx⟩, hcdy, hrdy⟩, hnum⟩ := hc
    cases h
    exact Real.IsNear.add hx hy hcdx hcdy hrdx hrdy hnum
  · cases h

theorem sub_encloses {ex ey e : Encl} {x y : ℝ} (hx : ex.Encloses x) (hy : ey.Encloses y)
    (h : sub ex ey = some e) : e.Encloses (x - y) := by
  rw [sub_eq_add_neg]
  exact add_encloses hx (negate_encloses hy) h

theorem mul_encloses {ex ey e : Encl} {x y : ℝ} (hx : ex.Encloses x) (hy : ey.Encloses y)
    (h : mul ex ey = some e) : e.Encloses (x * y) := by
  simp only [mul] at h
  split at h
  · rename_i hc
    simp only [denomsPos, Bool.and_eq_true] at hc
    obtain ⟨⟨hcdx, hrdx⟩, hcdy, hrdy⟩ := hc
    cases h
    exact Real.IsNear.mul hx hy hcdx hcdy hrdx hrdy
  · cases h

theorem recentre_encloses {e e' : Encl} {Q : ℕ} {x : ℝ} (hx : e.Encloses x)
    (h : recentre e Q = some e') : e'.Encloses x := by
  simp only [recentre] at h
  split at h
  · rename_i hc
    cases h
    exact Real.IsNear.recentre' hx hc
  · cases h

theorem invPos_encloses {e e' : Encl} {Q : ℕ} {x : ℝ} (hx : e.Encloses x)
    (h : invPos e Q = some e') : e'.Encloses x⁻¹ := by
  obtain ⟨neg, cn, cd, rn, rd⟩ := e
  simp only [invPos] at h
  split at h
  · rename_i hc
    simp only [denomsPos, Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨⟨hneg, hcd, hrd⟩, hQ⟩, hpos⟩, hlo⟩, hhi⟩ := hc
    subst hneg
    cases h
    exact Real.IsNear.inv_image hx hcd hrd hQ hpos hlo hhi
  · cases h

theorem inv_encloses {e e' : Encl} {Q : ℕ} {x : ℝ} (hx : e.Encloses x)
    (h : inv e Q = some e') : e'.Encloses x⁻¹ := by
  simp only [inv] at h
  split at h
  · obtain ⟨e₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp h
    have := negate_encloses (invPos_encloses (negate_encloses hx) h₀)
    rwa [inv_neg, neg_neg] at this
  · exact invPos_encloses hx h

theorem sqrt_encloses {e e' : Encl} {Q : ℕ} {x : ℝ} (hx : e.Encloses x)
    (h : sqrt e Q = some e') : e'.Encloses (Real.sqrt x) := by
  obtain ⟨neg, cn, cd, rn, rd⟩ := e
  simp only [sqrt] at h
  split at h
  · rename_i hc
    simp only [denomsPos, Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨⟨hneg, hcd, hrd⟩, hQ⟩, hge⟩, hlo⟩, hhi⟩ := hc
    subst hneg
    cases h
    exact Real.IsNear.sqrt_image hx hcd hrd hQ hge hlo hhi
  · cases h

theorem addR_encloses {ex ey e : Encl} {Q : ℕ} {x y : ℝ} (hx : ex.Encloses x)
    (hy : ey.Encloses y) (h : addR ex ey Q = some e) : e.Encloses (x + y) := by
  obtain ⟨s, hs, he⟩ := Option.bind_eq_some_iff.mp h
  exact recentre_encloses (add_encloses hx hy hs) he

theorem subR_encloses {ex ey e : Encl} {Q : ℕ} {x y : ℝ} (hx : ex.Encloses x)
    (hy : ey.Encloses y) (h : subR ex ey Q = some e) : e.Encloses (x - y) := by
  obtain ⟨s, hs, he⟩ := Option.bind_eq_some_iff.mp h
  exact recentre_encloses (sub_encloses hx hy hs) he

theorem mulR_encloses {ex ey e : Encl} {Q : ℕ} {x y : ℝ} (hx : ex.Encloses x)
    (hy : ey.Encloses y) (h : mulR ex ey Q = some e) : e.Encloses (x * y) := by
  obtain ⟨s, hs, he⟩ := Option.bind_eq_some_iff.mp h
  exact recentre_encloses (mul_encloses hx hy hs) he

end Encl

end Native
