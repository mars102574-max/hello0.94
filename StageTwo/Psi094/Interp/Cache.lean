import Psi094.Interp.Bracket

/-! Many endpoint stencils overlap. Check expensive grid values in runs,
then verify that every requested stencil is an exact slice of a checked
run at the same absolute index. No approximate comparisons are used here. -/
namespace Psi094.Interp.Cache
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.OSFFTSincNarrow
set_option autoImplicit false
set_option maxHeartbeats 400000

abbrev Run := Nat × List CN48

def agrees : List CN48 → List CN48 → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as, b::bs => Nat.beq a.re b.re && Nat.beq a.im b.im && agrees as bs

def covers (rs : List Run) : List Nat → List Run → Bool
  | [], [] => true
  | k::ks, st::ss =>
    match rs[k]? with
    | none => false
    | some r =>
      Nat.ble r.1 st.1 && agrees st.2 (r.2.drop (Nat.sub st.1 r.1)) &&
      covers rs ks ss
  | _, _ => false

theorem agrees_sound {xs ys : List CN48} (h : agrees xs ys = true) :
    ∀ (j : Nat) (hj : j < xs.length), ∃ h' : j < ys.length, xs[j] = ys[j] := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    cases ys with
    | nil => cases h
    | cons b bs =>
      simp only [agrees,Bool.and_eq_true,Nat.beq_eq] at h
      intro j hj
      cases j with
      | zero =>
        refine ⟨by simp,?_⟩
        simp only [List.getElem_cons_zero]
        obtain ⟨⟨hre,him⟩,_⟩ := h
        cases a; cases b
        simp_all only
      | succ j =>
        obtain ⟨h',he⟩ := ih h.2 j (by simpa using hj)
        exact ⟨by simpa using h',by simpa using he⟩

def certified (P : ℕ → CN48 → Prop) (rs : List Run) : Prop :=
  ∀ r ∈ rs, ∀ (j : Nat) (hj : j < r.2.length), P (r.1+j) (r.2[j]'hj)

theorem append {P : ℕ → CN48 → Prop} {rs ss : List Run}
    (h : certified P rs) (g : certified P ss) : certified P (rs ++ ss) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (h r) (g r)

theorem covers_sound {P : ℕ → CN48 → Prop} {ks : List Nat} {rs ss : List Run}
    (h : covers rs ks ss = true) (g : certified P rs) : certified P ss := by
  induction ks generalizing ss with
  | nil =>
    cases ss with
    | nil => simp [certified]
    | cons => cases h
  | cons k ks ih =>
    cases ss with
    | nil => cases h
    | cons st ss =>
      simp only [covers] at h
      cases hr : rs[k]? with
      | none => simp [hr] at h
      | some r =>
        simp only [hr,Bool.and_eq_true,Nat.ble_eq,nat_sub_eq] at h
        obtain ⟨⟨hle,hsub⟩,ht⟩ := h
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · intro j hj
          obtain ⟨h',he⟩ := agrees_sound hsub j hj
          have hm : r ∈ rs := List.mem_of_getElem? hr
          rw [List.getElem_drop] at he
          have hj' : x.1-r.1+j < r.2.length := by rw [List.length_drop] at h';omega
          have hi : r.1+(x.1-r.1+j) = x.1+j := by omega
          rw [he,← hi]
          exact g r hm _ hj'
        · exact ih ht x hx

def sampleOK (cert : OSWindowCert) (eps m : Nat) (v : CN48) : Prop :=
  ‖cn48Val v - centeredMainPoly cert.ν (((cert.t0Num : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ)) +
    (m:ℝ) * ((cert.hNum : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ)))‖ ≤ (eps:ℝ) / Q48R

#print axioms covers_sound
end Psi094.Interp.Cache
