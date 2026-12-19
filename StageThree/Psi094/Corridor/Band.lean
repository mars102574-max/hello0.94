import Psi094.Corridor.Error

/-! A band has two data obligations. The certified boxes need to reach
the chosen height, and the frozen signed sums must meet the band budget
on every real point. The zero count is checked separately. -/
namespace Psi094.Corridor
open Buthe Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedWeighted
open Psi094.Tail Psi094.Weight Psi094.Midpoint
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def costs (s t H δ : ℝ) :=
  contour s t H + (686/100)*(30/H + 7/1000000000) + (1/10^12 + 3697*δ)

def Controls (l u H : ℕ) (bs : List ZeroBox) (B : ℝ) : Prop :=
  ∀ x : ℝ, (l:ℝ) < x → x ≤ (u:ℝ) → demand H bs x ≤ B

def Covered (l u H : ℕ) (δ B : ℝ) : Prop :=
  ∀ {bs : List ZeroBox}, ValidWideZeroList 0 H bs → (∀ b ∈ bs, Fine δ b) →
    Controls l u H bs B → Buthe.PsiBoundOn l u

theorem band {l u H s t : ℕ} {B δ : ℝ}
    (hl : 4294967296 ≤ l) (hu : u ≤ 10^19)
    (h0 : 0 < s) (hs : s^2 ≤ l) (ht : u ≤ t^2)
    (hh : 2000 ≤ H) (hm : H ≤ 37500000000)
    (hd : ((positive H).card:ℝ)/H ≤ 343/100)
    (hw : 0 ≤ δ) (hw1 : δ ≤ 1)
    (hc : costs s t H δ + B ≤ 47/50) : Covered l u H δ B := by
  intro bs hv hf hb
  have hH : 2000 ≤ (H:ℝ) := by exact_mod_cast hh
  have hHp : 0 < (H:ℝ) := by linarith
  have hH' : (H:ℝ) ≤ 40000000000 := by exact_mod_cast hm.trans (by decide : 37500000000 ≤ 40000000000)
  have ht' : Real.log (u:ℝ) ≤ 44 := by
    by_cases hu0 : u = 0
    · simp [hu0]
    exact log_stop (by positivity) (by exact_mod_cast hu)
  have mid := numeric hH ht' hw hw1 hv hf (Mass.through hm) hd
  have hr := drift hHp hd
  refine approx_psi (by linarith : 200 ≤ (H:ℝ))
    (of_list le_rfl (by linarith) hv _) (by omega) ?_
  intro x hxl hxu
  have hl' : (4294967296:ℝ) ≤ x := le_trans (by exact_mod_cast hl) hxl.le
  have hu' : x ≤ ((10^19:ℕ):ℝ) := le_trans hxu (by exact_mod_cast hu)
  have hsl : (s:ℝ) ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by positivity) (by linarith)).mpr
    exact le_trans (by exact_mod_cast hs) hxl.le
  have htu : Real.sqrt x ≤ (t:ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    exact le_trans hxu (by exact_mod_cast ht)
  have he := error hl' hu' hHp hH' (by exact_mod_cast h0) hsl htu
  obtain ⟨hp,hn⟩ := paired (by linarith : 200 ≤ (H:ℝ)) (by linarith : 3 ≤ x) hv
  have h := hb x hxl hxu
  unfold costs at hc
  dsimp only
  constructor <;> linarith only [h,he,hp,hn,hr,mid,hc]

theorem density {e : Endpoint} (hok : e.check = true)
    (hd : 100*e.hi ≤ 343*e.t) (hp : 0 < e.t) : ((positive e.t).card:ℝ)/e.t ≤ 343/100 := by
  have hn := (endpoint_count e hok).2
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (positive e.t).card * 100 ≤ 343*e.t := by omega
  exact_mod_cast this

theorem Covered.segment {l u H : ℕ} {δ B : ℝ} {xs : List ZeroBox}
    (h : Covered l u H δ B) (hd : 1/(2:ℝ)^64 ≤ δ)
    (hs : Segment δ 1146 H xs) (hc : Controls l u H (first1146++xs) B) :
    Buthe.PsiBoundOn l u := by
  obtain ⟨hv,hf⟩ := complete hd hs
  exact h hv hf hc

#print axioms band
#print axioms density
end
end Psi094.Corridor
