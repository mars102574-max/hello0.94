import Direct300.Kernel.Witness
import Direct300.Kernel.Proposal

namespace Direct300.Kernel
set_option autoImplicit false

def pitch : ℕ := unit / samplesPerUnit
theorem scan_grid : samplesPerUnit = 2^20 ∧ pitch = 2^60 ∧
    pitch * samplesPerUnit = unit := by decide +kernel

def readHit (x : ℕ) : Option Hit :=
  match rs x with
  | some neg => some ⟨x,neg,false⟩
  | none => (em x).map (fun b => ⟨x,b,true⟩)

def bisectWith (read : ℕ → Option Hit) : ℕ → Hit → Hit → Option Bracket
  | 0, l, r => if r.x == l.x + 1 && l.neg != r.neg then some ⟨l,r⟩ else none
  | k+1, l, r => do
    if r.x ≤ l.x || l.neg == r.neg then failure
    if r.x == l.x+1 then return ⟨l,r⟩
    let m ← read ((l.x+r.x)/2)
    if m.neg == l.neg then bisectWith read k m r else bisectWith read k l m

def bisect := bisectWith readHit

structure Model where
  series : Moments
  good : series.Valid

def model (c r n k : ℕ) : Option Model :=
  match h : Moments.build c r n k with
  | none => none
  | some p => some ⟨p,(Moments.build_ok h).1⟩

def degreeCandidates : List ℕ :=
  [1,2,4,8,16,24,32,40,48,56,64,72,80,96,112,128,160,192,256,384,512]

def tailBudget : ℕ := grid / 2^(coordinateBits+48)

def degreeChoice (r n : ℕ) : Option ℕ :=
  let u := Moments.limit r n
  degreeCandidates.find? fun (k : ℕ) =>
    decide (u < (k+1:ℚ) ∧ Moments.charge n k u ≤ tailBudget)

theorem degreeChoice_ok {r n k : ℕ} (h : degreeChoice r n = some k) :
    Moments.limit r n < (k+1:ℚ) ∧
    Moments.charge n k (Moments.limit r n) * 2^(coordinateBits+48) ≤ grid := by
  unfold degreeChoice at h
  have ok := List.find?_some h
  obtain ⟨hs,hc⟩ := of_decide_eq_true ok
  exact ⟨hs,(Nat.le_div_iff_mul_le (by decide : 0 < 2^(coordinateBits+48))).mp hc⟩

def chooseModel (c r n : ℕ) : Option Model :=
  (degreeChoice r n).bind (model c r n)

structure Tile where
  lowerN : Option ℕ
  low : Option Model
  high : Option Model
  precise : Thunk (Option Model)

def tile (a b : ℕ) : Tile :=
  let c := (a+b)/2
  let r := b-c
  let lo := Native.cutoff a unit
  let lowModel := lo.bind (chooseModel c r)
  let hi := Native.cutoff b unit
  let highModel := if hi == lo then lowModel else hi.bind (chooseModel c r)
  ⟨lo,lowModel,highModel,
    Thunk.mk (fun _ => chooseModel c r (cap b))⟩

namespace Tile

def modelAt (t : Tile) (x : ℕ) :=
  if Native.cutoff x unit == t.lowerN then t.low else t.high

def uniform (t : Tile) (a b : ℕ) : Option Bool :=
  if a < 128*unit then none else
    (t.modelAt a).bind fun m => m.series.siegelSpan a b

theorem uniform_ok {t : Tile} {a b : ℕ} {neg : Bool}
    (ok : t.uniform a b = some neg) {x : ℕ} (lo : a ≤ x) (hi : x ≤ b) :
    Fine.signed (x,neg) := by
  unfold uniform at ok
  split at ok
  · cases ok
  · obtain ⟨m,h,sign⟩ := Option.bind_eq_some_iff.mp ok
    exact Moments.siegelSpan_ok m.good sign lo hi

def sharp (t : Tile) (x : ℕ) : Option Bool := do
  let n ← Native.cutoff x unit
  if n < 8192 then failure
  let m ← t.modelAt x
  High.sign m.series x

theorem sharp_ok {t : Tile} {x : ℕ} {b : Bool} (h : t.sharp x = some b) :
    Fine.signed (x,b) := by
  simp only [sharp,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,h⟩ := h
  split at h
  · contradiction
  · obtain ⟨m,_,hs⟩ := Option.bind_eq_some_iff.mp h
    exact High.sign_ok m.good hs

def refineAt (t : Tile) (x : ℕ) : Option Hit :=
  match t.sharp x <|> t.precise.get.bind (fun m => m.series.euler x) with
  | some neg => some ⟨x,neg,true⟩
  | none => readHit x

def sample (t : Tile) (x : ℕ) : Option Hit :=
  match t.uniform x x with
  | some neg => some ⟨x,neg,false⟩
  | none => t.refineAt x

def suggest (t : Tile) (l r : Hit) : Option Bracket := do
  let m ← t.modelAt l.x
  let h ← High.Proposal.make m.series l.x r.x
  let read := fun x => (h.sign m.series x).map (fun b => Hit.mk x b true)
  bisectWith read coordinateBits l r

def confirm (t : Tile) (p : Bracket) : Bool :=
  p.right.x == p.left.x+1 && p.valid &&
    t.sharp p.left.x == some p.left.neg && t.sharp p.right.x == some p.right.neg

theorem confirm_ok {t : Tile} {p : Bracket} (h : t.confirm p = true) :
    p.right.x = p.left.x+1 ∧ Fine.HasRoot p.row := by
  simp only [confirm,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hw,hv⟩,hl⟩,hr⟩ := h
  exact ⟨hw,Bracket.root hv (sharp_ok hl) (sharp_ok hr)⟩

def cell (t : Tile) (a b : ℕ) : Option (List Bracket) := do
  if a = b then return []
  let l ← t.sample a
  let r ← t.sample b
  if l.neg == r.neg then return []
  if let some p := t.suggest l r then
    if t.confirm p then return [p]
  let p ← bisectWith t.sample coordinateBits l r
  return [p]

def sweep (t : Tile) (atX : ℕ → ℕ) : ℕ → ℕ → ℕ → Option (List Bracket)
  | 0, _, _ => none
  | k+1, i, j => do
    if i+1 == j then return ← t.cell (atX i) (atX j)
    if (t.uniform (atX i) (atX j)).isSome then return []
    let m := (i+j)/2
    let l ← t.sweep atX k i m
    let r ← t.sweep atX k m j
    return l ++ r

end Tile

private def scanTiles (atX : ℕ → ℕ) : ℕ → ℕ → ℕ → Option (List Bracket)
  | 0, _, _ => none
  | k+1, i, j => do
    let a := atX i
    let b := atX j
    let radius := (b-a+1)/2
    let batch := match Native.cutoff a unit with
      | none => false
      | some n => Native.cutoff b unit == some n &&
          Moments.limit radius n ≤ 12 && (degreeChoice radius n).isSome
    if b ≤ a + unit/2 || i+1 == j || batch then
      return ← (tile a b).sweep atX (k+1) i j
    let m := (i+j)/2
    let l ← scanTiles atX k i m
    let r ← scanTiles atX k m j
    return l ++ r

private def scanAt (lo start n spacing : ℕ) : Option (List Bracket) :=
  let atX := fun j => lo*unit + if start+j == 0 then 1 else (start+j)*spacing
  if n = 0 then (readHit (atX 0)).map (fun _ => [])
  else scanTiles atX (n.log2+2) 0 n

def scanCells (lo start n : ℕ) : Option (List Bracket) :=
  scanAt lo start n pitch

def rescanCells (lo start n extra : ℕ) : Option (List Bracket) :=
  if extra ≤ 60 then
    let factor := 2^extra
    scanAt lo (start*factor) (n*factor) (pitch/factor)
  else none

def rescan (a b extra : ℕ) : Option (List Bracket) :=
  if a < b then rescanCells a 0 ((b-a)*samplesPerUnit) extra else none

def scan (a b : ℕ) : Option (List Bracket) :=
  if a < b then scanCells a 0 ((b-a) * samplesPerUnit) else none

theorem rescan_zero (a b : ℕ) : rescan a b 0 = scan a b := by
  simp [rescan,rescanCells,scan,scanCells]

def cut (s : Slice) (i : ℕ) : ℕ :=
  if i == 0 then s.lower else if s.pages ≤ i then s.upper
  else s.lower + i*(s.upper-s.lower)/s.pages

def page (s : Slice) (i : ℕ) : Option (List Bracket) :=
  if i < s.pages then scan (cut s i) (cut s (i+1)) else none

end Direct300.Kernel
