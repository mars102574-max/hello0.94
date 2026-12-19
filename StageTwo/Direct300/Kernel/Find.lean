import Direct300.Kernel.Witness

namespace Direct300.Kernel
set_option autoImplicit false

def pitch : ℕ := unit / samplesPerUnit
theorem scan_grid : samplesPerUnit = 2^20 ∧ pitch = 2^60 ∧
    pitch * samplesPerUnit = unit := by decide +kernel

def readHit (x : ℕ) : Option Hit :=
  match rs x with
  | some neg => some ⟨x,neg,false⟩
  | none => (em x).map (fun b => ⟨x,b,true⟩)

def bisect : ℕ → Hit → Hit → Option Bracket
  | 0, l, r => if r.x == l.x + 1 && l.neg != r.neg then some ⟨l,r⟩ else none
  | k+1, l, r => do
    if r.x ≤ l.x || l.neg == r.neg then failure
    if r.x == l.x+1 then return ⟨l,r⟩
    let m ← readHit ((l.x+r.x)/2)
    if m.neg == l.neg then bisect k m r else bisect k l m

private def scanAt (lo start n spacing : ℕ) : Option (List Bracket) := do
  let mut hits : Array Bracket := #[]
  let mut prev ← readHit (lo*unit + if start == 0 then 1 else start*spacing)
  for j in [:n] do
    let r ← readHit (lo*unit + (start+j+1)*spacing)
    if prev.neg != r.neg then
      let p ← bisect coordinateBits prev r
      hits := hits.push p
    prev := r
  return hits.toList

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
