import Direct300.Kernel.Witness

/-! One fixed sampling lattice and a one-tick Q80 acceptance rule.
An undecided sign or insufficient separation stops the certificate. -/
namespace Direct300.Kernel
set_option autoImplicit false

def pitch : ℕ := unit / samplesPerUnit
theorem scan_grid : samplesPerUnit = 2^20 ∧ pitch = 2^60 ∧
    pitch * samplesPerUnit = unit := by decide +kernel

/-- Both methods use the same 512-bit grid. EM handles an inconclusive RS remainder. -/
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

/-- Search n consecutive fixed cells starting at the given Q80 offset.
Only the first sample is displaced by one tick to exclude the lower endpoint. -/
def scanCells (lo start n : ℕ) : Option (List Bracket) := do
  let mut hits : Array Bracket := #[]
  let mut prev ← readHit (lo*unit + if start == 0 then 1 else start*pitch)
  for j in [:n] do
    let r ← readHit (lo*unit + (start+j+1)*pitch)
    if prev.neg != r.neg then
      let p ← bisect coordinateBits prev r
      hits := hits.push p
    prev := r
  return hits.toList

def scan (a b : ℕ) : Option (List Bracket) :=
  if a < b then scanCells a 0 ((b-a) * samplesPerUnit) else none

def cut (s : Slice) (i : ℕ) : ℕ :=
  if i == 0 then s.lower else if s.pages ≤ i then s.upper
  else s.lower + i*(s.upper-s.lower)/s.pages

def page (s : Slice) (i : ℕ) : Option (List Bracket) :=
  if i < s.pages then scan (cut s i) (cut s (i+1)) else none

end Direct300.Kernel
