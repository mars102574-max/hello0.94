import Direct300.Kernel.Witness

/-! Candidate generation. A skipped or unresolved sign cannot create a proof.
Counts, disjointness and all chosen signs are checked independently. -/
namespace Direct300.Kernel
set_option autoImplicit false

def readHit (x : ℕ) (allowEM : Bool) : Option Hit :=
  match rs x with
  | some neg => some ⟨x, neg, false⟩
  | none => if allowEM then (em x).map (fun b => ⟨x,b,true⟩) else none

def bisect (fine : Bool) : ℕ → Hit → Hit → Bracket
  | 0, l, r => ⟨l,r⟩
  | k+1, l, r =>
    if r.x ≤ l.x + (if fine then 1 else unit/512) then ⟨l,r⟩ else
    match readHit ((l.x+r.x)/2) fine with
    | none => ⟨l,r⟩
    | some m =>
      if m.neg == l.neg then bisect fine k m r else bisect fine k l m

/-- The endpoints follow the strict lower and inclusive upper convention of Sheet. -/
def scan (a b rate : ℕ) (fine : Bool) : List Bracket := Id.run do
  let mut hits : Array Bracket := #[]
  let mut prev : Option Hit := none
  let n := (b-a)*rate
  for j in [:n+1] do
    let x := if j == 0 then a*unit+1 else a*unit + j*(unit/rate)
    let some r := readHit x (fine && (j == 0 || j == n || rate ≥ 1024)) | continue
    if let some l := prev then
      if l.neg != r.neg then
        hits := hits.push (bisect fine 24 l r)
    prev := some r
  return hits.toList

def usableCut (a : ℕ) : Bool :=
  match rs (a*unit), rs (a*unit+1) with
  | some l, some r => l == r
  | _, _ => false

def cut (s : Slice) (i : ℕ) : ℕ := Id.run do
  if i == 0 then return s.lower
  if s.pages ≤ i then return s.upper
  let x := s.lower + i*(s.upper-s.lower)/s.pages
  for y in [x,x-1,x+1,x-2,x+2,x-3,x+3] do
    if usableCut y then return y
  return x

def page (s : Slice) (i rate : ℕ) : List Bracket :=
  scan (cut s i) (cut s (i+1)) rate true

end Direct300.Kernel
