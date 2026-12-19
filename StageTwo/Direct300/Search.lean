import Direct300.Schedule

/- Candidate selection at 300 bits without a zero table.
   Only Certified.leaf turns a separately verified sheet and counts into evidence. -/
namespace Direct300
set_option autoImplicit false

structure Cell where
  a : Nat
  b : Nat
  minus : Bool
  deriving Repr, Inhabited

/-- A sign at each numerator over 2^102, with true for a negative sign. -/
abbrev Ask := Array Nat → IO (Array Bool)

def scan (ask : Ask) (lo hi samplesPerUnit : Nat) : IO (Array Cell) := do
  let n := (hi-lo)*samplesPerUnit
  let x := lo*unitD+1
  let pitch := unitD/samplesPerUnit
  let pts := (Array.range (n+1)).map fun j => min (hi*unitD-1) (x+j*pitch)
  let signs ← ask pts
  unless signs.size == pts.size do throw <| IO.userError "sign count"
  let mut cells := #[]
  for j in [:n] do
    if signs[j]! != signs[j+1]! then
      cells := cells.push ⟨pts[j]!,pts[j+1]!,signs[j]!⟩
  return cells

def refineAll (ask : Ask) (initial : Array Cell) : IO (Array Cell) := do
  let mut ns := initial
  for _ in [:102] do
    let mut mids := #[]
    for c in ns do
      if c.a+2 < c.b then
        mids := mids.push (c.a + 2*((c.b-c.a)/4))
    if mids.isEmpty then break
    let ans ← ask mids
    unless ans.size == mids.size do throw <| IO.userError "sign count"
    let mut j := 0
    for i in [:ns.size] do
      let c := ns[i]!
      if c.a+2 < c.b then
        let p := mids[j]!
        unless c.a < p && p < c.b do throw <| IO.userError "invalid bisection"
        ns := ns.set! i (if c.minus == ans[j]! then { c with a := p } else { c with b := p })
        j := j+1
  -- Reevaluate the final two endpoints independently, after all choices.
  let ls ← ask (ns.map Cell.a)
  let rs ← ask (ns.map Cell.b)
  unless ls.size == ns.size && rs.size == ns.size do throw <| IO.userError "endpoint count"
  let mut last := 0
  for i in [:ns.size] do
    let c := ns[i]!
    unless last < c.a && c.a+2 == c.b && c.a%2 == 1 &&
           ls[i]! == c.minus && ls[i]! != rs[i]! do
      throw <| IO.userError s!"failed final enclosure {i}"
    last := c.b
  return ns

/-- N asks for a prefix count. B tests a page boundary. Both answers are hints. -/
abbrev Query := String → IO Nat
def Slice.cut (spec : Slice) (q : Query) (i : Nat) : IO Nat := do
  if i == 0 then return spec.lower
  if i == spec.pages then return spec.upper
  let x := spec.lower + i*(spec.upper-spec.lower)/spec.pages
  for v in [x,x-1,x+1,x-2,x+2,x-3,x+3] do
    if (← q s!"B {v}") == 1 then return v
  throw <| IO.userError s!"uncertain boundary {x}"

structure Data where
  lo : Nat
  hi : Nat
  l : Nat
  r : Nat
  rate : Nat
  cells : Array Cell

def Slice.search (spec : Slice) (ask : Ask) (q : Query) (a b : Nat) : IO Data := do
  unless spec.lower-32 ≤ a && a < b && b ≤ spec.upper+32 && b-a ≤ 32 do
    throw <| IO.userError "window out of bounds"
  let l ← q s!"N {a}"
  let r ← q s!"N {b}"
  unless l ≤ r && (a != spec.lower || l == spec.prefixLo) && (b != spec.upper || r == spec.prefixHi) do
    throw <| IO.userError "assignment count mismatch"
  for rate in [64,128,256,512,1024,2048,4096,8192] do
    let raw ← scan ask a b rate
    if raw.size > r-l then throw <| IO.userError "excess changes"
    if raw.size == r-l then
      let cells ← refineAll ask raw
      return ⟨a,b,l,r,rate,cells⟩
  throw <| IO.userError s!"unresolved window {a} {b}"

def Slice.page (spec : Slice) (ask : Ask) (q : Query) (i : Nat) : IO Data := do
  unless i < spec.pages do throw <| IO.userError "page index"
  spec.search ask q (← spec.cut q i) (← spec.cut q (i+1))

end Direct300
