import Direct300.Kernel.Limits

/-! Enumeration is untrusted. A proposed sampling rate is discarded if the
number of sign changes does not match the count requested for the slice. -/
namespace Direct300.Kernel
set_option autoImplicit false

def rates : List ℕ := [64,128,256,512,1024,2048,4096,8192,16384,32768,65536,
  131072,262144,524288,1048576]

def countChanges (a b rate : ℕ) : ℕ := Id.run do
  let n := (b-a)*rate
  let mut prev : Option Bool := none
  let mut k := 0
  for j in [:n+1] do
    let x := if j == 0 then a*unit+1 else a*unit + j*(unit/rate)
    let some h := readHit x (j == 0 || j == n || rate ≥ 1024) | continue
    if let some b := prev then
      if b != h.neg then k := k+1
    prev := some h.neg
  return k

def countAt (s : Slice) (rate : ℕ) : ℕ := Id.run do
  let mut count := 0
  let mut x := s.lower
  for i in [:s.pages] do
    let y := cut s (i+1)
    count := count + countChanges x y rate
    x := y
  return count

def density (s : Slice) : Option ℕ :=
  rates.find? (fun rate => countAt s rate == s.expected)

structure Guard where
  lo : ℕ
  hi : ℕ
  points : List Bracket

def buffer (left : Bool) (t n : ℕ) : Option Guard := Id.run do
  for size in [20,32,48,64] do
    let a := if left then t-size else t
    let b := if left then t else t+size
    for d in [64,256,1024] do
      let ps := scan a b d false
      let xs := data ps
      if Psi094.Shard.inside (a*unit) (b*unit) xs &&
          (if left then before a b n xs else after a b n xs) then
        return some ⟨a,b,ps⟩
  return none

end Direct300.Kernel
