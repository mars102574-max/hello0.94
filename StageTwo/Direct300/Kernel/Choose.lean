import Direct300.Kernel.Limits

namespace Direct300.Kernel
set_option autoImplicit false

structure Guard where
  lo : ℕ
  hi : ℕ
  points : List Bracket

/-- The two buffers have fixed length and use the same scan as the body. -/
def guardHeight : ℕ := 64

def buffer (left : Bool) (t n : ℕ) : Option Guard := do
  let a := if left then t-guardHeight else t
  let b := if left then t else t+guardHeight
  let ps ← scan a b
  let xs := data ps
  if Psi094.Shard.inside (a*unit) (b*unit) xs &&
      (if left then before a b n xs else after a b n xs) then
    some ⟨a,b,ps⟩
  else none

end Direct300.Kernel
