import Direct300.Schedule

namespace Direct300.S1615

def slice : Slice := ⟨5999677517, 6003216056, 18789231203, 18800876212, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221159 := by decide +kernel

def plan : Schedule 5999677517 6003216056 18789231203 18800876212 :=
  .leaf slice bounds.1

end Direct300.S1615
