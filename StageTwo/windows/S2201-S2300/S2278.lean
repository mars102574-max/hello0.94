import Direct300.Schedule

namespace Direct300.S2278

def slice : Slice := ⟨8326319455, 8329802801, 26509872453, 26521517462, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217710 := by decide +kernel

def plan : Schedule 8326319455 8329802801 26509872453 26521517462 :=
  .leaf slice bounds.1

end Direct300.S2278
