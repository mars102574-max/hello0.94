import Direct300.Schedule

namespace Direct300.S2179

def slice : Slice := ⟨7981119276, 7984609657, 25357016519, 25368661530, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218149 := by decide +kernel

def plan : Schedule 7981119276 7984609657 25357016519 25368661530 :=
  .leaf slice bounds.1

end Direct300.S2179
