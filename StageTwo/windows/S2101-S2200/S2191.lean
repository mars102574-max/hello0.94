import Direct300.Schedule

namespace Direct300.S2191

def slice : Slice := ⟨8022999047, 8026488557, 25496756632, 25508401643, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218095 := by decide +kernel

def plan : Schedule 8022999047 8026488557 25496756632 25508401643 :=
  .leaf slice bounds.1

end Direct300.S2191
