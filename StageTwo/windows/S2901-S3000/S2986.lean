import Direct300.Schedule

namespace Direct300.S2986

def slice : Slice := ⟨10776858044, 10780299136, 34754539127, 34766184138, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215069 := by decide +kernel

def plan : Schedule 10776858044 10780299136 34754539127 34766184138 :=
  .leaf slice bounds.1

end Direct300.S2986
