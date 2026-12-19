import Direct300.Schedule

namespace Direct300.S2987

def slice : Slice := ⟨10780299136, 10783740176, 34766184138, 34777829149, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215065 := by decide +kernel

def plan : Schedule 10780299136 10783740176 34766184138 34777829149 :=
  .leaf slice bounds.1

end Direct300.S2987
