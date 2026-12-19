import Direct300.Schedule

namespace Direct300.S1341

def slice : Slice := ⟨5026058094, 5029627187, 15598498617, 15610143628, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223069 := by decide +kernel

def plan : Schedule 5026058094 5029627187 15598498617 15610143628 :=
  .leaf slice bounds.1

end Direct300.S1341
