import Direct300.Schedule

namespace Direct300.S1230

def slice : Slice := ⟨4629096307, 4632679776, 14305902572, 14317547583, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223967 := by decide +kernel

def plan : Schedule 4629096307 4632679776 14305902572 14317547583 :=
  .leaf slice bounds.1

end Direct300.S1230
