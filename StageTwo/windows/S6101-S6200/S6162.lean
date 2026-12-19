import Direct300.Schedule

namespace Direct300.S6162

def slice : Slice := ⟨21510889516, 21514221984, 71737190573, 71748834522, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208280 := by decide +kernel

def plan : Schedule 21510889516 21514221984 71737190573 71748834522 :=
  .leaf slice bounds.1

end Direct300.S6162
