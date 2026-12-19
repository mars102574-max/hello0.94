import Direct300.Schedule

namespace Direct300.S2318

def slice : Slice := ⟨8465599533, 8469080131, 26975672830, 26987317841, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217538 := by decide +kernel

def plan : Schedule 8465599533 8469080131 26975672830 26987317841 :=
  .leaf slice bounds.1

end Direct300.S2318
