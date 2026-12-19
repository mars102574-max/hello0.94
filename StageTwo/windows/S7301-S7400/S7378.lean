import Direct300.Schedule

namespace Direct300.S7378

def slice : Slice := ⟨25546925915, 25550232486, 85896233049, 85907876998, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206661 := by decide +kernel

def plan : Schedule 25546925915 25550232486 85896233049 85907876998 :=
  .leaf slice bounds.1

end Direct300.S7378
