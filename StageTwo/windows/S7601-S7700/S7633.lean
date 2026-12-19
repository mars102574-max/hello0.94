import Direct300.Schedule

namespace Direct300.S7633

def slice : Slice := ⟨26389482817, 26392784546, 88865440148, 88877084097, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206359 := by decide +kernel

def plan : Schedule 26389482817 26392784546 88865440148 88877084097 :=
  .leaf slice bounds.1

end Direct300.S7633
