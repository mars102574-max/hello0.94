import Direct300.Schedule

namespace Direct300.S9159

def slice : Slice := ⟨31407651635, 31410927628, 106634106943, 106645750892, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204750 := by decide +kernel

def plan : Schedule 31407651635 31410927628 106634106943 106645750892 :=
  .leaf slice bounds.1

end Direct300.S9159
