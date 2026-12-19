import Direct300.Schedule

namespace Direct300.S9100

def slice : Slice := ⟨31214340895, 31217617794, 105947113925, 105958757874, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204807 := by decide +kernel

def plan : Schedule 31214340895 31217617794 105947113925 105958757874 :=
  .leaf slice bounds.1

end Direct300.S9100
