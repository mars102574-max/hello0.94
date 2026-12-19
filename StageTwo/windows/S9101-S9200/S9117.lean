import Direct300.Schedule

namespace Direct300.S9117

def slice : Slice := ⟨31270046084, 31273322722, 106145061066, 106156705018, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204790 := by decide +kernel

def plan : Schedule 31270046084 31273322722 106145061066 106156705018 :=
  .leaf slice bounds.1

end Direct300.S9117
