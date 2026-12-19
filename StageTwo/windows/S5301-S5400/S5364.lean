import Direct300.Schedule

namespace Direct300.S5364

def slice : Slice := ⟨18843706447, 18847059130, 62445318948, 62456962897, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209543 := by decide +kernel

def plan : Schedule 18843706447 18847059130 62445318948 62456962897 :=
  .leaf slice bounds.1

end Direct300.S5364
