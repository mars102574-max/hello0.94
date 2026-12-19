import Direct300.Schedule

namespace Direct300.S5908

def slice : Slice := ⟨20663669468, 20667008046, 68779627424, 68791271373, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208662 := by decide +kernel

def plan : Schedule 20663669468 20667008046 68779627424 68791271373 :=
  .leaf slice bounds.1

end Direct300.S5908
