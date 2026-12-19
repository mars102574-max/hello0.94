import Direct300.Schedule

namespace Direct300.S7720

def slice : Slice := ⟨26676663802, 26679963919, 89878463747, 89890107695, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206258 := by decide +kernel

def plan : Schedule 26676663802 26679963919 89878463747 89890107695 :=
  .leaf slice bounds.1

end Direct300.S7720
