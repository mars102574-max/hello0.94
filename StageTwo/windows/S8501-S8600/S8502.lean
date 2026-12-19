import Direct300.Schedule

namespace Direct300.S8502

def slice : Slice := ⟨29251927901, 29255214357, 98984032183, 98995676131, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205404 := by decide +kernel

def plan : Schedule 29251927901 29255214357 98984032183 98995676131 :=
  .leaf slice bounds.1

end Direct300.S8502
