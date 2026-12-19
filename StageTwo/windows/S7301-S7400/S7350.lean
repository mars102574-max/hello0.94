import Direct300.Schedule

namespace Direct300.S7350

def slice : Slice := ⟨25454334064, 25457641178, 85570202465, 85581846416, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206695 := by decide +kernel

def plan : Schedule 25454334064 25457641178 85570202465 85581846416 :=
  .leaf slice bounds.1

end Direct300.S7350
