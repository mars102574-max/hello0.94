import Direct300.Schedule

namespace Direct300.S7456

def slice : Slice := ⟨25804780589, 25808085660, 86804461104, 86816105053, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206567 := by decide +kernel

def plan : Schedule 25804780589 25808085660 86804461104 86816105053 :=
  .leaf slice bounds.1

end Direct300.S7456
