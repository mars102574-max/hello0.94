import Direct300.Schedule

namespace Direct300.S7457

def slice : Slice := ⟨25808085660, 25811390712, 86816105053, 86827749003, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206566 := by decide +kernel

def plan : Schedule 25808085660 25811390712 86816105053 86827749003 :=
  .leaf slice bounds.1

end Direct300.S7457
