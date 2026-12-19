import Direct300.Schedule

namespace Direct300.S7165

def slice : Slice := ⟨24842180807, 24845491564, 83416071827, 83427715777, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206923 := by decide +kernel

def plan : Schedule 24842180807 24845491564 83416071827 83427715777 :=
  .leaf slice bounds.1

end Direct300.S7165
