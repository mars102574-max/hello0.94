import Direct300.Schedule

namespace Direct300.S1506

def slice : Slice := ⟨5613356385, 5616906347, 17519925174, 17531570183, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221873 := by decide +kernel

def plan : Schedule 5613356385 5616906347 17519925174 17531570183 :=
  .leaf slice bounds.1

end Direct300.S1506
