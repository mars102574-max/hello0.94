import Direct300.Schedule

namespace Direct300.S5347

def slice : Slice := ⟨18786706653, 18790059801, 62247371806, 62259015754, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209572 := by decide +kernel

def plan : Schedule 18786706653 18790059801 62247371806 62259015754 :=
  .leaf slice bounds.1

end Direct300.S5347
