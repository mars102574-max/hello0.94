import Direct300.Schedule

namespace Direct300.S6412

def slice : Slice := ⟨22343285189, 22346611904, 74648177925, 74659821873, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207920 := by decide +kernel

def plan : Schedule 22343285189 22346611904 74648177925 74659821873 :=
  .leaf slice bounds.1

end Direct300.S6412
