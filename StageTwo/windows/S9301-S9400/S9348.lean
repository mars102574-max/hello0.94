import Direct300.Schedule

namespace Direct300.S9348

def slice : Slice := ⟨32026544516, 32029817649, 108834813381, 108846457330, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204571 := by decide +kernel

def plan : Schedule 32026544516 32029817649 108834813381 108846457330 :=
  .leaf slice bounds.1

end Direct300.S9348
