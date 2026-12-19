import Direct300.Schedule

namespace Direct300.S8564

def slice : Slice := ⟨29455656924, 29458942356, 99705957045, 99717600993, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205340 := by decide +kernel

def plan : Schedule 29455656924 29458942356 99705957045 99717600993 :=
  .leaf slice bounds.1

end Direct300.S8564
