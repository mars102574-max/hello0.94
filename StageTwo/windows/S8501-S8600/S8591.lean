import Direct300.Schedule

namespace Direct300.S8591

def slice : Slice := ⟨29544357826, 29547642815, 100020343678, 100031987629, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205312 := by decide +kernel

def plan : Schedule 29544357826 29547642815 100020343678 100031987629 :=
  .leaf slice bounds.1

end Direct300.S8591
