import Direct300.Schedule

namespace Direct300.S7172

def slice : Slice := ⟨24865355683, 24868666300, 83497579470, 83509223421, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206914 := by decide +kernel

def plan : Schedule 24865355683 24868666300 83497579470 83509223421 :=
  .leaf slice bounds.1

end Direct300.S7172
