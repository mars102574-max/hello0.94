import Direct300.Schedule

namespace Direct300.S6944

def slice : Slice := ⟨24110008282, 24113323527, 80842759006, 80854402957, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207203 := by decide +kernel

def plan : Schedule 24110008282 24113323527 80842759006 80854402957 :=
  .leaf slice bounds.1

end Direct300.S6944
