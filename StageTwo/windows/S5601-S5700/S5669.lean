import Direct300.Schedule

namespace Direct300.S5669

def slice : Slice := ⟨19865032792, 19868377386, 65996723514, 66008367465, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209038 := by decide +kernel

def plan : Schedule 19865032792 19868377386 65996723514 66008367465 :=
  .leaf slice bounds.1

end Direct300.S5669
