import Direct300.Schedule

namespace Direct300.S8148

def slice : Slice := ⟨28087464101, 28090756565, 94862074093, 94873718043, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205779 := by decide +kernel

def plan : Schedule 28087464101 28090756565 94862074093 94873718043 :=
  .leaf slice bounds.1

end Direct300.S8148
