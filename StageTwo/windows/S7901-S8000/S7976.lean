import Direct300.Schedule

namespace Direct300.S7976

def slice : Slice := ⟨27520899864, 27524195350, 92859314795, 92870958745, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205968 := by decide +kernel

def plan : Schedule 27520899864 27524195350 92859314795 92870958745 :=
  .leaf slice bounds.1

end Direct300.S7976
