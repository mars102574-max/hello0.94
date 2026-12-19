import Direct300.Schedule

namespace Direct300.S8126

def slice : Slice := ⟨28015025490, 28018318337, 94605907205, 94617551155, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205803 := by decide +kernel

def plan : Schedule 28015025490 28018318337 94605907205 94617551155 :=
  .leaf slice bounds.1

end Direct300.S8126
