import Direct300.Schedule

namespace Direct300.S5481

def slice : Slice := ⟨19235786285, 19239135807, 63807661028, 63819304977, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209346 := by decide +kernel

def plan : Schedule 19235786285 19239135807 63807661028 63819304977 :=
  .leaf slice bounds.1

end Direct300.S5481
