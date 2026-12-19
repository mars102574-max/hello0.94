import Direct300.Schedule

namespace Direct300.S5480

def slice : Slice := ⟨19232436736, 19235786285, 63796017077, 63807661028, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209347 := by decide +kernel

def plan : Schedule 19232436736 19235786285 63796017077 63807661028 :=
  .leaf slice bounds.1

end Direct300.S5480
