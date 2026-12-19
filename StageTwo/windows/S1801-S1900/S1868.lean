import Direct300.Schedule

namespace Direct300.S1868

def slice : Slice := ⟨6891880528, 6895395506, 21735418589, 21747063596, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 219687 := by decide +kernel

def plan : Schedule 6891880528 6895395506 21735418589 21747063596 :=
  .leaf slice bounds.1

end Direct300.S1868
