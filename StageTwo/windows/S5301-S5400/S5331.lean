import Direct300.Schedule

namespace Direct300.S5331

def slice : Slice := ⟨18733052548, 18736406135, 62061068618, 62072712564, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 209600 := by decide +kernel

def plan : Schedule 18733052548 18736406135 62061068618 62072712564 :=
  .leaf slice bounds.1

end Direct300.S5331
