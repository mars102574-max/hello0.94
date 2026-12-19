import Direct300.Schedule

namespace Direct300.S8800

def slice : Slice := ⟨30230567107, 30233848712, 102453929106, 102465573053, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205101 := by decide +kernel

def plan : Schedule 30230567107 30233848712 102453929106 102465573053 :=
  .leaf slice bounds.1

end Direct300.S8800
