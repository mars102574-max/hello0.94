import Direct300.Schedule

namespace Direct300.S5662

def slice : Slice := ⟨19841619916, 19844964690, 65915215869, 65926859819, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209049 := by decide +kernel

def plan : Schedule 19841619916 19844964690 65915215869 65926859819 :=
  .leaf slice bounds.1

end Direct300.S5662
