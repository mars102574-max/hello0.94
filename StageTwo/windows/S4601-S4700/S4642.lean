import Direct300.Schedule

namespace Direct300.S4642

def slice : Slice := ⟨16415561049, 16418935059, 54038387475, 54050031424, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210876 := by decide +kernel

def plan : Schedule 16415561049 16418935059 54038387475 54050031424 :=
  .leaf slice bounds.1

end Direct300.S4642
