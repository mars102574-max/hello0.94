import Direct300.Schedule

namespace Direct300.S5661

def slice : Slice := ⟨19838275117, 19841619916, 65903571921, 65915215869, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209050 := by decide +kernel

def plan : Schedule 19838275117 19841619916 65903571921 65915215869 :=
  .leaf slice bounds.1

end Direct300.S5661
