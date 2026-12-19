import Direct300.Schedule

namespace Direct300.S7876

def slice : Slice := ⟨27191261079, 27194558355, 91694919853, 91706563804, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206080 := by decide +kernel

def plan : Schedule 27191261079 27194558355 91694919853 91706563804 :=
  .leaf slice bounds.1

end Direct300.S7876
