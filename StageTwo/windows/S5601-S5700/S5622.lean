import Direct300.Schedule

namespace Direct300.S5622

def slice : Slice := ⟨19707807769, 19711153578, 65449457892, 65461101842, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209114 := by decide +kernel

def plan : Schedule 19707807769 19711153578 65449457892 65461101842 :=
  .leaf slice bounds.1

end Direct300.S5622
