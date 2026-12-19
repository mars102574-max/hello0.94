import Direct300.Schedule

namespace Direct300.S5599

def slice : Slice := ⟨19630846985, 19634193393, 65181647057, 65193291007, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209151 := by decide +kernel

def plan : Schedule 19630846985 19634193393 65181647057 65193291007 :=
  .leaf slice bounds.1

end Direct300.S5599
