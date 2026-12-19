import Direct300.Schedule

namespace Direct300.S0317

def slice : Slice := ⟨1276442509, 1280272092, 3683039660, 3694699927, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 239349 := by decide +kernel

def plan : Schedule 1276442509 1280272092 3683039660 3694699927 :=
  .leaf slice bounds.1

end Direct300.S0317
