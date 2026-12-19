import Direct300.Schedule

namespace Direct300.S1299

def slice : Slice := ⟨4876043301, 4879617675, 15109408222, 15121053232, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223399 := by decide +kernel

def plan : Schedule 4876043301 4879617675 15109408222 15121053232 :=
  .leaf slice bounds.1

end Direct300.S1299
