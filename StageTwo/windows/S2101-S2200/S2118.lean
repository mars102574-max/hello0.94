import Direct300.Schedule

namespace Direct300.S2118

def slice : Slice := ⟨7768066962, 7771561853, 24646670944, 24658315956, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 218431 := by decide +kernel

def plan : Schedule 7768066962 7771561853 24646670944 24658315956 :=
  .leaf slice bounds.1

end Direct300.S2118
