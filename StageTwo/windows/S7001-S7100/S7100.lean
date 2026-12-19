import Direct300.Schedule

namespace Direct300.S7100

def slice : Slice := ⟨24626938667, 24630250727, 82659215116, 82670859063, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207004 := by decide +kernel

def plan : Schedule 24626938667 24630250727 82659215116 82670859063 :=
  .leaf slice bounds.1

end Direct300.S7100
