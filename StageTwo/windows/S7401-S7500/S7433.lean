import Direct300.Schedule

namespace Direct300.S7433

def slice : Slice := ⟨25728758674, 25732064185, 86536650269, 86548294216, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206595 := by decide +kernel

def plan : Schedule 25728758674 25732064185 86536650269 86548294216 :=
  .leaf slice bounds.1

end Direct300.S7433
