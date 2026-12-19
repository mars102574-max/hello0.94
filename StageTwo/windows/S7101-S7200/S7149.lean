import Direct300.Schedule

namespace Direct300.S7149

def slice : Slice := ⟨24789205986, 24792517062, 83229768637, 83241412586, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206943 := by decide +kernel

def plan : Schedule 24789205986 24792517062 83229768637 83241412586 :=
  .leaf slice bounds.1

end Direct300.S7149
