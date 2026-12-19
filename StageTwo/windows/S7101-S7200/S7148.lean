import Direct300.Schedule

namespace Direct300.S7148

def slice : Slice := ⟨24785894889, 24789205986, 83218124685, 83229768637, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206944 := by decide +kernel

def plan : Schedule 24785894889 24789205986 83218124685 83229768637 :=
  .leaf slice bounds.1

end Direct300.S7148
