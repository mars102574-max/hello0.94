import Direct300.Schedule

namespace Direct300.S4864

def slice : Slice := ⟨17163820020, 17167187110, 56623344242, 56634988194, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210444 := by decide +kernel

def plan : Schedule 17163820020 17167187110 56623344242 56634988194 :=
  .leaf slice bounds.1

end Direct300.S4864
