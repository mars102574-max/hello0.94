import Direct300.Schedule

namespace Direct300.S2745

def slice : Slice := ⟨9946002230, 9949456352, 31948091858, 31959736866, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215883 := by decide +kernel

def plan : Schedule 9946002230 9949456352 31948091858 31959736866 :=
  .leaf slice bounds.1

end Direct300.S2745
