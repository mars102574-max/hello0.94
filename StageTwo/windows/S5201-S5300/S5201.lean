import Direct300.Schedule

namespace Direct300.S5201

def slice : Slice := ⟨18296849728, 18300206942, 60547355192, 60558999145, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 209826 := by decide +kernel

def plan : Schedule 18296849728 18300206942 60547355192 60558999145 :=
  .leaf slice bounds.1

end Direct300.S5201
