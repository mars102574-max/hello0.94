import Direct300.Schedule

namespace Direct300.S8309

def slice : Slice := ⟨28617328713, 28620618411, 96736749946, 96748393898, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205607 := by decide +kernel

def plan : Schedule 28617328713 28620618411 96736749946 96748393898 :=
  .leaf slice bounds.1

end Direct300.S8309
