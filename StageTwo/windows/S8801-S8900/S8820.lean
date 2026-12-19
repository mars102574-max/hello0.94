import Direct300.Schedule

namespace Direct300.S8820

def slice : Slice := ⟨30296196188, 30299477475, 102686808092, 102698452044, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205081 := by decide +kernel

def plan : Schedule 30296196188 30299477475 102686808092 102698452044 :=
  .leaf slice bounds.1

end Direct300.S8820
