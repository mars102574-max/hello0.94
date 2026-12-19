import Direct300.Schedule

namespace Direct300.S5674

def slice : Slice := ⟨19881755503, 19885099968, 66054943262, 66066587212, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209030 := by decide +kernel

def plan : Schedule 19881755503 19885099968 66054943262 66066587212 :=
  .leaf slice bounds.1

end Direct300.S5674
