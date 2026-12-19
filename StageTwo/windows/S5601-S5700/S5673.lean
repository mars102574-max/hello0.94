import Direct300.Schedule

namespace Direct300.S5673

def slice : Slice := ⟨19878411012, 19881755503, 66043299312, 66054943262, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209031 := by decide +kernel

def plan : Schedule 19878411012 19881755503 66043299312 66054943262 :=
  .leaf slice bounds.1

end Direct300.S5673
