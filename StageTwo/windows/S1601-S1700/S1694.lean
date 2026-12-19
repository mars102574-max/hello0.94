import Direct300.Schedule

namespace Direct300.S1694

def slice : Slice := ⟨6278916591, 6282447365, 19709186945, 19720831957, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 220674 := by decide +kernel

def plan : Schedule 6278916591 6282447365 19709186945 19720831957 :=
  .leaf slice bounds.1

end Direct300.S1694
