import Direct300.Schedule

namespace Direct300.S0709

def slice : Slice := ⟨2741920449, 2745594079, 8245176966, 8256808937, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229602 := by decide +kernel

def plan : Schedule 2741920449 2745594079 8245176966 8256808937 :=
  .leaf slice bounds.1

end Direct300.S0709
