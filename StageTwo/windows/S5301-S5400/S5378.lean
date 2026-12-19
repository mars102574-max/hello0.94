import Direct300.Schedule

namespace Direct300.S5378

def slice : Slice := ⟨18890641520, 18893993821, 62608334238, 62619978189, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209519 := by decide +kernel

def plan : Schedule 18890641520 18893993821 62608334238 62619978189 :=
  .leaf slice bounds.1

end Direct300.S5378
