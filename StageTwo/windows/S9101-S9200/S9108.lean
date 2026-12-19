import Direct300.Schedule

namespace Direct300.S9108

def slice : Slice := ⟨31240555656, 31243832432, 106040265521, 106051909472, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204799 := by decide +kernel

def plan : Schedule 31240555656 31243832432 106040265521 106051909472 :=
  .leaf slice bounds.1

end Direct300.S9108
