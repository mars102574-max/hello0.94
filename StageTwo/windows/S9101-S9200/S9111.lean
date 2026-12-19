import Direct300.Schedule

namespace Direct300.S9111

def slice : Slice := ⟨31250385937, 31253662667, 106075197369, 106086841320, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204796 := by decide +kernel

def plan : Schedule 31250385937 31253662667 106075197369 106086841320 :=
  .leaf slice bounds.1

end Direct300.S9111
