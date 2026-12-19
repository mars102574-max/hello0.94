import Direct300.Schedule

namespace Direct300.S8685

def slice : Slice := ⟨29853075367, 29856358824, 101114874922, 101126518875, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 205217 := by decide +kernel

def plan : Schedule 29853075367 29856358824 101114874922 101126518875 :=
  .leaf slice bounds.1

end Direct300.S8685
