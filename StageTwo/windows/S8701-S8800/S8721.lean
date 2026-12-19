import Direct300.Schedule

namespace Direct300.S8721

def slice : Slice := ⟨29971269598, 29974552472, 101534057101, 101545701050, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205180 := by decide +kernel

def plan : Schedule 29971269598 29974552472 101534057101 101545701050 :=
  .leaf slice bounds.1

end Direct300.S8721
