import Direct300.Schedule

namespace Direct300.S9169

def slice : Slice := ⟨31440410878, 31443686718, 106750546437, 106762190385, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204740 := by decide +kernel

def plan : Schedule 31440410878 31443686718 106750546437 106762190385 :=
  .leaf slice bounds.1

end Direct300.S9169
