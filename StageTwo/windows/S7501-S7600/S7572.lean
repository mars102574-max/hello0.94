import Direct300.Schedule

namespace Direct300.S7572

def slice : Slice := ⟨26188041982, 26191344853, 88155159235, 88166803183, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206430 := by decide +kernel

def plan : Schedule 26188041982 26191344853 88155159235 88166803183 :=
  .leaf slice bounds.1

end Direct300.S7572
