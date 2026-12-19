import Direct300.Schedule

namespace Direct300.S5695

def slice : Slice := ⟨19951983874, 19955327800, 66299466201, 66311110150, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208996 := by decide +kernel

def plan : Schedule 19951983874 19955327800 66299466201 66311110150 :=
  .leaf slice bounds.1

end Direct300.S5695
