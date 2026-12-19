import Direct300.Schedule

namespace Direct300.S2584

def slice : Slice := ⟨9389133887, 9392597429, 30073245336, 30084890348, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 216472 := by decide +kernel

def plan : Schedule 9389133887 9392597429 30073245336 30084890348 :=
  .leaf slice bounds.1

end Direct300.S2584
