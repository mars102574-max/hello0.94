import Direct300.Schedule

namespace Direct300.S7772

def slice : Slice := ⟨26848245543, 26851544707, 90483949114, 90495593067, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206198 := by decide +kernel

def plan : Schedule 26848245543 26851544707 90483949114 90495593067 :=
  .leaf slice bounds.1

end Direct300.S7772
