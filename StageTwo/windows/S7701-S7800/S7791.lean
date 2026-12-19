import Direct300.Schedule

namespace Direct300.S7791

def slice : Slice := ⟨26910926522, 26914225338, 90705184155, 90716828103, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206176 := by decide +kernel

def plan : Schedule 26910926522 26914225338 90705184155 90716828103 :=
  .leaf slice bounds.1

end Direct300.S7791
