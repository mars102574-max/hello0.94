import Direct300.Schedule

namespace Direct300.S5866

def slice : Slice := ⟨20523426898, 20526766514, 68290581550, 68302225499, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208726 := by decide +kernel

def plan : Schedule 20523426898 20526766514 68290581550 68302225499 :=
  .leaf slice bounds.1

end Direct300.S5866
