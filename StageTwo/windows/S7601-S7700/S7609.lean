import Direct300.Schedule

namespace Direct300.S7609

def slice : Slice := ⟨26310235718, 26313537895, 88585985364, 88597629313, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206387 := by decide +kernel

def plan : Schedule 26310235718 26313537895 88585985364 88597629313 :=
  .leaf slice bounds.1

end Direct300.S7609
