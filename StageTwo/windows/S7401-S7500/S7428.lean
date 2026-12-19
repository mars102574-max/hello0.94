import Direct300.Schedule

namespace Direct300.S7428

def slice : Slice := ⟨25712230828, 25715536436, 86478430519, 86490074470, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206601 := by decide +kernel

def plan : Schedule 25712230828 25715536436 86478430519 86490074470 :=
  .leaf slice bounds.1

end Direct300.S7428
