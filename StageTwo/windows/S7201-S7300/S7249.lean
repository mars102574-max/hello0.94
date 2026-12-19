import Direct300.Schedule

namespace Direct300.S7249

def slice : Slice := ⟨25120215044, 25123524134, 84394163578, 84405807527, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206819 := by decide +kernel

def plan : Schedule 25120215044 25123524134 84394163578 84405807527 :=
  .leaf slice bounds.1

end Direct300.S7249
