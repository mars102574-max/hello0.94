import Direct300.Schedule

namespace Direct300.S6611

def slice : Slice := ⟨23004862784, 23008185092, 76965323854, 76976967805, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207645 := by decide +kernel

def plan : Schedule 23004862784 23008185092 76965323854 76976967805 :=
  .leaf slice bounds.1

end Direct300.S6611
