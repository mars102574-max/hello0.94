import Direct300.Schedule

namespace Direct300.S8583

def slice : Slice := ⟨29518077326, 29521362446, 99927192084, 99938836035, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205320 := by decide +kernel

def plan : Schedule 29518077326 29521362446 99927192084 99938836035 :=
  .leaf slice bounds.1

end Direct300.S8583
