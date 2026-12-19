import Direct300.Schedule

namespace Direct300.S6759

def slice : Slice := ⟨23496329223, 23499648345, 78688628368, 78700272317, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207446 := by decide +kernel

def plan : Schedule 23496329223 23499648345 78688628368 78700272317 :=
  .leaf slice bounds.1

end Direct300.S6759
