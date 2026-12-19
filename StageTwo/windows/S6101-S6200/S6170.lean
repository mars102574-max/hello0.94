import Direct300.Schedule

namespace Direct300.S6170

def slice : Slice := ⟨21537548603, 21540880883, 71830342167, 71841986116, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208268 := by decide +kernel

def plan : Schedule 21537548603 21540880883 71830342167 71841986116 :=
  .leaf slice bounds.1

end Direct300.S6170
