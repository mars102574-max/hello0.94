import Direct300.Schedule

namespace Direct300.S8519

def slice : Slice := ⟨29307795408, 29311081582, 99181979324, 99193623270, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205386 := by decide +kernel

def plan : Schedule 29307795408 29311081582 99181979324 99193623270 :=
  .leaf slice bounds.1

end Direct300.S8519
