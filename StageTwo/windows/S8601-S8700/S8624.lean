import Direct300.Schedule

namespace Direct300.S8624

def slice : Slice := ⟨29652753808, 29656038256, 100404594011, 100416237957, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205278 := by decide +kernel

def plan : Schedule 29652753808 29656038256 100404594011 100416237957 :=
  .leaf slice bounds.1

end Direct300.S8624
