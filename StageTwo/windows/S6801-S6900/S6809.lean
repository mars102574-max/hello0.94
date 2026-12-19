import Direct300.Schedule

namespace Direct300.S6809

def slice : Slice := ⟨23662259330, 23665577392, 79270825840, 79282469786, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 207379 := by decide +kernel

def plan : Schedule 23662259330 23665577392 79270825840 79282469786 :=
  .leaf slice bounds.1

end Direct300.S6809
