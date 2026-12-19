import Direct300.Schedule

namespace Direct300.S6811

def slice : Slice := ⟨23668895434, 23672213454, 79294113737, 79305757685, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207377 := by decide +kernel

def plan : Schedule 23668895434 23672213454 79294113737 79305757685 :=
  .leaf slice bounds.1

end Direct300.S6811
