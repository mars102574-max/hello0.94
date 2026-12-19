import Direct300.Schedule

namespace Direct300.S8316

def slice : Slice := ⟨28640356239, 28643645817, 96818257594, 96829901540, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205599 := by decide +kernel

def plan : Schedule 28640356239 28643645817 96818257594 96829901540 :=
  .leaf slice bounds.1

end Direct300.S8316
