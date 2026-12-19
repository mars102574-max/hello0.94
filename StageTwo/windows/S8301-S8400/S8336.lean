import Direct300.Schedule

namespace Direct300.S8336

def slice : Slice := ⟨28706144585, 28709433824, 97051136582, 97062780531, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205578 := by decide +kernel

def plan : Schedule 28706144585 28709433824 97051136582 97062780531 :=
  .leaf slice bounds.1

end Direct300.S8336
