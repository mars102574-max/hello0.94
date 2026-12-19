import Direct300.Schedule

namespace Direct300.S8545

def slice : Slice := ⟨29393230582, 29396516327, 99484722008, 99496365956, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205360 := by decide +kernel

def plan : Schedule 29393230582 29396516327 99484722008 99496365956 :=
  .leaf slice bounds.1

end Direct300.S8545
