import Direct300.Schedule

namespace Direct300.S8016

def slice : Slice := ⟨27652705470, 27656000247, 93325072771, 93336716720, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205924 := by decide +kernel

def plan : Schedule 27652705470 27656000247 93325072771 93336716720 :=
  .leaf slice bounds.1

end Direct300.S8016
