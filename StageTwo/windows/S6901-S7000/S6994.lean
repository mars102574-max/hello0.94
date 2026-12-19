import Direct300.Schedule

namespace Direct300.S6994

def slice : Slice := ⟨24275745260, 24279059475, 81424956479, 81436600425, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 207139 := by decide +kernel

def plan : Schedule 24275745260 24279059475 81424956479 81436600425 :=
  .leaf slice bounds.1

end Direct300.S6994
