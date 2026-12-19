import Direct300.Schedule

namespace Direct300.S7279

def slice : Slice := ⟨25219479179, 25222787679, 84743482059, 84755126008, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206782 := by decide +kernel

def plan : Schedule 25219479179 25222787679 84743482059 84755126008 :=
  .leaf slice bounds.1

end Direct300.S7279
