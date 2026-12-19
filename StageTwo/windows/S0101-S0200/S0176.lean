import Direct300.Schedule

namespace Direct300.S0176

def slice : Slice := ⟨729234545, 733175342, 2039153665, 2050802179, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 246300 := by decide +kernel

def plan : Schedule 729234545 733175342 2039153665 2050802179 :=
  .leaf slice bounds.1

end Direct300.S0176
