import Direct300.Schedule

namespace Direct300.S7724

def slice : Slice := ⟨26689864161, 26693164204, 89925039545, 89936683492, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206253 := by decide +kernel

def plan : Schedule 26689864161 26693164204 89925039545 89936683492 :=
  .leaf slice bounds.1

end Direct300.S7724
