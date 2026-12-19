import Direct300.Schedule

namespace Direct300.S9087

def slice : Slice := ⟨31171739806, 31175016905, 105795742585, 105807386533, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204819 := by decide +kernel

def plan : Schedule 31171739806 31175016905 105795742585 105807386533 :=
  .leaf slice bounds.1

end Direct300.S9087
