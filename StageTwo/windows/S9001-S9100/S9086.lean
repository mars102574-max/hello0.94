import Direct300.Schedule

namespace Direct300.S9086

def slice : Slice := ⟨31168462691, 31171739806, 105784098636, 105795742585, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204820 := by decide +kernel

def plan : Schedule 31168462691 31171739806 105784098636 105795742585 :=
  .leaf slice bounds.1

end Direct300.S9086
