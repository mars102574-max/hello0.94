import Direct300.Schedule

namespace Direct300.S9077

def slice : Slice := ⟨31138967962, 31142245216, 105679303089, 105690947039, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204829 := by decide +kernel

def plan : Schedule 31138967962 31142245216 105679303089 105690947039 :=
  .leaf slice bounds.1

end Direct300.S9077
