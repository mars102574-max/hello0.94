import Direct300.Schedule

namespace Direct300.S7926

def slice : Slice := ⟨27356102843, 27359399221, 92277117325, 92288761275, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206024 := by decide +kernel

def plan : Schedule 27356102843 27359399221 92277117325 92288761275 :=
  .leaf slice bounds.1

end Direct300.S7926
