import Direct300.Schedule

namespace Direct300.S7558

def slice : Slice := ⟨26141799808, 26145102943, 87992143943, 88003787892, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206446 := by decide +kernel

def plan : Schedule 26141799808 26145102943 87992143943 88003787892 :=
  .leaf slice bounds.1

end Direct300.S7558
