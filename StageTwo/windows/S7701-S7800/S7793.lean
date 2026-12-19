import Direct300.Schedule

namespace Direct300.S7793

def slice : Slice := ⟨26917524136, 26920822916, 90728472052, 90740116001, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206174 := by decide +kernel

def plan : Schedule 26917524136 26920822916 90728472052 90740116001 :=
  .leaf slice bounds.1

end Direct300.S7793
