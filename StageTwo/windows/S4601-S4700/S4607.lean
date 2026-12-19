import Direct300.Schedule

namespace Direct300.S4607

def slice : Slice := ⟨16297450498, 16300825631, 53630849248, 53642493194, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 210946 := by decide +kernel

def plan : Schedule 16297450498 16300825631 53630849248 53642493194 :=
  .leaf slice bounds.1

end Direct300.S4607
