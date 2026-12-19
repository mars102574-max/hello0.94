import Direct300.Schedule

namespace Direct300.S5919

def slice : Slice := ⟨20700392476, 20703730784, 68907710867, 68919354817, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208645 := by decide +kernel

def plan : Schedule 20700392476 20703730784 68907710867 68919354817 :=
  .leaf slice bounds.1

end Direct300.S5919
