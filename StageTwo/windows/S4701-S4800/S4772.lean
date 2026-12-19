import Direct300.Schedule

namespace Direct300.S4772

def slice : Slice := ⟨16853916875, 16857286790, 55552100899, 55563744848, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210620 := by decide +kernel

def plan : Schedule 16853916875 16857286790 55552100899 55563744848 :=
  .leaf slice bounds.1

end Direct300.S4772
