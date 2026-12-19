import Direct300.Schedule

namespace Direct300.S4720

def slice : Slice := ⟨16678638371, 16682009909, 54946615529, 54958259477, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210722 := by decide +kernel

def plan : Schedule 16678638371 16682009909 54946615529 54958259477 :=
  .leaf slice bounds.1

end Direct300.S4720
