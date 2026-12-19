import Direct300.Schedule

namespace Direct300.S7780

def slice : Slice := ⟨26874638338, 26877937355, 90577100711, 90588744661, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206189 := by decide +kernel

def plan : Schedule 26874638338 26877937355 90577100711 90588744661 :=
  .leaf slice bounds.1

end Direct300.S7780
