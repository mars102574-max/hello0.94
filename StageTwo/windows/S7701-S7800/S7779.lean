import Direct300.Schedule

namespace Direct300.S7779

def slice : Slice := ⟨26871339302, 26874638338, 90565456761, 90577100711, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206190 := by decide +kernel

def plan : Schedule 26871339302 26874638338 90565456761 90577100711 :=
  .leaf slice bounds.1

end Direct300.S7779
