import Direct300.Schedule

namespace Direct300.S7660

def slice : Slice := ⟨26478622970, 26481924197, 89179826781, 89191470731, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206327 := by decide +kernel

def plan : Schedule 26478622970 26481924197 89179826781 89191470731 :=
  .leaf slice bounds.1

end Direct300.S7660
