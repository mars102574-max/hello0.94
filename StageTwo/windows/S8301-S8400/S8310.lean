import Direct300.Schedule

namespace Direct300.S8310

def slice : Slice := ⟨28620618411, 28623908091, 96748393898, 96760037844, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205605 := by decide +kernel

def plan : Schedule 28620618411 28623908091 96748393898 96760037844 :=
  .leaf slice bounds.1

end Direct300.S8310
