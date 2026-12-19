import Direct300.Schedule

namespace Direct300.S5652

def slice : Slice := ⟨19808170759, 19811515790, 65798776377, 65810420323, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 209065 := by decide +kernel

def plan : Schedule 19808170759 19811515790 65798776377 65810420323 :=
  .leaf slice bounds.1

end Direct300.S5652
