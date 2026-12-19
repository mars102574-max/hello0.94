import Direct300.Schedule

namespace Direct300.S4425

def slice : Slice := ⟨15682631344, 15686012475, 51511650456, 51523294403, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211321 := by decide +kernel

def plan : Schedule 15682631344 15686012475 51511650456 51523294403 :=
  .leaf slice bounds.1

end Direct300.S4425
