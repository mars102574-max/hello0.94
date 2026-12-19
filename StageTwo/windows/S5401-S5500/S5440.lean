import Direct300.Schedule

namespace Direct300.S5440

def slice : Slice := ⟨19098432829, 19101783450, 63330259101, 63341903050, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209414 := by decide +kernel

def plan : Schedule 19098432829 19101783450 63330259101 63341903050 :=
  .leaf slice bounds.1

end Direct300.S5440
