import Direct300.Schedule

namespace Direct300.S6823

def slice : Slice := ⟨23708710288, 23712028055, 79433841130, 79445485078, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207361 := by decide +kernel

def plan : Schedule 23708710288 23712028055 79433841130 79445485078 :=
  .leaf slice bounds.1

end Direct300.S6823
