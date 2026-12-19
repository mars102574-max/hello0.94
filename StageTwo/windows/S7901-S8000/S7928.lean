import Direct300.Schedule

namespace Direct300.S7928

def slice : Slice := ⟨27362695581, 27365991923, 92300405224, 92312049174, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206022 := by decide +kernel

def plan : Schedule 27362695581 27365991923 92300405224 92312049174 :=
  .leaf slice bounds.1

end Direct300.S7928
