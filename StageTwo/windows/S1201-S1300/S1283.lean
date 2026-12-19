import Direct300.Schedule

namespace Direct300.S1283

def slice : Slice := ⟨4818835837, 4822412272, 14923088073, 14934733083, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223528 := by decide +kernel

def plan : Schedule 4818835837 4822412272 14923088073 14934733083 :=
  .leaf slice bounds.1

end Direct300.S1283
