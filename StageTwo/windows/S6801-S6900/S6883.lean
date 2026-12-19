import Direct300.Schedule

namespace Direct300.S6883

def slice : Slice := ⟨23907739194, 23911055704, 80132478094, 80144122043, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207282 := by decide +kernel

def plan : Schedule 23907739194 23911055704 80132478094 80144122043 :=
  .leaf slice bounds.1

end Direct300.S6883
