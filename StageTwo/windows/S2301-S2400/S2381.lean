import Direct300.Schedule

namespace Direct300.S2381

def slice : Slice := ⟨8684745553, 8688221926, 27709308423, 27720953435, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 217274 := by decide +kernel

def plan : Schedule 8684745553 8688221926 27709308423 27720953435 :=
  .leaf slice bounds.1

end Direct300.S2381
