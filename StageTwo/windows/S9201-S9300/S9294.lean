import Direct300.Schedule

namespace Direct300.S9294

def slice : Slice := ⟨31849773047, 31853046991, 108206040112, 108217684061, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204622 := by decide +kernel

def plan : Schedule 31849773047 31853046991 108206040112 108217684061 :=
  .leaf slice bounds.1

end Direct300.S9294
