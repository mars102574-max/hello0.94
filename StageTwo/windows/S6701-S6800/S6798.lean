import Direct300.Schedule

namespace Direct300.S6798

def slice : Slice := ⟨23625759247, 23629077542, 79142742393, 79154386342, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207394 := by decide +kernel

def plan : Schedule 23625759247 23629077542 79142742393 79154386342 :=
  .leaf slice bounds.1

end Direct300.S6798
