import Direct300.Schedule

namespace Direct300.S6697

def slice : Slice := ⟨23290501988, 23293822436, 77966703503, 77978347455, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207528 := by decide +kernel

def plan : Schedule 23290501988 23293822436 77966703503 77978347455 :=
  .leaf slice bounds.1

end Direct300.S6697
