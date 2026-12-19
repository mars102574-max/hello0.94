import Direct300.Schedule

namespace Direct300.S4822

def slice : Slice := ⟨17022374740, 17025743112, 56134298371, 56145942320, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210524 := by decide +kernel

def plan : Schedule 17022374740 17025743112 56134298371 56145942320 :=
  .leaf slice bounds.1

end Direct300.S4822
