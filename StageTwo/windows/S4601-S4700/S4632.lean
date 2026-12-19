import Direct300.Schedule

namespace Direct300.S4632

def slice : Slice := ⟨16381819189, 16385193519, 53921947981, 53933591930, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210896 := by decide +kernel

def plan : Schedule 16381819189 16385193519 53921947981 53933591930 :=
  .leaf slice bounds.1

end Direct300.S4632
