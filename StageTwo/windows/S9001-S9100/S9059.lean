import Direct300.Schedule

namespace Direct300.S9059

def slice : Slice := ⟨31079974749, 31083252281, 105469712001, 105481355950, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204846 := by decide +kernel

def plan : Schedule 31079974749 31083252281 105469712001 105481355950 :=
  .leaf slice bounds.1

end Direct300.S9059
