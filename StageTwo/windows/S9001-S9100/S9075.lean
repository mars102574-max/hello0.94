import Direct300.Schedule

namespace Direct300.S9075

def slice : Slice := ⟨31132413408, 31135690693, 105656015191, 105667659140, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204831 := by decide +kernel

def plan : Schedule 31132413408 31135690693 105656015191 105667659140 :=
  .leaf slice bounds.1

end Direct300.S9075
