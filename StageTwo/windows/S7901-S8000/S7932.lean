import Direct300.Schedule

namespace Direct300.S7932

def slice : Slice := ⟨27375880842, 27379177112, 92346981021, 92358624970, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206017 := by decide +kernel

def plan : Schedule 27375880842 27379177112 92346981021 92358624970 :=
  .leaf slice bounds.1

end Direct300.S7932
