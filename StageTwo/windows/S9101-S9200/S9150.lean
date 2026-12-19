import Direct300.Schedule

namespace Direct300.S9150

def slice : Slice := ⟨31378167008, 31381443139, 106529311398, 106540955347, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204759 := by decide +kernel

def plan : Schedule 31378167008 31381443139 106529311398 106540955347 :=
  .leaf slice bounds.1

end Direct300.S9150
