import Direct300.Schedule

namespace Direct300.S9030

def slice : Slice := ⟨30984919571, 30988197553, 105132037468, 105143681417, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204874 := by decide +kernel

def plan : Schedule 30984919571 30988197553 105132037468 105143681417 :=
  .leaf slice bounds.1

end Direct300.S9030
