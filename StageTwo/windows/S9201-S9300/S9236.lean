import Direct300.Schedule

namespace Direct300.S9236

def slice : Slice := ⟨31659858472, 31663133293, 107530691044, 107542334997, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 204677 := by decide +kernel

def plan : Schedule 31659858472 31663133293 107530691044 107542334997 :=
  .leaf slice bounds.1

end Direct300.S9236
