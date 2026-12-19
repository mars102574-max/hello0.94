import Direct300.Schedule

namespace Direct300.S9235

def slice : Slice := ⟨31656583637, 31659858472, 107519047098, 107530691044, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 204678 := by decide +kernel

def plan : Schedule 31656583637 31659858472 107519047098 107530691044 :=
  .leaf slice bounds.1

end Direct300.S9235
