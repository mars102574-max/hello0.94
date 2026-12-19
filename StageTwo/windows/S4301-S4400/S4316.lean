import Direct300.Schedule

namespace Direct300.S4316

def slice : Slice := ⟨15313867295, 15317252457, 50242401667, 50254046678, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211573 := by decide +kernel

def plan : Schedule 15313867295 15317252457 50242401667 50254046678 :=
  .leaf slice bounds.1

end Direct300.S4316
