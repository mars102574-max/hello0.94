import Direct300.Schedule

namespace Direct300.S8486

def slice : Slice := ⟨29199342339, 29202629061, 98797728991, 98809372940, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205421 := by decide +kernel

def plan : Schedule 29199342339 29202629061 98797728991 98809372940 :=
  .leaf slice bounds.1

end Direct300.S8486
