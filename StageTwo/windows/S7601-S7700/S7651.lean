import Direct300.Schedule

namespace Direct300.S7651

def slice : Slice := ⟨26448911093, 26452212487, 89075031238, 89086675188, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206338 := by decide +kernel

def plan : Schedule 26448911093 26452212487 89075031238 89086675188 :=
  .leaf slice bounds.1

end Direct300.S7651
