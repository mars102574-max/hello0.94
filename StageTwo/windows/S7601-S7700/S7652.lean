import Direct300.Schedule

namespace Direct300.S7652

def slice : Slice := ⟨26452212487, 26455513862, 89086675188, 89098319135, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206336 := by decide +kernel

def plan : Schedule 26452212487 26455513862 89086675188 89098319135 :=
  .leaf slice bounds.1

end Direct300.S7652
