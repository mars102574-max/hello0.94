import Direct300.Schedule

namespace Direct300.S4490

def slice : Slice := ⟨15902335187, 15905714146, 52268507166, 52280151115, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211185 := by decide +kernel

def plan : Schedule 15902335187 15905714146 52268507166 52280151115 :=
  .leaf slice bounds.1

end Direct300.S4490
