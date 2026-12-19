import Direct300.Schedule

namespace Direct300.S5358

def slice : Slice := ⟨18823589776, 18826942623, 62375455250, 62387099200, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209553 := by decide +kernel

def plan : Schedule 18823589776 18826942623 62375455250 62387099200 :=
  .leaf slice bounds.1

end Direct300.S5358
