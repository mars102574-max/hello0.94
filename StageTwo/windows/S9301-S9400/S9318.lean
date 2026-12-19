import Direct300.Schedule

namespace Direct300.S9318

def slice : Slice := ⟨31928343549, 31931617132, 108485494896, 108497138845, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204599 := by decide +kernel

def plan : Schedule 31928343549 31931617132 108485494896 108497138845 :=
  .leaf slice bounds.1

end Direct300.S9318
