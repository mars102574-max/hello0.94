import Direct300.Schedule

namespace Direct300.S9331

def slice : Slice := ⟨31970898958, 31974172346, 108636866239, 108648510188, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204587 := by decide +kernel

def plan : Schedule 31970898958 31974172346 108636866239 108648510188 :=
  .leaf slice bounds.1

end Direct300.S9331
