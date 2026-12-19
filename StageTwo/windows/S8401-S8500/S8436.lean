import Direct300.Schedule

namespace Direct300.S8436

def slice : Slice := ⟨29034984996, 29038272552, 98215531522, 98227175472, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205473 := by decide +kernel

def plan : Schedule 29034984996 29038272552 98215531522 98227175472 :=
  .leaf slice bounds.1

end Direct300.S8436
