import Direct300.Schedule

namespace Direct300.S8434

def slice : Slice := ⟨29028409834, 29031697423, 98192243622, 98203887570, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205475 := by decide +kernel

def plan : Schedule 29028409834 29031697423 98192243622 98203887570 :=
  .leaf slice bounds.1

end Direct300.S8434
