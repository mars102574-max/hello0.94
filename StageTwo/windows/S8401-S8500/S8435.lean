import Direct300.Schedule

namespace Direct300.S8435

def slice : Slice := ⟨29031697423, 29034984996, 98203887570, 98215531522, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205474 := by decide +kernel

def plan : Schedule 29031697423 29034984996 98203887570 98215531522 :=
  .leaf slice bounds.1

end Direct300.S8435
