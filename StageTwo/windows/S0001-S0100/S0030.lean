import Direct300.Schedule

namespace Direct300.S0030

def slice : Slice := ⟨134792519, 139141406, 340701378, 352396814, 11695436⟩

theorem bounds : slice.Valid ∧ slice.pages = 271806 := by decide +kernel

def plan : Schedule 134792519 139141406 340701378 352396814 :=
  .leaf slice bounds.1

end Direct300.S0030
