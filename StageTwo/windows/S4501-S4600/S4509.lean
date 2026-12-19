import Direct300.Schedule

namespace Direct300.S4509

def slice : Slice := ⟨15966529750, 15969908081, 52489742205, 52501386156, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211146 := by decide +kernel

def plan : Schedule 15966529750 15969908081 52489742205 52501386156 :=
  .leaf slice bounds.1

end Direct300.S4509
