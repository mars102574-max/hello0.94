import Direct300.Schedule

namespace Direct300.S7830

def slice : Slice := ⟨27039566875, 27042864982, 91159298182, 91170942131, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206132 := by decide +kernel

def plan : Schedule 27039566875 27042864982 91159298182 91170942131 :=
  .leaf slice bounds.1

end Direct300.S7830
