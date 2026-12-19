import Direct300.Schedule

namespace Direct300.S9346

def slice : Slice := ⟨32019998204, 32023271367, 108811525480, 108823169429, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204573 := by decide +kernel

def plan : Schedule 32019998204 32023271367 108811525480 108823169429 :=
  .leaf slice bounds.1

end Direct300.S9346
