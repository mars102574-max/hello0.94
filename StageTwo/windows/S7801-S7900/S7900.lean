import Direct300.Schedule

namespace Direct300.S7900

def slice : Slice := ⟨27270390729, 27273687573, 91974374640, 91986018589, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206053 := by decide +kernel

def plan : Schedule 27270390729 27273687573 91974374640 91986018589 :=
  .leaf slice bounds.1

end Direct300.S7900
