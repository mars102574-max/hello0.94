import Direct300.Schedule

namespace Direct300.S7622

def slice : Slice := ⟨26353162565, 26356464499, 88737356704, 88749000653, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206371 := by decide +kernel

def plan : Schedule 26353162565 26356464499 88737356704 88749000653 :=
  .leaf slice bounds.1

end Direct300.S7622
