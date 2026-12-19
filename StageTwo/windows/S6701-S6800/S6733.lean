import Direct300.Schedule

namespace Direct300.S6733

def slice : Slice := ⟨23410024578, 23413344254, 78385885682, 78397529631, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207480 := by decide +kernel

def plan : Schedule 23410024578 23413344254 78385885682 78397529631 :=
  .leaf slice bounds.1

end Direct300.S6733
