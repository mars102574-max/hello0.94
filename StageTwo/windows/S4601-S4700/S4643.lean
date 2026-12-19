import Direct300.Schedule

namespace Direct300.S4643

def slice : Slice := ⟨16418935059, 16422309037, 54050031424, 54061675373, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210874 := by decide +kernel

def plan : Schedule 16418935059 16422309037 54050031424 54061675373 :=
  .leaf slice bounds.1

end Direct300.S4643
