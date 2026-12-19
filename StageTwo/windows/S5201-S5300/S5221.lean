import Direct300.Schedule

namespace Direct300.S5221

def slice : Slice := ⟨18363988628, 18367345277, 60780234181, 60791878130, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209791 := by decide +kernel

def plan : Schedule 18363988628 18367345277 60780234181 60791878130 :=
  .leaf slice bounds.1

end Direct300.S5221
