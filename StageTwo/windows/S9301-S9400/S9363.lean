import Direct300.Schedule

namespace Direct300.S9363

def slice : Slice := ⟨32075639945, 32078912854, 109009472622, 109021116571, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204557 := by decide +kernel

def plan : Schedule 32075639945 32078912854 109009472622 109021116571 :=
  .leaf slice bounds.1

end Direct300.S9363
