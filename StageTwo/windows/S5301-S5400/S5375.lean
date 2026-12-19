import Direct300.Schedule

namespace Direct300.S5375

def slice : Slice := ⟨18880584455, 18883936837, 62573402391, 62585046340, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209524 := by decide +kernel

def plan : Schedule 18880584455 18883936837 62573402391 62585046340 :=
  .leaf slice bounds.1

end Direct300.S5375
