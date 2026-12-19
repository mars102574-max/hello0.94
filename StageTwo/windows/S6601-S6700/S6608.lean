import Direct300.Schedule

namespace Direct300.S6608

def slice : Slice := ⟨22994895730, 22998218103, 76930392006, 76942035956, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207649 := by decide +kernel

def plan : Schedule 22994895730 22998218103 76930392006 76942035956 :=
  .leaf slice bounds.1

end Direct300.S6608
