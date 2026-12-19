import Direct300.Schedule

namespace Direct300.S5095

def slice : Slice := ⟨17940823647, 17944183890, 59313096557, 59324740507, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210016 := by decide +kernel

def plan : Schedule 17940823647 17944183890 59313096557 59324740507 :=
  .leaf slice bounds.1

end Direct300.S5095
