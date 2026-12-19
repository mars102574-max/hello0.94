import Direct300.Schedule

namespace Direct300.S0154

def slice : Slice := ⟨642233105, 646200962, 1782886365, 1794534879, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 247992 := by decide +kernel

def plan : Schedule 642233105 646200962 1782886365 1794534879 :=
  .leaf slice bounds.1

end Direct300.S0154
