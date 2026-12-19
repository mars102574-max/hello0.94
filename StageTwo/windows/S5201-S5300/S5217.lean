import Direct300.Schedule

namespace Direct300.S5217

def slice : Slice := ⟨18350561751, 18353918512, 60733658385, 60745302332, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209798 := by decide +kernel

def plan : Schedule 18350561751 18353918512 60733658385 60745302332 :=
  .leaf slice bounds.1

end Direct300.S5217
