import Direct300.Schedule

namespace Direct300.S5120

def slice : Slice := ⟨18024821061, 18028180583, 59604195291, 59615839241, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209971 := by decide +kernel

def plan : Schedule 18024821061 18028180583 59604195291 59615839241 :=
  .leaf slice bounds.1

end Direct300.S5120
