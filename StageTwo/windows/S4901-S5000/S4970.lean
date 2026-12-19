import Direct300.Schedule

namespace Direct300.S4970

def slice : Slice := ⟨17520563628, 17523927533, 57857602881, 57869246831, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210245 := by decide +kernel

def plan : Schedule 17520563628 17523927533 57857602881 57869246831 :=
  .leaf slice bounds.1

end Direct300.S4970
