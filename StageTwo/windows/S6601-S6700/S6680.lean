import Direct300.Schedule

namespace Direct300.S6680

def slice : Slice := ⟨23234051096, 23237371909, 77768756363, 77780400313, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207551 := by decide +kernel

def plan : Schedule 23234051096 23237371909 77768756363 77780400313 :=
  .leaf slice bounds.1

end Direct300.S6680
