import Direct300.Schedule

namespace Direct300.S6509

def slice : Slice := ⟨22665872305, 22669196854, 75777641016, 75789284966, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207785 := by decide +kernel

def plan : Schedule 22665872305 22669196854 75777641016 75789284966 :=
  .leaf slice bounds.1

end Direct300.S6509
