import Direct300.Schedule

namespace Direct300.S7089

def slice : Slice := ⟨24590504668, 24593816950, 82531131673, 82542775620, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207018 := by decide +kernel

def plan : Schedule 24590504668 24593816950 82531131673 82542775620 :=
  .leaf slice bounds.1

end Direct300.S7089
