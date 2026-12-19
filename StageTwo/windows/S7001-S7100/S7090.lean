import Direct300.Schedule

namespace Direct300.S7090

def slice : Slice := ⟨24593816950, 24597129213, 82542775620, 82554419572, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207017 := by decide +kernel

def plan : Schedule 24593816950 24597129213 82542775620 82554419572 :=
  .leaf slice bounds.1

end Direct300.S7090
