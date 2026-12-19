import Direct300.Schedule

namespace Direct300.S0205

def slice : Slice := ⟨843122244, 847036513, 2377089837, 2388750105, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 244642 := by decide +kernel

def plan : Schedule 843122244 847036513 2377089837 2388750105 :=
  .leaf slice bounds.1

end Direct300.S0205
