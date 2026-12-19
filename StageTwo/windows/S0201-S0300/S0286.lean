import Direct300.Schedule

namespace Direct300.S0286

def slice : Slice := ⟨1157416575, 1161265821, 3321571405, 3333231673, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 240578 := by decide +kernel

def plan : Schedule 1157416575 1161265821 3321571405 3333231673 :=
  .leaf slice bounds.1

end Direct300.S0286
