import Direct300.Schedule

namespace Direct300.S0269

def slice : Slice := ⟨1091874287, 1095735337, 3123346880, 3135007147, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 241316 := by decide +kernel

def plan : Schedule 1091874287 1095735337 3123346880 3135007147 :=
  .leaf slice bounds.1

end Direct300.S0269
