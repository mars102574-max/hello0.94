import Direct300.Schedule

namespace Direct300.S0289

def slice : Slice := ⟨1168962304, 1172809547, 3356552205, 3368212473, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 240453 := by decide +kernel

def plan : Schedule 1168962304 1172809547 3356552205 3368212473 :=
  .leaf slice bounds.1

end Direct300.S0289
