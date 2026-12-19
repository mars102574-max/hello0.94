import Direct300.Schedule

namespace Direct300.S5452

def slice : Slice := ⟨19138638508, 19141988807, 63469986493, 63481630443, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209394 := by decide +kernel

def plan : Schedule 19138638508 19141988807 63469986493 63481630443 :=
  .leaf slice bounds.1

end Direct300.S5452
