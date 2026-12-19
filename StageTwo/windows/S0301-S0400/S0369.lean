import Direct300.Schedule

namespace Direct300.S0369

def slice : Slice := ⟨1474829284, 1478630207, 4289373507, 4301033775, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 237558 := by decide +kernel

def plan : Schedule 1474829284 1478630207 4289373507 4301033775 :=
  .leaf slice bounds.1

end Direct300.S0369
