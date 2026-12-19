import Direct300.Schedule

namespace Direct300.S0659

def slice : Slice := ⟨2557915253, 2561601745, 7663578488, 7675210456, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 230406 := by decide +kernel

def plan : Schedule 2557915253 2561601745 7663578488 7675210456 :=
  .leaf slice bounds.1

end Direct300.S0659
