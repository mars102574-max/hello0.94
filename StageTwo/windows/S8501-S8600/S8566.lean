import Direct300.Schedule

namespace Direct300.S8566

def slice : Slice := ⟨29462227772, 29465513171, 99729244943, 99740888891, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205338 := by decide +kernel

def plan : Schedule 29462227772 29465513171 99729244943 99740888891 :=
  .leaf slice bounds.1

end Direct300.S8566
