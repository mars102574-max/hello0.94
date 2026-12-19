import Direct300.Schedule

namespace Direct300.S1059

def slice : Slice := ⟨4014762082, 4018366663, 12316366335, 12327998303, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 225287 := by decide +kernel

def plan : Schedule 4014762082 4018366663 12316366335 12327998303 :=
  .leaf slice bounds.1

end Direct300.S1059
