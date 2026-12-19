import Direct300.Schedule

namespace Direct300.S6420

def slice : Slice := ⟨22369898283, 22373224818, 74741329520, 74752973468, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207909 := by decide +kernel

def plan : Schedule 22369898283 22373224818 74741329520 74752973468 :=
  .leaf slice bounds.1

end Direct300.S6420
