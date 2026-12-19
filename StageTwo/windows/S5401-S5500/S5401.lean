import Direct300.Schedule

namespace Direct300.S5401

def slice : Slice := ⟨18967737549, 18971089224, 62876145075, 62887789023, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209480 := by decide +kernel

def plan : Schedule 18967737549 18971089224 62876145075 62887789023 :=
  .leaf slice bounds.1

end Direct300.S5401
