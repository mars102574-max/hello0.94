import Direct300.Schedule

namespace Direct300.S5400

def slice : Slice := ⟨18964385847, 18967737549, 62864501127, 62876145075, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209482 := by decide +kernel

def plan : Schedule 18964385847 18967737549 62864501127 62876145075 :=
  .leaf slice bounds.1

end Direct300.S5400
