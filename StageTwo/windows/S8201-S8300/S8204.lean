import Direct300.Schedule

namespace Direct300.S8204

def slice : Slice := ⟨28271815414, 28275106909, 95514135259, 95525779207, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205719 := by decide +kernel

def plan : Schedule 28271815414 28275106909 95514135259 95525779207 :=
  .leaf slice bounds.1

end Direct300.S8204
