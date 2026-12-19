import Direct300.Schedule

namespace Direct300.S4865

def slice : Slice := ⟨17167187110, 17170554168, 56634988194, 56646632141, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210442 := by decide +kernel

def plan : Schedule 17167187110 17170554168 56634988194 56646632141 :=
  .leaf slice bounds.1

end Direct300.S4865
