import Direct300.Schedule

namespace Direct300.S9349

def slice : Slice := ⟨32029817649, 32033090767, 108846457330, 108858101277, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204570 := by decide +kernel

def plan : Schedule 32029817649 32033090767 108846457330 108858101277 :=
  .leaf slice bounds.1

end Direct300.S9349
