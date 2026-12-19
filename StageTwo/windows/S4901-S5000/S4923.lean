import Direct300.Schedule

namespace Direct300.S4923

def slice : Slice := ⟨17362426498, 17365791805, 57310337259, 57321981207, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210332 := by decide +kernel

def plan : Schedule 17362426498 17365791805 57310337259 57321981207 :=
  .leaf slice bounds.1

end Direct300.S4923
