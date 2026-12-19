import Direct300.Schedule

namespace Direct300.S5906

def slice : Slice := ⟨20656992238, 20660330865, 68756339527, 68767983474, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208665 := by decide +kernel

def plan : Schedule 20656992238 20660330865 68756339527 68767983474 :=
  .leaf slice bounds.1

end Direct300.S5906
