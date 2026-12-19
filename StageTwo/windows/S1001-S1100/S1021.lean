import Direct300.Schedule

namespace Direct300.S1021

def slice : Slice := ⟨3877668188, 3881278953, 11874351489, 11885983456, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 225673 := by decide +kernel

def plan : Schedule 3877668188 3881278953 11874351489 11885983456 :=
  .leaf slice bounds.1

end Direct300.S1021
