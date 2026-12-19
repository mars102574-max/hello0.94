import Direct300.Schedule

namespace Direct300.S5503

def slice : Slice := ⟨19309469611, 19312818547, 64063827915, 64075471865, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209309 := by decide +kernel

def plan : Schedule 19309469611 19312818547 64063827915 64075471865 :=
  .leaf slice bounds.1

end Direct300.S5503
