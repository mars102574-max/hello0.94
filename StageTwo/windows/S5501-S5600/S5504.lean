import Direct300.Schedule

namespace Direct300.S5504

def slice : Slice := ⟨19312818547, 19316167456, 64075471865, 64087115813, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209307 := by decide +kernel

def plan : Schedule 19312818547 19316167456 64075471865 64087115813 :=
  .leaf slice bounds.1

end Direct300.S5504
