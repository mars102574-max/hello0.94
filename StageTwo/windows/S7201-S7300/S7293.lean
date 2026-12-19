import Direct300.Schedule

namespace Direct300.S7293

def slice : Slice := ⟨25265796392, 25269104617, 84906497352, 84918141299, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206765 := by decide +kernel

def plan : Schedule 25265796392 25269104617 84906497352 84918141299 :=
  .leaf slice bounds.1

end Direct300.S7293
