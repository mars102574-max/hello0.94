import Direct300.Schedule

namespace Direct300.S6029

def slice : Slice := ⟨21067460052, 21070795685, 70188545301, 70200189251, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208478 := by decide +kernel

def plan : Schedule 21067460052 21070795685 70188545301 70200189251 :=
  .leaf slice bounds.1

end Direct300.S6029
