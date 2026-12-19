import Direct300.Schedule

namespace Direct300.S5179

def slice : Slice := ⟨18222983877, 18226341714, 60291188305, 60302832258, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 209865 := by decide +kernel

def plan : Schedule 18222983877 18226341714 60291188305 60302832258 :=
  .leaf slice bounds.1

end Direct300.S5179
