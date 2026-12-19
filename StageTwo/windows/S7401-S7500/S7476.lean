import Direct300.Schedule

namespace Direct300.S7476

def slice : Slice := ⟨25870878378, 25874183067, 87037340092, 87048984042, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206544 := by decide +kernel

def plan : Schedule 25870878378 25874183067 87037340092 87048984042 :=
  .leaf slice bounds.1

end Direct300.S7476
