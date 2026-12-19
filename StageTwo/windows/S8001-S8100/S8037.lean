import Direct300.Schedule

namespace Direct300.S8037

def slice : Slice := ⟨27721892080, 27725186487, 93569595708, 93581239660, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205901 := by decide +kernel

def plan : Schedule 27721892080 27725186487 93569595708 93581239660 :=
  .leaf slice bounds.1

end Direct300.S8037
