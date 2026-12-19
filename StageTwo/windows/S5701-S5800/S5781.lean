import Direct300.Schedule

namespace Direct300.S5781

def slice : Slice := ⟨20239468397, 20242810138, 67300845850, 67312489800, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208859 := by decide +kernel

def plan : Schedule 20239468397 20242810138 67300845850 67312489800 :=
  .leaf slice bounds.1

end Direct300.S5781
