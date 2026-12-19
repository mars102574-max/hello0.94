import Direct300.Schedule

namespace Direct300.S7874

def slice : Slice := ⟨27184666473, 27187963785, 91671631953, 91683275903, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206082 := by decide +kernel

def plan : Schedule 27184666473 27187963785 91671631953 91683275903 :=
  .leaf slice bounds.1

end Direct300.S7874
