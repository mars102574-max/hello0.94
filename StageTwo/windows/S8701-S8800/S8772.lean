import Direct300.Schedule

namespace Direct300.S8772

def slice : Slice := ⟨30138675651, 30141957705, 102127898520, 102139542470, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205129 := by decide +kernel

def plan : Schedule 30138675651 30141957705 102127898520 102139542470 :=
  .leaf slice bounds.1

end Direct300.S8772
