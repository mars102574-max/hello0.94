import Direct300.Schedule

namespace Direct300.S8773

def slice : Slice := ⟨30141957705, 30145239743, 102139542470, 102151186420, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205128 := by decide +kernel

def plan : Schedule 30141957705 30145239743 102139542470 102151186420 :=
  .leaf slice bounds.1

end Direct300.S8773
