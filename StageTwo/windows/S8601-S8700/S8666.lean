import Direct300.Schedule

namespace Direct300.S8666

def slice : Slice := ⟨29790686616, 29793970381, 100893639885, 100905283835, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205236 := by decide +kernel

def plan : Schedule 29790686616 29793970381 100893639885 100905283835 :=
  .leaf slice bounds.1

end Direct300.S8666
