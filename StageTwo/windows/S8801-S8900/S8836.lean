import Direct300.Schedule

namespace Direct300.S8836

def slice : Slice := ⟨30348694862, 30351975894, 102873111283, 102884755234, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205065 := by decide +kernel

def plan : Schedule 30348694862 30351975894 102873111283 102884755234 :=
  .leaf slice bounds.1

end Direct300.S8836
