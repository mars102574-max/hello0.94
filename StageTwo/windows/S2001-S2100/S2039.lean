import Direct300.Schedule

namespace Direct300.S2039

def slice : Slice := ⟨7491730036, 7495230982, 23726715201, 23738360209, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218810 := by decide +kernel

def plan : Schedule 7491730036 7495230982 23726715201 23738360209 :=
  .leaf slice bounds.1

end Direct300.S2039
