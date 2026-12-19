import Direct300.Schedule

namespace Direct300.S4704

def slice : Slice := ⟨16624689484, 16628061526, 54760312338, 54771956289, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210753 := by decide +kernel

def plan : Schedule 16624689484 16628061526 54760312338 54771956289 :=
  .leaf slice bounds.1

end Direct300.S4704
