import Direct300.Schedule

namespace Direct300.S6372

def slice : Slice := ⟨22210198057, 22213525677, 74182419946, 74194063897, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207977 := by decide +kernel

def plan : Schedule 22210198057 22213525677 74182419946 74194063897 :=
  .leaf slice bounds.1

end Direct300.S6372
