import Direct300.Schedule

namespace Direct300.S8717

def slice : Slice := ⟨29958137940, 29961420879, 101487481303, 101499125253, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205184 := by decide +kernel

def plan : Schedule 29958137940 29961420879 101487481303 101499125253 :=
  .leaf slice bounds.1

end Direct300.S8717
