import Direct300.Schedule

namespace Direct300.S8331

def slice : Slice := ⟨28689698134, 28692987458, 96992916833, 97004560782, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205583 := by decide +kernel

def plan : Schedule 28689698134 28692987458 96992916833 97004560782 :=
  .leaf slice bounds.1

end Direct300.S8331
