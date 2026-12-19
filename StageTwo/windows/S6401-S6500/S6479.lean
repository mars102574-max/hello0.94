import Direct300.Schedule

namespace Direct300.S6479

def slice : Slice := ⟨22566125522, 22569450737, 75428322534, 75439966482, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207826 := by decide +kernel

def plan : Schedule 22566125522 22569450737 75428322534 75439966482 :=
  .leaf slice bounds.1

end Direct300.S6479
