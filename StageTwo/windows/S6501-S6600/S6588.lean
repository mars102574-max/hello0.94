import Direct300.Schedule

namespace Direct300.S6588

def slice : Slice := ⟨22928443686, 22931766496, 76697513020, 76709156970, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207676 := by decide +kernel

def plan : Schedule 22928443686 22931766496 76697513020 76709156970 :=
  .leaf slice bounds.1

end Direct300.S6588
