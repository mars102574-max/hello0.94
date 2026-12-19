import Direct300.Schedule

namespace Direct300.S4323

def slice : Slice := ⟨15337562699, 15340947618, 50323916735, 50335561743, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211558 := by decide +kernel

def plan : Schedule 15337562699 15340947618 50323916735 50335561743 :=
  .leaf slice bounds.1

end Direct300.S4323
