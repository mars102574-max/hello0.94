import Direct300.Schedule

namespace Direct300.S6368

def slice : Slice := ⟨22196887353, 22200215063, 74135844150, 74147488099, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207982 := by decide +kernel

def plan : Schedule 22196887353 22200215063 74135844150 74147488099 :=
  .leaf slice bounds.1

end Direct300.S6368
