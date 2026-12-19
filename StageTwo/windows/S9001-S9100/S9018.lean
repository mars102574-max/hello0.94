import Direct300.Schedule

namespace Direct300.S9018

def slice : Slice := ⟨30945582574, 30948860743, 104992310075, 105003954026, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204886 := by decide +kernel

def plan : Schedule 30945582574 30948860743 104992310075 105003954026 :=
  .leaf slice bounds.1

end Direct300.S9018
