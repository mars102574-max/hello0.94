import Direct300.Schedule

namespace Direct300.S5071

def slice : Slice := ⟨17860169134, 17863530072, 59033641771, 59045285719, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210059 := by decide +kernel

def plan : Schedule 17860169134 17863530072 59033641771 59045285719 :=
  .leaf slice bounds.1

end Direct300.S5071
