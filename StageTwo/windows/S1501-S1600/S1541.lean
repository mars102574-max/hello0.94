import Direct300.Schedule

namespace Direct300.S1541

def slice : Slice := ⟨5737540806, 5741087004, 17927500506, 17939145512, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 221638 := by decide +kernel

def plan : Schedule 5737540806 5741087004 17927500506 17939145512 :=
  .leaf slice bounds.1

end Direct300.S1541
