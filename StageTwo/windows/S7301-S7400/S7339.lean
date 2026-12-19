import Direct300.Schedule

namespace Direct300.S7339

def slice : Slice := ⟨25417954532, 25421261859, 85442119024, 85453762972, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206708 := by decide +kernel

def plan : Schedule 25417954532 25421261859 85442119024 85453762972 :=
  .leaf slice bounds.1

end Direct300.S7339
