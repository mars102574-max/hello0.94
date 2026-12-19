import Direct300.Schedule

namespace Direct300.S2769

def slice : Slice := ⟨10028885588, 10032338357, 32227572084, 32239217090, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 215799 := by decide +kernel

def plan : Schedule 10028885588 10032338357 32227572084 32239217090 :=
  .leaf slice bounds.1

end Direct300.S2769
