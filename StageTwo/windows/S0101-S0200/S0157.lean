import Direct300.Schedule

namespace Direct300.S0157

def slice : Slice := ⟨654132725, 658096649, 1817831907, 1829480420, 11648513⟩

theorem bounds : slice.Valid ∧ slice.pages = 247746 := by decide +kernel

def plan : Schedule 654132725 658096649 1817831907 1829480420 :=
  .leaf slice bounds.1

end Direct300.S0157
