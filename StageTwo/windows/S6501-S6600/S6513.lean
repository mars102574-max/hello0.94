import Direct300.Schedule

namespace Direct300.S6513

def slice : Slice := ⟨22679170367, 22682494827, 75824216813, 75835860762, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207779 := by decide +kernel

def plan : Schedule 22679170367 22682494827 75824216813 75835860762 :=
  .leaf slice bounds.1

end Direct300.S6513
