import Direct300.Schedule

namespace Direct300.S2529

def slice : Slice := ⟨9198545246, 9202012153, 29432769819, 29444414830, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216682 := by decide +kernel

def plan : Schedule 9198545246 9202012153 29432769819 29444414830 :=
  .leaf slice bounds.1

end Direct300.S2529
