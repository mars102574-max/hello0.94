import Direct300.Schedule

namespace Direct300.S0682

def slice : Slice := ⟨2642637649, 2646318097, 7931113788, 7942745759, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 230028 := by decide +kernel

def plan : Schedule 2642637649 2646318097 7931113788 7942745759 :=
  .leaf slice bounds.1

end Direct300.S0682
