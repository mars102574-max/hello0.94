import Direct300.Schedule

namespace Direct300.S2789

def slice : Slice := ⟨10097930357, 10101382009, 32460472272, 32472117279, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215729 := by decide +kernel

def plan : Schedule 10097930357 10101382009 32460472272 32472117279 :=
  .leaf slice bounds.1

end Direct300.S2789
