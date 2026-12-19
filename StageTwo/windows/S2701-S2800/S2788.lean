import Direct300.Schedule

namespace Direct300.S2788

def slice : Slice := ⟨10094478648, 10097930357, 32448827260, 32460472272, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 215732 := by decide +kernel

def plan : Schedule 10094478648 10097930357 32448827260 32460472272 :=
  .leaf slice bounds.1

end Direct300.S2788
