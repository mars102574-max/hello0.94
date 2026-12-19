import Direct300.Schedule

namespace Direct300.S2787

def slice : Slice := ⟨10091026884, 10094478648, 32437182251, 32448827260, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215736 := by decide +kernel

def plan : Schedule 10091026884 10094478648 32437182251 32448827260 :=
  .leaf slice bounds.1

end Direct300.S2787
