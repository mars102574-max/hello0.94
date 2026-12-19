import Direct300.Schedule

namespace Direct300.S6290

def slice : Slice := ⟨21937255738, 21940585230, 73227616096, 73239260046, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208094 := by decide +kernel

def plan : Schedule 21937255738 21940585230 73227616096 73239260046 :=
  .leaf slice bounds.1

end Direct300.S6290
