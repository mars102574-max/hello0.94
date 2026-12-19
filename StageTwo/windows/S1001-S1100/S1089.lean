import Direct300.Schedule

namespace Direct300.S1089

def slice : Slice := ⟨4122830805, 4126430672, 12665325422, 12676957391, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224992 := by decide +kernel

def plan : Schedule 4122830805 4126430672 12665325422 12676957391 :=
  .leaf slice bounds.1

end Direct300.S1089
