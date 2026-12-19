import Direct300.Schedule

namespace Direct300.S2356

def slice : Slice := ⟨8597814680, 8601292715, 27418183187, 27429828198, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217378 := by decide +kernel

def plan : Schedule 8597814680 8601292715 27418183187 27429828198 :=
  .leaf slice bounds.1

end Direct300.S2356
