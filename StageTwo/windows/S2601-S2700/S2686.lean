import Direct300.Schedule

namespace Direct300.S2686

def slice : Slice := ⟨9742107996, 9745565498, 31261036301, 31272681309, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216094 := by decide +kernel

def plan : Schedule 9742107996 9745565498 31261036301 31272681309 :=
  .leaf slice bounds.1

end Direct300.S2686
