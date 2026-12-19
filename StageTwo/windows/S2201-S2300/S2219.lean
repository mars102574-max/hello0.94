import Direct300.Schedule

namespace Direct300.S2219

def slice : Slice := ⟨8120678084, 8124165581, 25822816896, 25834461905, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217969 := by decide +kernel

def plan : Schedule 8120678084 8124165581 25822816896 25834461905 :=
  .leaf slice bounds.1

end Direct300.S2219
