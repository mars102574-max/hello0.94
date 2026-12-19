import Direct300.Schedule

namespace Direct300.S2397

def slice : Slice := ⟨8740359596, 8743834914, 27895628577, 27907273586, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217208 := by decide +kernel

def plan : Schedule 8740359596 8743834914 27895628577 27907273586 :=
  .leaf slice bounds.1

end Direct300.S2397
