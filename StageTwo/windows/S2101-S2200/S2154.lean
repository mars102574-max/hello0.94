import Direct300.Schedule

namespace Direct300.S2154

def slice : Slice := ⟨7893836000, 7897328212, 25065891283, 25077536292, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218264 := by decide +kernel

def plan : Schedule 7893836000 7897328212 25065891283 25077536292 :=
  .leaf slice bounds.1

end Direct300.S2154
