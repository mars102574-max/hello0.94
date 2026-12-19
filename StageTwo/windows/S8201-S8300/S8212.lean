import Direct300.Schedule

namespace Direct300.S8212

def slice : Slice := ⟨28298146893, 28301438251, 95607286854, 95618930805, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205710 := by decide +kernel

def plan : Schedule 28298146893 28301438251 95607286854 95618930805 :=
  .leaf slice bounds.1

end Direct300.S8212
