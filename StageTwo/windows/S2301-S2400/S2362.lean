import Direct300.Schedule

namespace Direct300.S2362

def slice : Slice := ⟨8618681884, 8622159518, 27488053245, 27499698256, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217353 := by decide +kernel

def plan : Schedule 8618681884 8622159518 27488053245 27499698256 :=
  .leaf slice bounds.1

end Direct300.S2362
