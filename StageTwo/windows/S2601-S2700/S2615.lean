import Direct300.Schedule

namespace Direct300.S2615

def slice : Slice := ⟨9496475676, 9499937356, 30434240628, 30445885642, 11645014⟩

theorem bounds : slice.Valid ∧ slice.pages = 216355 := by decide +kernel

def plan : Schedule 9496475676 9499937356 30434240628 30445885642 :=
  .leaf slice bounds.1

end Direct300.S2615
