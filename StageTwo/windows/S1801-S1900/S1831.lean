import Direct300.Schedule

namespace Direct300.S1831

def slice : Slice := ⟨6761765344, 6765283543, 21304553238, 21316198247, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219888 := by decide +kernel

def plan : Schedule 6761765344 6765283543 21304553238 21316198247 :=
  .leaf slice bounds.1

end Direct300.S1831
