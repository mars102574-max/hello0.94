import Direct300.Schedule

namespace Direct300.S2638

def slice : Slice := ⟨9576079242, 9579539554, 30702075849, 30713720856, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216270 := by decide +kernel

def plan : Schedule 9576079242 9579539554 30702075849 30713720856 :=
  .leaf slice bounds.1

end Direct300.S2638
