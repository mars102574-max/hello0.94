import Direct300.Schedule

namespace Direct300.S1580

def slice : Slice := ⟨5875764564, 5879306677, 18381655871, 18393300880, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221383 := by decide +kernel

def plan : Schedule 5875764564 5879306677 18381655871 18393300880 :=
  .leaf slice bounds.1

end Direct300.S1580
