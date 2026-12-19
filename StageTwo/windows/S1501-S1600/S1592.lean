import Direct300.Schedule

namespace Direct300.S1592

def slice : Slice := ⟨5918263119, 5921803997, 18521395986, 18533040995, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221305 := by decide +kernel

def plan : Schedule 5918263119 5921803997 18521395986 18533040995 :=
  .leaf slice bounds.1

end Direct300.S1592
