import Direct300.Schedule

namespace Direct300.S1830

def slice : Slice := ⟨6758247057, 6761765344, 21292908230, 21304553238, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219893 := by decide +kernel

def plan : Schedule 6758247057 6761765344 21292908230 21304553238 :=
  .leaf slice bounds.1

end Direct300.S1830
