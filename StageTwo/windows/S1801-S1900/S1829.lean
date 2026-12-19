import Direct300.Schedule

namespace Direct300.S1829

def slice : Slice := ⟨6754728682, 6758247057, 21281263221, 21292908230, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219899 := by decide +kernel

def plan : Schedule 6754728682 6758247057 21281263221 21292908230 :=
  .leaf slice bounds.1

end Direct300.S1829
