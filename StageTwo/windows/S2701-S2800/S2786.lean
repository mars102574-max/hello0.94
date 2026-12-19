import Direct300.Schedule

namespace Direct300.S2786

def slice : Slice := ⟨10087575065, 10091026884, 32425537244, 32437182251, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215739 := by decide +kernel

def plan : Schedule 10087575065 10091026884 32425537244 32437182251 :=
  .leaf slice bounds.1

end Direct300.S2786
