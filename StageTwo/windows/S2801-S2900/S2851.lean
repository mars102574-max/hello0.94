import Direct300.Schedule

namespace Direct300.S2851

def slice : Slice := ⟨10311828417, 10315276660, 33182462857, 33194107864, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215516 := by decide +kernel

def plan : Schedule 10311828417 10315276660 33182462857 33194107864 :=
  .leaf slice bounds.1

end Direct300.S2851
